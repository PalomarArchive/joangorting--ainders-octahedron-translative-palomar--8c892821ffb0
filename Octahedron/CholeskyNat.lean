/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pure Exact-`Nat` Signed-Magnitude (`SNat`) Cholesky + Diagonal-Dominance PSD Checker

Proves `checkRowsRange_sound` (row-range coverage) and `choleskyNat_psd_of_checks` (final PSD
theorem): if a symmetric `n × n` integer matrix `W` (encoded as `List (List SNat)`) and a factor
`R` (encoded as `List (List SNat)` of length `n`, zero-padded to width `n`) pass
`checkMatMeta n W R` and `checkRowsRange S2 DEN W R lo hi` across all rows `0 .. n - 1` with
`S2 > 0` and `DEN > 0`, then the real quadratic form `∑ i, ∑ j, W[i][j] * v i * v j` is
nonnegative for all `v : Fin n → ℝ`.

All arithmetic in the checker uses exclusively `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.ble`,
`Nat.blt`, and `Nat.beq` (exact natural-number arithmetic across Lean's kernel, `leanchecker`,
`nanoda_bin` via Rust `BigUint`, and `con-ron`).
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-- Sign-magnitude natural number: `p n` represents `+n`, `m n` represents `-n`. -/
inductive SNat
  | p (n : Nat)
  | m (n : Nat)
  deriving DecidableEq

/-- Real interpretation of `SNat`. -/
def SNat.toReal : SNat → ℝ
  | .p n => (n : ℝ)
  | .m n => -(n : ℝ)

/-- Integer interpretation of `SNat`. -/
def SNat.toInt : SNat → ℤ
  | .p n => (n : ℤ)
  | .m n => -(n : ℤ)

lemma SNat.toReal_eq_intCast (x : SNat) : x.toReal = (x.toInt : ℝ) := by
  cases x <;> simp [SNat.toReal, SNat.toInt]

/-- Pure GMP-`Nat` signed dot product returning `(pos, neg)` with `pos - neg = ∑ x_k * y_k`. -/
@[inline] def dotSNat : List SNat → List SNat → Nat → Nat → Nat × Nat
  | [], _, pos, neg => (pos, neg)
  | _, [], pos, neg => (pos, neg)
  | .p a :: xs, .p b :: ys, pos, neg => dotSNat xs ys (Nat.add pos (Nat.mul a b)) neg
  | .m a :: xs, .m b :: ys, pos, neg => dotSNat xs ys (Nat.add pos (Nat.mul a b)) neg
  | .p a :: xs, .m b :: ys, pos, neg => dotSNat xs ys pos (Nat.add neg (Nat.mul a b))
  | .m a :: xs, .p b :: ys, pos, neg => dotSNat xs ys pos (Nat.add neg (Nat.mul a b))

/-- Pure GMP-`Nat` absolute difference `|a - b|`. -/
@[inline] def absDiffNat (a b : Nat) : Nat :=
  if Nat.ble a b then Nat.sub b a else Nat.sub a b

lemma absDiffNat_cast (a b : Nat) : ((absDiffNat a b : Nat) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold absDiffNat
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, Nat.sub_eq, Nat.cast_sub h]
    have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hlt : b < a := Nat.lt_of_not_ge h
    have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq, Nat.cast_sub hlt.le]
    have hge : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hlt.le
    rw [abs_of_nonneg (by linarith)]

/-- Real dot product of two `List SNat` (zero-padded beyond the shorter list). -/
def dotReal : List SNat → List SNat → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x.toReal * y.toReal + dotReal xs ys

lemma dotSNat_spec : ∀ (xs ys : List SNat) (pos neg : Nat),
    let res := dotSNat xs ys pos neg
    (res.1 : ℝ) - (res.2 : ℝ) = ((pos : ℝ) - (neg : ℝ)) + dotReal xs ys
  | [], _, pos, neg => by simp [dotSNat, dotReal]
  | _ :: _, [], pos, neg => by simp [dotSNat, dotReal]
  | .p a :: xs, .p b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys (Nat.add pos (Nat.mul a b)) neg
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .m a :: xs, .m b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys (Nat.add pos (Nat.mul a b)) neg
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .p a :: xs, .m b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys pos (Nat.add neg (Nat.mul a b))
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .m a :: xs, .p b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys pos (Nat.add neg (Nat.mul a b))
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith

lemma dotReal_comm : ∀ (xs ys : List SNat), dotReal xs ys = dotReal ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [dotReal, mul_comm, dotReal_comm xs ys]

/-- Entry access on `List SNat`, returning `0` out of bounds. -/
def getSNatR (row : List SNat) (k : Nat) : ℝ :=
  match row[k]? with
  | some x => x.toReal
  | none => 0

lemma dotReal_eq_sum_fin : ∀ (xs ys : List SNat) (m : Nat),
    xs.length ≤ m →
    dotReal xs ys = ∑ k : Fin m, getSNatR xs k.val * getSNatR ys k.val
  | [], ys, m, _ => by
    simp [dotReal, getSNatR]
  | x :: xs, [], m, _ => by
    simp [dotReal, getSNatR]
  | x :: xs, y :: ys, 0, hlen => by simp at hlen
  | x :: xs, y :: ys, m + 1, hlen => by
    have hlen' : xs.length ≤ m := Nat.le_of_succ_le_succ hlen
    rw [Fin.sum_univ_succ]
    simp only [dotReal, getSNatR, Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ,
      List.getElem?_cons_succ]
    congr 1
    exact dotReal_eq_sum_fin xs ys m hlen'

/-- Pure GMP-`Nat` single-row diagonal-dominance checker for `E = S2 * W - DEN * R * R^T`. -/
def checkRowNatGo (S2 DEN : Nat) (rRow : List SNat) (i : Nat) :
    List SNat → List (List SNat) → Nat → Nat → Nat → Nat → Bool
  | [], [], _, diagP, diagN, off => Nat.ble (Nat.add diagN off) diagP
  | w :: ws, rj :: rs, j, diagP, diagN, off =>
    let (dp, dn) := dotSNat rRow rj 0 0
    let (ep, en) := match w with
      | .p a => (Nat.add (Nat.mul S2 a) (Nat.mul DEN dn), Nat.mul DEN dp)
      | .m a => (Nat.mul DEN dn, Nat.add (Nat.mul S2 a) (Nat.mul DEN dp))
    if Nat.beq j i then
      checkRowNatGo S2 DEN rRow i ws rs (Nat.add j 1) ep en off
    else
      checkRowNatGo S2 DEN rRow i ws rs (Nat.add j 1) diagP diagN (Nat.add off (absDiffNat ep en))
  | _, _, _, _, _, _ => false

def checkRowNat (S2 DEN : Nat) (wRow rRow : List SNat) (rMat : List (List SNat)) (i : Nat) : Bool :=
  checkRowNatGo S2 DEN rRow i wRow rMat 0 0 0 0

/-- Check all rows from index `i` onward in `ws` and `rs` (supports chunking large blocks!). -/
def checkRowsList (S2 DEN : Nat) (rMat : List (List SNat)) (i : Nat) :
    List (List SNat) → List (List SNat) → Bool
  | [], [] => true
  | w :: ws, r :: rs =>
    if checkRowNat S2 DEN w r rMat i then checkRowsList S2 DEN rMat (Nat.add i 1) ws rs else false
  | _, _ => false

/-- Check symmetry of an `n × n` `SNat` matrix in pure `Nat` kernel computation. -/
def snatEq : SNat → SNat → Bool
  | .p a, .p b => Nat.beq a b
  | .m a, .m b => Nat.beq a b
  | .p 0, .m 0 => true
  | .m 0, .p 0 => true
  | _, _ => false

lemma snatEq_sound {x y : SNat} (h : snatEq x y = true) : x.toReal = y.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b => simp only [snatEq, Nat.beq_eq] at h; simp [SNat.toReal, h]
    | m b =>
      cases a <;> cases b <;> simp [snatEq, SNat.toReal] at h ⊢
  | m a =>
    cases y with
    | p b =>
      cases a <;> cases b <;> simp [snatEq, SNat.toReal] at h ⊢
    | m b => simp only [snatEq, Nat.beq_eq] at h; simp [SNat.toReal, h]

def checkSymm (W : List (List SNat)) : Bool :=
  let n := W.length
  let rec goI (i : Nat) : List (List SNat) → Bool
    | [] => true
    | row :: rest =>
      if Nat.beq row.length n then
        let rec goJ (j : Nat) : List SNat → Bool
          | [] => true
          | w :: ws =>
            match W[j]? with
            | some rowJ =>
              match rowJ[i]? with
              | some wJI => if snatEq w wJI then goJ (Nat.add j 1) ws else false
              | none => false
            | none => false
        if goJ 0 row then goI (Nat.add i 1) rest else false
      else false
  goI 0 W

/-- Real residual `E(i, j) = S2 * W[i][j] - DEN * (R[i] · R[j])`. -/
def matEntry (W : List (List SNat)) (i j : Nat) : ℝ :=
  match W[i]? with
  | some row => getSNatR row j
  | none => 0

def resEntry (S2 DEN : Nat) (W R : List (List SNat)) (i j : Nat) : ℝ :=
  (S2 : ℝ) * matEntry W i j - (DEN : ℝ) * dotReal (R.getD i []) (R.getD j [])

lemma checkRowNatGo_sound (S2 DEN : Nat) (rRow : List SNat) (i : Nat) :
    ∀ (ws : List SNat) (rs : List (List SNat)) (j diagP diagN off : Nat),
      checkRowNatGo S2 DEN rRow i ws rs j diagP diagN off = true →
      ws.length = rs.length ∧
      (∀ k : Fin ws.length, j + k.val ≠ i → True) ∧
      ((if j ≤ i ∧ i < j + ws.length then
          (S2 : ℝ) * getSNatR ws (i - j) - (DEN : ℝ) * dotReal rRow (rs.getD (i - j) [])
        else (diagP : ℝ) - (diagN : ℝ)) ≥
        (off : ℝ) + ∑ k : Fin ws.length,
          if j + k.val = i then 0
          else |(S2 : ℝ) * getSNatR ws k.val - (DEN : ℝ) * dotReal rRow (rs.getD k.val [])|)
  | [], [], j, diagP, diagN, off, h => by
    simp only [checkRowNatGo, Nat.ble_eq, List.length_nil, add_zero, Fin.sum_univ_zero] at h ⊢
    refine ⟨trivial, fun k => Fin.elim0 k, ?_⟩
    have hnot : ¬ (j ≤ i ∧ i < j) := fun ⟨h1, h2⟩ => Nat.not_lt_of_ge h1 h2
    simp only [hnot, ↓reduceIte]
    have hle : ((diagN + off : Nat) : ℝ) ≤ (diagP : ℝ) := Nat.cast_le.mpr h
    push_cast at hle
    linarith
  | _ :: _, [], _, _, _, _, h => by simp [checkRowNatGo] at h
  | [], _ :: _, _, _, _, _, h => by simp [checkRowNatGo] at h
  | w :: ws, rj :: rs, j, diagP, diagN, off, h => by
    simp only [checkRowNatGo] at h
    set dp := (dotSNat rRow rj 0 0).1
    set dn := (dotSNat rRow rj 0 0).2
    have hdot : (dp : ℝ) - (dn : ℝ) = dotReal rRow rj := by
      have hs := dotSNat_spec rRow rj 0 0
      simp only [Nat.cast_zero, sub_self, zero_add] at hs
      exact hs
    let epPair : Nat × Nat := match w with
      | .p a => (Nat.add (Nat.mul S2 a) (Nat.mul DEN dn), Nat.mul DEN dp)
      | .m a => (Nat.mul DEN dn, Nat.add (Nat.mul S2 a) (Nat.mul DEN dp))
    have he_val : (epPair.1 : ℝ) - (epPair.2 : ℝ) = (S2 : ℝ) * w.toReal - (DEN : ℝ) * dotReal rRow rj := by
      cases w with
      | p a =>
        simp only [epPair, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
        rw [← hdot]; ring
      | m a =>
        simp only [epPair, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
        rw [← hdot]; ring
    by_cases hji : j = i
    · have hbeq : Nat.beq j i = true := Nat.beq_eq.mpr hji
      simp only [hbeq, ↓reduceIte] at h
      have h' : checkRowNatGo S2 DEN rRow i ws rs (j + 1) epPair.1 epPair.2 off = true := by cases w <;> simpa [epPair, Nat.add_eq] using h
      have ih := checkRowNatGo_sound S2 DEN rRow i ws rs (j + 1) epPair.1 epPair.2 off h'
      rcases ih with ⟨hlen, _, hineq⟩
      refine ⟨by simp [hlen], fun _ _ => trivial, ?_⟩
      have hcond1 : j ≤ i ∧ i < j + (w :: ws).length := ⟨hji.le, by simp; omega⟩
      have hcond2 : ¬ (j + 1 ≤ i ∧ i < j + 1 + ws.length) := fun ⟨h1, _⟩ => by omega
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond1 hn)]
      rw [ite_eq_right_iff.mpr (fun hy => absurd hy hcond2)] at hineq
      have hsub0 : i - j = 0 := by omega
      rw [hsub0]
      simp only [getSNatR, List.getElem?_cons_zero, List.getD_cons_zero]
      have hsum_succ :
          (∑ k : Fin (w :: ws).length,
            if j + k.val = i then 0
            else |(S2 : ℝ) * (match (w :: ws)[k.val]? with | some y => y.toReal | none => 0) -
              (DEN : ℝ) * dotReal rRow ((rj :: rs).getD k.val [])|) =
          ∑ x : Fin ws.length,
            if j + 1 + x.val = i then 0
            else |(S2 : ℝ) * getSNatR ws x.val - (DEN : ℝ) * dotReal rRow (rs.getD x.val [])| := by
        change (∑ k : Fin (ws.length + 1), _) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hji, ↓reduceIte, zero_add, Fin.val_succ,
          List.getElem?_cons_succ, List.getD_cons_succ]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hidx : i + (x.val + 1) = i + 1 + x.val := by omega
        rw [hidx]; rfl
      rw [hsum_succ]
      linarith
    · have hbeq : Nat.beq j i = false := by
        cases hb : Nat.beq j i
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) hji
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      have h' : checkRowNatGo S2 DEN rRow i ws rs (j + 1) diagP diagN (off + absDiffNat epPair.1 epPair.2) = true := by cases w <;> simpa [epPair, Nat.add_eq] using h
      have ih := checkRowNatGo_sound S2 DEN rRow i ws rs (j + 1) diagP diagN (off + absDiffNat epPair.1 epPair.2) h'
      rcases ih with ⟨hlen, _, hineq⟩
      refine ⟨by simp [hlen], fun _ _ => trivial, ?_⟩
      have habs : ((absDiffNat epPair.1 epPair.2 : Nat) : ℝ) = |(S2 : ℝ) * w.toReal - (DEN : ℝ) * dotReal rRow rj| := by
        rw [absDiffNat_cast, he_val]
      have hsum_succ :
          (∑ k : Fin (w :: ws).length,
            if j + k.val = i then 0
            else |(S2 : ℝ) * getSNatR (w :: ws) k.val - (DEN : ℝ) * dotReal rRow ((rj :: rs).getD k.val [])|) =
          |(S2 : ℝ) * w.toReal - (DEN : ℝ) * dotReal rRow rj| +
          ∑ x : Fin ws.length,
            if j + 1 + x.val = i then 0
            else |(S2 : ℝ) * getSNatR ws x.val - (DEN : ℝ) * dotReal rRow (rs.getD x.val [])| := by
        change (∑ k : Fin (ws.length + 1), _) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hji, ↓reduceIte, Fin.val_succ, getSNatR,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hidx : j + (x.val + 1) = j + 1 + x.val := by omega
        rw [hidx]
      rw [hsum_succ]
      have hcond_iff : (j ≤ i ∧ i < j + (w :: ws).length) ↔ (j + 1 ≤ i ∧ i < j + 1 + ws.length) := by
        simp only [List.length_cons]; omega
      by_cases hc : j + 1 ≤ i ∧ i < j + 1 + ws.length
      · rw [ite_eq_left_iff.mpr (fun hn => absurd (hcond_iff.mpr hc) hn)]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)] at hineq
        have hsub : i - j = (i - (j + 1)) + 1 := by omega
        rw [hsub]
        simp only [getSNatR, List.getElem?_cons_succ, List.getD_cons_succ, Nat.cast_add] at hineq ⊢
        linarith
      · have hnc : ¬ (j ≤ i ∧ i < j + (w :: ws).length) := fun h' => hc (hcond_iff.mp h')
        rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnc)]
        rw [ite_eq_right_iff.mpr (fun hy => absurd hy hc)] at hineq
        simp only [Nat.cast_add] at hineq
        linarith

/-- Soundness of `checkRowNat`: row `i` of `E = S2 * W - DEN * R * R^T` is diagonally dominant! -/
lemma checkRowNat_sound (S2 DEN : Nat) (W R : List (List SNat)) (i : Nat)
    (hi : i < W.length) (hRlen : R.length = W.length)
    (hwRow : (W.getD i []).length = W.length)
    (hcheck : checkRowNat S2 DEN (W.getD i []) (R.getD i []) R i = true) :
    resEntry S2 DEN W R i i ≥
      ∑ j : Fin W.length, if j.val = i then 0 else |resEntry S2 DEN W R i j.val| := by
  have hspec := checkRowNatGo_sound S2 DEN (R.getD i []) i (W.getD i []) R 0 0 0 0 hcheck
  rcases hspec with ⟨_, _, hineq⟩
  have hcond : 0 ≤ i ∧ i < 0 + (W.getD i []).length := ⟨Nat.zero_le i, by omega⟩
  rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at hineq
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at hineq
  have hwi : W[i]? = some (W.getD i []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hmat : ∀ j : Nat, matEntry W i j = getSNatR (W.getD i []) j := by
    intro j; unfold matEntry; rw [hwi]
  have hdiag : resEntry S2 DEN W R i i =
      (S2 : ℝ) * getSNatR (W.getD i []) i - (DEN : ℝ) * dotReal (R.getD i []) (R.getD i []) := by
    simp [resEntry, hmat]
  rw [hdiag]
  have hsum : (∑ j : Fin W.length, if j.val = i then 0 else |resEntry S2 DEN W R i j.val|) =
      ∑ k : Fin (W.getD i []).length,
        if 0 + k.val = i then 0
        else |(S2 : ℝ) * getSNatR (W.getD i []) k.val - (DEN : ℝ) * dotReal (R.getD i []) (R.getD k.val [])| := by
    refine Finset.sum_equiv (Fin.castOrderIso hwRow.symm).toEquiv (fun _ => by simp) fun j _ => ?_
    simp [resEntry, hmat]
  rw [hsum]
  simpa only [zero_add] using hineq

/-- General PSD theorem for symmetric diagonally dominant real matrices. -/
lemma diag_dom_quad_nonneg {n : Nat} (E : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, E i j = E j i)
    (hdd : ∀ i, E i i ≥ ∑ j : Fin n, if j = i then 0 else |E i j|)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j := by
  have h2 : ∀ i j : Fin n, i ≠ j →
      -(|E i j| * (v i ^ 2 + v j ^ 2)) ≤ 2 * (E i j * v i * v j) := by
    intro i j _
    have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
    have habs : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      have : |v i| ^ 2 = v i ^ 2 := sq_abs _
      have : |v j| ^ 2 = v j ^ 2 := sq_abs _
      nlinarith
    have h1 : -(E i j * v i * v j) ≤ |E i j| * (|v i| * |v j|) := by
      calc -(E i j * v i * v j) ≤ |E i j * v i * v j| := neg_le_abs _
        _ = |E i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
    have h2' : |E i j| * (|v i| * |v j|) ≤ |E i j| * ((v i ^ 2 + v j ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    linarith
  have hsplit : 2 * (∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j) =
      ∑ i : Fin n, (2 * E i i * v i ^ 2 + ∑ j : Fin n, if j = i then 0 else 2 * (E i j * v i * v j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have := Finset.add_sum_erase Finset.univ (fun j : Fin n => 2 * (E i j * v i * v j)) (Finset.mem_univ i)
    rw [← this]
    congr 1
    · ring
    · have hfilt : Finset.univ.erase i = Finset.univ.filter (fun j : Fin n => j ≠ i) := by
        ext j; simp
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [h]
  have hbound : 2 * (∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j) ≥
      ∑ i : Fin n, (2 * E i i * v i ^ 2 - ∑ j : Fin n, if j = i then 0 else |E i j| * (v i ^ 2 + v j ^ 2)) := by
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : -(∑ j : Fin n, if j = i then 0 else |E i j| * (v i ^ 2 + v j ^ 2)) ≤
        ∑ j : Fin n, if j = i then 0 else 2 * (E i j * v i * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · simp
      · exact h2 i j (Ne.symm h)
    linarith
  have hsymm_sum :
      (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |E i j| * (v i ^ 2 + v j ^ 2)) =
      2 * ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |E i j|) * v i ^ 2 := by
    have hsplit2 :
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |E i j| * (v i ^ 2 + v j ^ 2)) =
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |E i j| * v i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |E i j| * v j ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit2]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |E i j| * v j ^ 2) =
        ∑ j : Fin n, ∑ i : Fin n, if i = j then 0 else |E j i| * v j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hsymm i j]
      by_cases h : j = i
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hswap]
    have hfact : ∀ x : Fin n,
        (∑ j : Fin n, if j = x then 0 else |E x j| * v x ^ 2) =
        (∑ j : Fin n, if j = x then 0 else |E x j|) * v x ^ 2 := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp_rw [hfact]
    ring
  have hfinal : 0 ≤ ∑ i : Fin n, (2 * E i i * v i ^ 2 - ∑ j : Fin n, if j = i then 0 else |E i j| * (v i ^ 2 + v j ^ 2)) := by
    rw [Finset.sum_sub_distrib, hsymm_sum]
    have heq : (∑ i : Fin n, 2 * E i i * v i ^ 2) - 2 * ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |E i j|) * v i ^ 2 =
        2 * ∑ i : Fin n, (E i i - ∑ j : Fin n, if j = i then 0 else |E i j|) * v i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hnn : 0 ≤ ∑ i : Fin n, (E i i - ∑ j : Fin n, if j = i then 0 else |E i j|) * v i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hdd i]) (sq_nonneg _)
    linarith
  linarith

/-- Master PSD soundness theorem: if every row `i < n` passes `checkRowNat`, `W` is symmetric
`n × n`, `R` has `n` rows each of length `≤ m`, and `S2 > 0`, `DEN > 0`, then `W` is PSD! -/
theorem choleskyNat_psd_sound {S2 DEN n m : Nat} (hS2 : 0 < S2) (W R : List (List SNat))
    (hWlen : W.length = n) (hRlen : R.length = n)
    (hWrows : ∀ i : Fin n, (W.getD i.val []).length = n)
    (hRrows : ∀ i : Fin n, (R.getD i.val []).length ≤ m)
    (hWsymm : ∀ i j : Fin n, matEntry W i.val j.val = matEntry W j.val i.val)
    (hcheck : ∀ i : Fin n, checkRowNat S2 DEN (W.getD i.val []) (R.getD i.val []) R i.val = true)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntry W i.val j.val * v i * v j := by
  let E : Fin n → Fin n → ℝ := fun i j => resEntry S2 DEN W R i.val j.val
  have hEsymm : ∀ i j : Fin n, E i j = E j i := by
    intro i j
    simp only [E, resEntry, hWsymm i j, dotReal_comm]
  have hEdd : ∀ i : Fin n, E i i ≥ ∑ j : Fin n, if j = i then 0 else |E i j| := by
    intro i
    have hrow := checkRowNat_sound S2 DEN W R i.val (by omega) (by omega)
      (by rw [hWlen]; exact hWrows i) (hcheck i)
    have hsum : (∑ j : Fin W.length, if j.val = i.val then 0 else |resEntry S2 DEN W R i.val j.val|) =
        ∑ j : Fin n, if j = i then 0 else |E i j| := by
      refine Finset.sum_equiv (Fin.castOrderIso hWlen).toEquiv (fun _ => by simp) fun j _ => ?_
      simp only [E, Fin.ext_iff, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
    rw [hsum] at hrow
    exact hrow
  have hE_nn := diag_dom_quad_nonneg E hEsymm hEdd v
  have hR_nn : 0 ≤ (DEN : ℝ) * ∑ k : Fin m, (∑ i : Fin n, getSNatR (R.getD i.val []) k.val * v i) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg DEN) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hid :
      (S2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, matEntry W i.val j.val * v i * v j) =
      (DEN : ℝ) * (∑ k : Fin m, (∑ i : Fin n, getSNatR (R.getD i.val []) k.val * v i) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j) := by
    have hR_exp :
        (∑ k : Fin m, (∑ i : Fin n, getSNatR (R.getD i.val []) k.val * v i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, dotReal (R.getD i.val []) (R.getD j.val []) * v i * v j := by
      calc (∑ k : Fin m, (∑ i : Fin n, getSNatR (R.getD i.val []) k.val * v i) ^ 2)
          = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              (getSNatR (R.getD i.val []) k.val * getSNatR (R.getD j.val []) k.val) * v i * v j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n,
              (getSNatR (R.getD i.val []) k.val * getSNatR (R.getD j.val []) k.val) * v i * v j :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
              (getSNatR (R.getD i.val []) k.val * getSNatR (R.getD j.val []) k.val) * v i * v j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, dotReal (R.getD i.val []) (R.getD j.val []) * v i * v j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [dotReal_eq_sum_fin _ _ m (hRrows i), Finset.sum_mul, Finset.sum_mul]
    rw [hR_exp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [E, resEntry]
    ring
  have hS2_pos : (0 : ℝ) < (S2 : ℝ) := Nat.cast_pos.mpr hS2
  nlinarith


/-- Pure structural equality on `SNat` (note `SNat.p 0` and `SNat.m 0` are handled via `toReal` or equal form). -/
def SNat.beq : SNat → SNat → Bool
  | .p a, .p b => Nat.beq a b
  | .m a, .m b => Nat.beq a b
  | _, _ => false

/-- Check symmetry and dimensions of `W` and `R` in pure Bool. -/
def checkMatMeta (n : Nat) (W R : List (List SNat)) : Bool :=
  Nat.beq W.length n &&
  Nat.beq R.length n &&
  (List.range n).all (fun i =>
    Nat.beq (W.getD i []).length n &&
    Nat.ble (R.getD i []).length n &&
    (List.range n).all (fun j =>
      SNat.beq ((W.getD i []).getD j (SNat.p 0)) ((W.getD j []).getD i (SNat.p 0))))

/-- Check `checkRowNat` for all rows `i ∈ [lo, hi)`. -/
def checkRowsRange (S2 DEN lo hi : Nat) (W R : List (List SNat)) : Bool :=
  (List.range (Nat.sub hi lo)).all fun d =>
    let i := Nat.add lo d
    checkRowNat S2 DEN (W.getD i []) (R.getD i []) R i

lemma SNat.beq_sound (a b : SNat) (h : SNat.beq a b = true) : a.toReal = b.toReal := by
  cases a <;> cases b <;> simp [SNat.beq, SNat.toReal, Nat.beq_eq] at h ⊢
  · exact h
  · exact h

lemma checkMatMeta_sound (n : Nat) (W R : List (List SNat)) (h : checkMatMeta n W R = true) :
    W.length = n ∧ R.length = n ∧
    (∀ i : Fin n, (W.getD i.val []).length = n) ∧
    (∀ i : Fin n, (R.getD i.val []).length ≤ n) ∧
    (∀ i j : Fin n, matEntry W i.val j.val = matEntry W j.val i.val) := by
  simp only [checkMatMeta, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1.1, h.1.2, fun i => (h.2 i.val i.isLt).1.1, fun i => (h.2 i.val i.isLt).1.2, fun i j => ?_⟩
  have heq := SNat.beq_sound _ _ ((h.2 i.val i.isLt).2 j.val j.isLt)
  have hiW : i.val < W.length := by rw [h.1.1]; exact i.isLt
  have hjW : j.val < W.length := by rw [h.1.1]; exact j.isLt
  have hri : j.val < W[i.val].length := by
    have hlen := (h.2 i.val i.isLt).1.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW, Option.getD_some] at hlen
    rw [hlen]; exact j.isLt
  have hrj : i.val < W[j.val].length := by
    have hlen := (h.2 j.val j.isLt).1.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW, Option.getD_some] at hlen
    rw [hlen]; exact i.isLt
  simp only [matEntry, getSNatR, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiW, List.getElem?_eq_getElem hjW, Option.getD_some,
    List.getElem?_eq_getElem hri, List.getElem?_eq_getElem hrj] at heq ⊢
  exact heq

lemma checkRowsRange_sound (S2 DEN lo hi : Nat) (W R : List (List SNat))
    (h : checkRowsRange S2 DEN lo hi W R = true) :
    ∀ i : Nat, lo ≤ i → i < hi → checkRowNat S2 DEN (W.getD i []) (R.getD i []) R i = true := by
  intro i hlo hhi
  simp only [checkRowsRange, List.all_eq_true, List.mem_range, Nat.sub_eq, Nat.add_eq] at h
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- One-liner PSD soundness from `checkMatMeta` + row-check proof! -/
theorem choleskyNat_psd_of_checks {S2 DEN n : Nat} (hS2 : 0 < S2) (W R : List (List SNat))
    (hmeta : checkMatMeta n W R = true)
    (hrows : ∀ i : Fin n, checkRowNat S2 DEN (W.getD i.val []) (R.getD i.val []) R i.val = true)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntry W i.val j.val * v i * v j := by
  have hm := checkMatMeta_sound n W R hmeta
  exact choleskyNat_psd_sound hS2 W R hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 hrows v

end Octahedron
