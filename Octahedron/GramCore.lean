module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Octahedron.CholeskyNat
public import Octahedron.HermiteFourier
public import Octahedron.Kronecker

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedron.GramCore

Core definitions and soundness proofs for the 10-irrep Gram quadratic form:
- Pure GMP-`Nat` `SNat` arithmetic (`snatAdd`, `snatSub`, `snatMul`, `quadSNatUpper`)
- `evalBasisScaled`, `evalQuadScaled`, and exact `SNat` evaluator `evalQuadInt`
- Boolean structural checkers for parity/degree (`IsEvenPoly3 15` & `IsEvenIntPolyL1 15`),
  and `S₃`-invariance (`swap01` / `swap12`) of 1D, 2D (`Eg`/`Eu`), and 3D (`T*`) blocks.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-! ### Part 1: `SNat` Arithmetic & `toReal` Soundness -/

abbrev BasisTerm := SNat × Nat × Nat × Nat

@[inline] def snatSub (pos neg : Nat) : SNat :=
  if Nat.ble neg pos then SNat.p (Nat.sub pos neg) else SNat.m (Nat.sub neg pos)

@[inline] def snatAdd : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => snatSub a b
  | .m a, .p b => snatSub b a

@[inline] def snatNeg : SNat → SNat
  | .p a => .m a
  | .m a => .p a

@[inline] def snatMul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

@[inline] def snatScaleN (k : Nat) : SNat → SNat
  | .p a => .p (Nat.mul k a)
  | .m a => .m (Nat.mul k a)

@[inline] def snatAbs : SNat → Nat
  | .p a => a
  | .m a => a

@[inline] def snatIsZero : SNat → Bool
  | .p 0 => true
  | .m 0 => true
  | _ => false

lemma snatSub_toReal (pos neg : Nat) : (snatSub pos neg).toReal = (pos : ℝ) - (neg : ℝ) := by
  unfold snatSub
  by_cases h : neg ≤ pos
  · have hb : Nat.ble neg pos = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]
  · have hlt : pos ≤ neg := by omega
    have hb : Nat.ble neg pos = false := by
      cases hc : Nat.ble neg pos
      · rfl
      · exfalso; exact h (Nat.ble_eq.mp hc)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt]
    ring

lemma snatAdd_toReal (x y : SNat) : (snatAdd x y).toReal = x.toReal + y.toReal := by
  cases x <;> cases y
  · simp [snatAdd, SNat.toReal, Nat.add_eq]
  · dsimp only [snatAdd]; rw [snatSub_toReal]; simp [SNat.toReal]; ring
  · dsimp only [snatAdd]; rw [snatSub_toReal]; simp [SNat.toReal]; ring
  · simp [snatAdd, SNat.toReal, Nat.add_eq]; ring

lemma snatNeg_toReal (x : SNat) : (snatNeg x).toReal = -x.toReal := by
  cases x <;> simp [snatNeg, SNat.toReal]

lemma snatMul_toReal (x y : SNat) : (snatMul x y).toReal = x.toReal * y.toReal := by
  cases x <;> cases y <;> simp [snatMul, SNat.toReal, Nat.mul_eq]

lemma snatScaleN_toReal (k : Nat) (x : SNat) : (snatScaleN k x).toReal = (k : ℝ) * x.toReal := by
  cases x <;> simp [snatScaleN, SNat.toReal, Nat.mul_eq]

lemma snatAbs_eq_toInt_natAbs (x : SNat) : snatAbs x = x.toInt.natAbs := by
  cases x <;> simp [snatAbs, SNat.toInt]

lemma snatIsZero_sound (x : SNat) (h : snatIsZero x = true) : x.toReal = 0 := by
  cases x with
  | p a => cases a <;> simp [snatIsZero, SNat.toReal] at h ⊢
  | m a => cases a <;> simp [snatIsZero, SNat.toReal] at h ⊢

/-- Fast repeated squaring `x^(2^k)` for constructing Kronecker points. -/
def sqIter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sqIter k (Nat.mul x x)

/-! ### Part 2: Exact Hermite Table in `SNat` -/

/-- Build `[H_0(x), H_1(x), ..., H_15(x)]` in pure `SNat` using the 3-term recurrence. -/
def hermTableGo (x2 : Nat) : Nat → Nat → SNat → SNat → List SNat
  | 0, _, _, _ => []
  | rem + 1, k, hPrev2, hPrev1 =>
    -- computes H_{k+1} = 2*x*H_k - 2*k*H_{k-1}
    let nxt := snatAdd (snatScaleN x2 hPrev1) (snatNeg (snatScaleN (Nat.mul 2 k) hPrev2))
    nxt :: hermTableGo x2 rem (Nat.add k 1) hPrev1 nxt

def hermTable16 (x : Nat) : List SNat :=
  let h0 := SNat.p 1
  let h1 := SNat.p (Nat.mul 2 x)
  h0 :: h1 :: hermTableGo (Nat.mul 2 x) 14 1 h0 h1

lemma hermTableGo_spec (x : Nat) : ∀ (rem k : Nat) (hPrev2 hPrev1 : SNat),
    hPrev2.toReal = hermitePhys (k - 1) (x : ℝ) →
    hPrev1.toReal = hermitePhys k (x : ℝ) →
    1 ≤ k →
    (hermTableGo (Nat.mul 2 x) rem k hPrev2 hPrev1).length = rem ∧
    ∀ j < rem,
      ((hermTableGo (Nat.mul 2 x) rem k hPrev2 hPrev1).getD j (SNat.p 0)).toReal =
        hermitePhys (k + 1 + j) (x : ℝ)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | rem + 1, k, hPrev2, hPrev1, hp2, hp1, hk => by
    let nxt := snatAdd (snatScaleN (Nat.mul 2 x) hPrev1) (snatNeg (snatScaleN (Nat.mul 2 k) hPrev2))
    have hnxt : nxt.toReal = hermitePhys (k + 1) (x : ℝ) := by
      have hk1 : k + 1 = (k - 1) + 2 := by omega
      have hkm : (k - 1) + 1 = k := by omega
      rw [hk1]
      simp only [nxt, snatAdd_toReal, snatScaleN_toReal, snatNeg_toReal, hp1, hp2, Nat.mul_eq,
        Nat.cast_mul, Nat.cast_ofNat, hermitePhys]
      rw [hkm]
      ring
    have ih := hermTableGo_spec x rem (Nat.add k 1) hPrev1 nxt (by simpa [Nat.add_eq] using hp1)
      (by simpa [Nat.add_eq] using hnxt) (by simp [Nat.add_eq])
    refine ⟨by dsimp only [hermTableGo]; rw [List.length_cons, ih.1], fun j hj => ?_⟩
    cases j with
    | zero => dsimp only [hermTableGo, List.getD_cons_zero]; exact hnxt
    | succ j' =>
      simp only [hermTableGo, List.getD_cons_succ]
      have h := ih.2 j' (by omega)
      have heq : Nat.add k 1 + 1 + j' = k + 1 + (j' + 1) := by simp [Nat.add_eq]; omega
      rw [heq] at h
      exact h

lemma hermTable16_getD (x a : Nat) (ha : a ≤ 15) :
    ((hermTable16 x).getD a (SNat.p 0)).toReal = hermitePhys a (x : ℝ) := by
  rcases a with _ | _ | a'
  · simp [hermTable16, SNat.toReal, hermitePhys]
  · simp [hermTable16, SNat.toReal, hermitePhys, Nat.mul_eq]
  · simp only [hermTable16, List.getD_cons_succ]
    have h := (hermTableGo_spec x 14 1 (SNat.p 1) (SNat.p (Nat.mul 2 x))
      (by simp [SNat.toReal, hermitePhys])
      (by simp [SNat.toReal, hermitePhys, Nat.mul_eq]) (le_refl 1)).2 a' (by omega)
    have heq : 1 + 1 + a' = a' + 2 := by omega
    rw [heq] at h
    exact h

/-! ### Part 3: Basis Evaluation & Upper-Triangle Quadratic Form -/

/-- Real evaluation of one scaled basis entry `List BasisTerm`. -/
noncomputable def evalBasisScaled : List BasisTerm → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, a, b, k) :: rest, w0, w1, w2 =>
    c.toReal * hermitePhys a w0 * hermitePhys b w1 * hermitePhys k w2 +
      evalBasisScaled rest w0 w1 w2

/-- Pure `SNat` evaluation of one scaled basis entry using precomputed Hermite tables. -/
def evalBasisInt (h0 h1 h2 : List SNat) : List BasisTerm → SNat → SNat
  | [], acc => acc
  | (c, a, b, k) :: rest, acc =>
    let va := h0.getD a (SNat.p 0)
    let vb := h1.getD b (SNat.p 0)
    let vk := h2.getD k (SNat.p 0)
    let prod := snatMul (snatMul (snatMul c va) vb) vk
    evalBasisInt h0 h1 h2 rest (snatAdd acc prod)

lemma evalBasisInt_toReal (x0 x1 x2 : Nat) : ∀ (terms : List BasisTerm) (acc : SNat),
    (∀ t ∈ terms, t.2.1 ≤ 15 ∧ t.2.2.1 ≤ 15 ∧ t.2.2.2 ≤ 15) →
    (evalBasisInt (hermTable16 x0) (hermTable16 x1) (hermTable16 x2) terms acc).toReal =
      acc.toReal + evalBasisScaled terms (x0 : ℝ) (x1 : ℝ) (x2 : ℝ)
  | [], acc, _ => by simp [evalBasisInt, evalBasisScaled]
  | (c, a, b, k) :: rest, acc, hbd => by
    have hhead := hbd (c, a, b, k) (List.mem_cons_self ..)
    have htail : ∀ t ∈ rest, t.2.1 ≤ 15 ∧ t.2.2.1 ≤ 15 ∧ t.2.2.2 ≤ 15 :=
      fun t ht => hbd t (List.mem_cons_of_mem _ ht)
    simp only [evalBasisInt, evalBasisScaled]
    rw [evalBasisInt_toReal x0 x1 x2 rest _ htail]
    simp only [snatAdd_toReal, snatMul_toReal,
      hermTable16_getD x0 a hhead.1, hermTable16_getD x1 b hhead.2.1, hermTable16_getD x2 k hhead.2.2]
    ring

/-- Real quadratic form `∑ i, ∑ j, W[i][j] * v_i * v_j`. -/
noncomputable def evalQuadScaled (n : Nat) (W : List (List SNat))
    (basis : List (List BasisTerm)) (w0 w1 w2 : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    matEntry W i.val j.val *
      evalBasisScaled (basis.getD i.val []) w0 w1 w2 *
      evalBasisScaled (basis.getD j.val []) w0 w1 w2

/-- Helper: drop the first `k` elements of a list (tail-recursive). -/
def dropN {α : Type*} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropN k xs

lemma dropN_eq_drop {α : Type*} : ∀ (k : Nat) (xs : List α), dropN k xs = xs.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => by simp [dropN, dropN_eq_drop k xs]

/-- Upper-triangle signed quadratic form `∑_i v_i * (W[i][i]*v_i + 2 * ∑_{j > i} W[i][j]*v_j)`,
    skipping rows where `v_i = 0`! -/
def quadUpperGo : Nat → List (List SNat) → List SNat → Nat → Nat → Nat × Nat
  | _, [], _, pos, neg => (pos, neg)
  | _, _, [], pos, neg => (pos, neg)
  | i, row :: rs, vi :: vs, pos, neg =>
    if snatIsZero vi then
      quadUpperGo (Nat.add i 1) rs vs pos neg
    else
      let tailRow := dropN i row
      match tailRow with
      | [] => quadUpperGo (Nat.add i 1) rs vs pos neg
      | wii :: offRow =>
        let diagTerm := snatMul wii vi
        let offDot := dotSNat offRow vs 0 0
        -- sum_j_ge_i = diagTerm + 2 * (offDot.1 - offDot.2)
        let rPos := match diagTerm with
          | .p a => Nat.add a (Nat.mul 2 offDot.1)
          | .m _ => Nat.mul 2 offDot.1
        let rNeg := match diagTerm with
          | .p _ => Nat.mul 2 offDot.2
          | .m a => Nat.add a (Nat.mul 2 offDot.2)
        match vi with
        | .p a =>
          quadUpperGo (Nat.add i 1) rs vs (Nat.add pos (Nat.mul a rPos)) (Nat.add neg (Nat.mul a rNeg))
        | .m a =>
          quadUpperGo (Nat.add i 1) rs vs (Nat.add pos (Nat.mul a rNeg)) (Nat.add neg (Nat.mul a rPos))

def quadSNatUpper (W : List (List SNat)) (v : List SNat) : SNat :=
  let pr := quadUpperGo 0 W v 0 0
  snatSub pr.1 pr.2

/-- Soundness of `quadUpperGo`: computes `∑_{i ≥ k} v_i * (W[i][i]*v_i + 2*∑_{j > i} W[i][j]*v_j)`. -/
lemma quadUpperGo_toReal (W : List (List SNat)) (v : List SNat) (n : Nat)
    (hWlen : W.length = n) (hvlen : v.length = n)
    (hWrows : ∀ i : Fin n, (W.getD i.val []).length = n) :
    ∀ (k : Nat) (_hk : k ≤ n) (pos neg : Nat),
      let pr := quadUpperGo k (W.drop k) (v.drop k) pos neg
      (pr.1 : ℝ) - (pr.2 : ℝ) = ((pos : ℝ) - (neg : ℝ)) +
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val),
          getSNatR v i.val *
            (matEntry W i.val i.val * getSNatR v i.val +
              2 * ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i.val < j.val),
                matEntry W i.val j.val * getSNatR v j.val) := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro pos neg
    have hkn : k = n := by omega
    subst hkn
    have hWdrop : W.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hvdrop : v.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hemp : (Finset.univ : Finset (Fin k)).filter (fun i => k ≤ i.val) = ∅ := by
      ext i; simp
    simp [hWdrop, hvdrop, quadUpperGo, hemp]
  | succ r ih =>
    intro pos neg
    have hlt : k < n := by omega
    let kf : Fin n := ⟨k, hlt⟩
    have hWdrop : W.drop k = W.getD k [] :: W.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : k < W.length)]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < W.length), Option.getD_some]
    have hvdrop : v.drop k = v.getD k (SNat.p 0) :: v.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : k < v.length)]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < v.length), Option.getD_some]
    have hrow_len : (W.getD k []).length = n := hWrows kf
    have htail_row : dropN k (W.getD k []) = (W.getD k []).getD k (SNat.p 0) :: (W.getD k []).drop (k + 1) := by
      rw [dropN_eq_drop, List.drop_eq_getElem_cons (by omega : k < (W.getD k []).length)]
      congr 1
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < (W.getD k []).length), Option.getD_some]
    have hsplit_fin :
        (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val) =
        insert kf ((Finset.univ : Finset (Fin n)).filter (fun i => k + 1 ≤ i.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kf]
      omega
    have hnotmem : kf ∉ (Finset.univ : Finset (Fin n)).filter (fun i => k + 1 ≤ i.val) := by
      simp [kf]
    have hvi_eq : (v.getD k (SNat.p 0)).toReal = getSNatR v k := by
      simp only [getSNatR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < v.length),
        Option.getD_some]
    have hwkk_eq : ((W.getD k []).getD k (SNat.p 0)).toReal = matEntry W k k := by
      simp only [matEntry, getSNatR, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : k < W.length), Option.getD_some]
      have hkl : k < W[k].length := by
        have := hrow_len
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < W.length), Option.getD_some] at this
        omega
      rw [List.getElem?_eq_getElem hkl, Option.getD_some]
    rw [hWdrop, hvdrop]
    simp only [quadUpperGo, Nat.add_eq]
    by_cases hz : snatIsZero (v.getD k (SNat.p 0)) = true
    · simp only [hz, ↓reduceIte]
      have hih := ih (k + 1) (by omega) (by omega) pos neg
      rw [hih, hsplit_fin, Finset.sum_insert hnotmem]
      have hv0 : getSNatR v k = 0 := by rw [← hvi_eq]; exact snatIsZero_sound _ hz
      simp only [kf, hv0, zero_mul, zero_add]
    · have hzf : snatIsZero (v.getD k (SNat.p 0)) = false := by
        cases hc : snatIsZero (v.getD k (SNat.p 0)) <;> simp_all
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, htail_row]
      -- Compute dotSNat on off-diagonal tail
      have hoff_eq :
          let offDot := dotSNat ((W.getD k []).drop (k + 1)) (v.drop (k + 1)) 0 0
          (offDot.1 : ℝ) - (offDot.2 : ℝ) =
            ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => k < j.val),
              matEntry W k j.val * getSNatR v j.val := by
        dsimp only
        rw [dotSNat_spec]
        simp only [Nat.cast_zero, sub_self, zero_add]
        have hdot_len : ((W.getD k []).drop (k + 1)).length = n - (k + 1) := by
          rw [List.length_drop, hrow_len]
        rw [dotReal_eq_sum_fin _ _ (n - (k + 1)) (le_of_eq hdot_len)]
        refine Finset.sum_bij (fun (t : Fin (n - (k + 1))) _ => ⟨k + 1 + t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t _; simp; omega
        · intro t1 _ t2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro t _
          have htW : k + 1 + t.val < (W.getD k []).length := by omega
          have htv : k + 1 + t.val < v.length := by omega
          have h1 : getSNatR ((W.getD k []).drop (k + 1)) t.val = matEntry W k (k + 1 + t.val) := by
            simp only [matEntry, getSNatR, List.getElem?_drop, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : k < W.length), Option.getD_some]
          have h2 : getSNatR (v.drop (k + 1)) t.val = getSNatR v (k + 1 + t.val) := by
            simp only [getSNatR, List.getElem?_drop]
          rw [h1, h2]
      -- Now match on `v.getD k (SNat.p 0)` and apply IH!
      generalize hvk : v.getD k (SNat.p 0) = vk at hvi_eq ⊢
      set offDot := dotSNat ((W.getD k []).drop (k + 1)) (v.drop (k + 1)) 0 0
      set diagTerm := snatMul ((W.getD k []).getD k (SNat.p 0)) vk
      have hdiagR : diagTerm.toReal = matEntry W k k * getSNatR v k := by
        simp only [diagTerm, snatMul_toReal, hwkk_eq, hvi_eq]
      let rPos := match diagTerm with
        | .p a => Nat.add a (Nat.mul 2 offDot.1)
        | .m _ => Nat.mul 2 offDot.1
      let rNeg := match diagTerm with
        | .p _ => Nat.mul 2 offDot.2
        | .m a => Nat.add a (Nat.mul 2 offDot.2)
      have hrDiff : (rPos : ℝ) - (rNeg : ℝ) =
          matEntry W k k * getSNatR v k +
            2 * ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => k < j.val),
              matEntry W k j.val * getSNatR v j.val := by
        have hdt : (rPos : ℝ) - (rNeg : ℝ) = diagTerm.toReal + 2 * ((offDot.1 : ℝ) - (offDot.2 : ℝ)) := by
          dsimp only [rPos, rNeg]
          cases diagTerm with
          | p a => simp only [SNat.toReal, Nat.add_eq, Nat.mul_eq]; push_cast; ring
          | m a => simp only [SNat.toReal, Nat.add_eq, Nat.mul_eq]; push_cast; ring
        rw [hdt, hdiagR, hoff_eq]
      cases vk with
      | p a =>
        have haR : (a : ℝ) = getSNatR v k := hvi_eq
        have hih := ih (k + 1) (by omega) (by omega)
          (Nat.add pos (Nat.mul a rPos)) (Nat.add neg (Nat.mul a rNeg))
        simp only [rPos, rNeg, diagTerm, offDot, Nat.add_eq] at hih hrDiff ⊢
        rw [hih, hsplit_fin, Finset.sum_insert hnotmem]
        simp only [Nat.mul_eq, Nat.cast_add, Nat.cast_mul, kf]
        rw [← haR] at hrDiff ⊢
        linear_combination (a : ℝ) * hrDiff
      | m a =>
        have haR : -(a : ℝ) = getSNatR v k := hvi_eq
        have hih := ih (k + 1) (by omega) (by omega)
          (Nat.add pos (Nat.mul a rNeg)) (Nat.add neg (Nat.mul a rPos))
        simp only [rPos, rNeg, diagTerm, offDot, Nat.add_eq] at hih hrDiff ⊢
        rw [hih, hsplit_fin, Finset.sum_insert hnotmem]
        simp only [Nat.mul_eq, Nat.cast_add, Nat.cast_mul, kf]
        rw [← haR] at hrDiff ⊢
        linear_combination -(a : ℝ) * hrDiff

/-- Master soundness theorem for `quadSNatUpper`: for symmetric `n × n` `W` and length-`n` `v`,
    `(quadSNatUpper W v).toReal = ∑ i, ∑ j, matEntry W i j * v_i * v_j`. -/
theorem quadSNatUpper_toReal (W : List (List SNat)) (v : List SNat) (n : Nat)
    (hWlen : W.length = n) (hvlen : v.length = n)
    (hWrows : ∀ i : Fin n, (W.getD i.val []).length = n)
    (hWsymm : ∀ i j : Fin n, matEntry W i.val j.val = matEntry W j.val i.val) :
    (quadSNatUpper W v).toReal =
      ∑ i : Fin n, ∑ j : Fin n, matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val := by
  unfold quadSNatUpper
  rw [snatSub_toReal]
  have h0 := quadUpperGo_toReal W v n hWlen hvlen hWrows 0 (Nat.zero_le n) 0 0
  simp only [List.drop_zero, Nat.cast_zero, sub_self, zero_add] at h0
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [hfilt] at h0
  rw [h0]
  -- Split `∑ i, ∑ j` into diagonal + upper + lower, and use symmetry of W!
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val) =
      matEntry W i.val i.val * getSNatR v i.val * getSNatR v i.val +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j = i)]
    have heq_i : Finset.univ.filter (fun j : Fin n => j = i) = {i} := by ext j; simp
    rw [heq_i, Finset.sum_singleton]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i.val < j.val))
        (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hunion : Finset.univ.filter (fun j : Fin n => ¬j = i) =
        Finset.univ.filter (fun j : Fin n => i.val < j.val) ∪
        Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlow_eq_up :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hWsymm j i]
    split_ifs <;> ring
  rw [hlow_eq_up, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hRHS : getSNatR v i.val * (matEntry W i.val i.val * getSNatR v i.val +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          matEntry W i.val j.val * getSNatR v j.val) =
      matEntry W i.val i.val * getSNatR v i.val * getSNatR v i.val +
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        matEntry W i.val j.val * getSNatR v i.val * getSNatR v j.val := by
    rw [mul_add, ← mul_assoc]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hRHS]; ring

/-! ### Part 4: Structural Checkers for Parity/Degree (`IsEvenPoly3 15` & `IsEvenIntPolyL1 15`) -/

def checkTermParDeg (p0 p1 p2 : Nat) (t : BasisTerm) : Bool :=
  let (_, a, b, k) := t
  Nat.beq (Nat.mod a 2) p0 &&
  Nat.beq (Nat.mod b 2) p1 &&
  Nat.beq (Nat.mod k 2) p2 &&
  Nat.ble (Nat.add (Nat.add a b) k) 15

def checkBasisParDeg (p0 p1 p2 n : Nat) (basis : List (List BasisTerm)) : Bool :=
  Nat.beq basis.length n &&
  basis.all fun row => row.all (checkTermParDeg p0 p1 p2)

/-- Compute exact `L¹` bound for `evalBasisScaled row (·) b c` for any `b, c ≤ 7`. -/
def H7Bound (n : Nat) : Nat := L1H n * 7 ^ n

def termL1Bound7 (t : BasisTerm) : Nat :=
  let (co, a, b, k) := t
  snatAbs co * L1H a * H7Bound b * H7Bound k

def rowL1Bound7 : List BasisTerm → Nat
  | [] => 0
  | t :: rest => termL1Bound7 t + rowL1Bound7 rest

lemma checkTermParDeg_sound (p0 p1 p2 : Nat) (t : BasisTerm)
    (h : checkTermParDeg p0 p1 p2 t = true) :
    t.2.1 % 2 = p0 ∧ t.2.2.1 % 2 = p1 ∧ t.2.2.2 % 2 = p2 ∧ t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15 := by
  rcases t with ⟨co, a, b, k⟩
  simp only [checkTermParDeg, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Product of two `evalBasisScaled` rows with the same parity `(p0, p1, p2)` and degree `≤ 15`
    is an `IsEvenPoly3 15` polynomial! -/
lemma evalBasisScaled_mul_evenPoly3 (p0 p1 p2 : Nat) :
    ∀ (r1 r2 : List BasisTerm),
    (∀ t ∈ r1, checkTermParDeg p0 p1 p2 t = true) →
    (∀ t ∈ r2, checkTermParDeg p0 p1 p2 t = true) →
    IsEvenPoly3 15 (fun w0 w1 w2 => evalBasisScaled r1 w0 w1 w2 * evalBasisScaled r2 w0 w1 w2)
  | [], _, _, _ => by simpa [evalBasisScaled] using IsEvenPoly3.zero 15
  | (c1, a1, b1, k1) :: rest1, r2, h1, h2 => by
    have hr1 : IsEvenPoly3 15 (fun w0 w1 w2 =>
        evalBasisScaled rest1 w0 w1 w2 * evalBasisScaled r2 w0 w1 w2) :=
      evalBasisScaled_mul_evenPoly3 p0 p1 p2 rest1 r2
        (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) h2
    have hhead_mul : ∀ (rs : List BasisTerm), (∀ t ∈ rs, checkTermParDeg p0 p1 p2 t = true) →
        IsEvenPoly3 15 (fun w0 w1 w2 =>
          (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 w1 * hermitePhys k1 w2) *
            evalBasisScaled rs w0 w1 w2) := by
      intro rs hrs
      induction rs with
      | nil => simpa [evalBasisScaled] using IsEvenPoly3.zero 15
      | cons t2 rest2 ih2 =>
        rcases t2 with ⟨c2, a2, b2, k2⟩
        have ht1 := checkTermParDeg_sound p0 p1 p2 (c1, a1, b1, k1) (h1 _ (List.mem_cons_self ..))
        have ht2 := checkTermParDeg_sound p0 p1 p2 (c2, a2, b2, k2) (hrs _ (List.mem_cons_self ..))
        dsimp only at ht1 ht2
        have hsep : IsEvenPoly3 15 (fun w0 w1 w2 =>
            (hermitePhys a1 w0 * hermitePhys a2 w0) *
            (hermitePhys b1 w1 * hermitePhys b2 w1) *
            (hermitePhys k1 w2 * hermitePhys k2 w2)) :=
          IsEvenPoly3.sep (by omega)
            (hermitePhys_mul_even_L1 (by omega))
            (hermitePhys_mul_even_L1 (by omega))
            (hermitePhys_mul_even_L1 (by omega))
        have hterm : IsEvenPoly3 15 (fun w0 w1 w2 =>
            (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 w1 * hermitePhys k1 w2) *
            (c2.toReal * hermitePhys a2 w0 * hermitePhys b2 w1 * hermitePhys k2 w2)) := by
          have hs := hsep.smul (c1.toReal * c2.toReal)
          rcases hs with ⟨c, hc⟩
          exact ⟨c, fun w0 w1 w2 => by rw [← hc w0 w1 w2]; ring⟩
        have hrest := ih2 (fun t ht => hrs t (List.mem_cons_of_mem _ ht))
        rcases hterm.add hrest with ⟨c, hc⟩
        exact ⟨c, fun w0 w1 w2 => by simp only [evalBasisScaled, mul_add]; exact hc w0 w1 w2⟩
    rcases (hhead_mul r2 h2).add hr1 with ⟨c, hc⟩
    exact ⟨c, fun w0 w1 w2 => by simp only [evalBasisScaled, add_mul]; exact hc w0 w1 w2⟩

/-- Product of two `evalBasisScaled` rows at fixed `b, c ≤ 7` satisfies `IsEvenIntPolyL1 15 (rowL1Bound7 r1 * rowL1Bound7 r2)`! -/
lemma evalBasisScaled_mul_evenL1 (p0 p1 p2 b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    ∀ (r1 r2 : List BasisTerm),
    (∀ t ∈ r1, checkTermParDeg p0 p1 p2 t = true) →
    (∀ t ∈ r2, checkTermParDeg p0 p1 p2 t = true) →
    IsEvenIntPolyL1 15 (rowL1Bound7 r1 * rowL1Bound7 r2)
      (fun w0 => evalBasisScaled r1 w0 (b : ℝ) (c : ℝ) * evalBasisScaled r2 w0 (b : ℝ) (c : ℝ))
  | [], _, _, _ => by
    have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
    exact ⟨fun _ => 0, by simpa [rowL1Bound7] using h0, fun _ => by simp [evalBasisScaled]⟩
  | (c1, a1, b1, k1) :: rest1, r2, h1, h2 => by
    have hhead : ∀ (rs : List BasisTerm), (∀ t ∈ rs, checkTermParDeg p0 p1 p2 t = true) →
        IsEvenIntPolyL1 15 (termL1Bound7 (c1, a1, b1, k1) * rowL1Bound7 rs)
          (fun w0 => (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 (b : ℝ) * hermitePhys k1 (c : ℝ)) *
            evalBasisScaled rs w0 (b : ℝ) (c : ℝ)) := by
      intro rs hrs
      induction rs with
      | nil =>
        have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
        exact ⟨fun _ => 0, by simpa [rowL1Bound7] using h0, fun _ => by simp [evalBasisScaled]⟩
      | cons t2 rest2 ih2 =>
        rcases t2 with ⟨c2, a2, b2, k2⟩
        have ht1 := checkTermParDeg_sound p0 p1 p2 (c1, a1, b1, k1) (h1 _ (List.mem_cons_self ..))
        have ht2 := checkTermParDeg_sound p0 p1 p2 (c2, a2, b2, k2) (hrs _ (List.mem_cons_self ..))
        dsimp only at ht1 ht2
        rcases hermitePhys_nat_int_bound b1 b with ⟨zb1, hzb1_eq, hzb1_bd⟩
        rcases hermitePhys_nat_int_bound k1 c with ⟨zk1, hzk1_eq, hzk1_bd⟩
        rcases hermitePhys_nat_int_bound b2 b with ⟨zb2, hzb2_eq, hzb2_bd⟩
        rcases hermitePhys_nat_int_bound k2 c with ⟨zk2, hzk2_eq, hzk2_bd⟩
        have hbm : max b 1 ≤ 7 := by omega
        have hcm : max c 1 ≤ 7 := by omega
        have hzb1_7 : zb1.natAbs ≤ H7Bound b1 := le_trans hzb1_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
        have hzk1_7 : zk1.natAbs ≤ H7Bound k1 := le_trans hzk1_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
        have hzb2_7 : zb2.natAbs ≤ H7Bound b2 := le_trans hzb2_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
        have hzk2_7 : zk2.natAbs ≤ H7Bound k2 := le_trans hzk2_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
        let coef : ℤ := c1.toInt * zb1 * zk1 * (c2.toInt * zb2 * zk2)
        have hcoef_bd : coef.natAbs * (L1H a1 * L1H a2) ≤
            termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2) := by
          have hcabs : coef.natAbs = snatAbs c1 * zb1.natAbs * zk1.natAbs * (snatAbs c2 * zb2.natAbs * zk2.natAbs) := by
            simp only [coef, Int.natAbs_mul, snatAbs_eq_toInt_natAbs]
          rw [hcabs]
          have h1' : snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1 ≤ termL1Bound7 (c1, a1, b1, k1) := by
            simp only [termL1Bound7]
            have := Nat.mul_le_mul (Nat.mul_le_mul_left (snatAbs c1) hzb1_7) hzk1_7
            calc snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1
                = (snatAbs c1 * zb1.natAbs * zk1.natAbs) * L1H a1 := rfl
              _ ≤ (snatAbs c1 * H7Bound b1 * H7Bound k1) * L1H a1 := Nat.mul_le_mul_right _ this
              _ = snatAbs c1 * L1H a1 * H7Bound b1 * H7Bound k1 := by ring
          have h2' : snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2 ≤ termL1Bound7 (c2, a2, b2, k2) := by
            simp only [termL1Bound7]
            have := Nat.mul_le_mul (Nat.mul_le_mul_left (snatAbs c2) hzb2_7) hzk2_7
            calc snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2
                = (snatAbs c2 * zb2.natAbs * zk2.natAbs) * L1H a2 := rfl
              _ ≤ (snatAbs c2 * H7Bound b2 * H7Bound k2) * L1H a2 := Nat.mul_le_mul_right _ this
              _ = snatAbs c2 * L1H a2 * H7Bound b2 * H7Bound k2 := by ring
          calc snatAbs c1 * zb1.natAbs * zk1.natAbs * (snatAbs c2 * zb2.natAbs * zk2.natAbs) * (L1H a1 * L1H a2)
              = (snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1) * (snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2) := by ring
            _ ≤ termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2) := Nat.mul_le_mul h1' h2'
        have hterm : IsEvenIntPolyL1 15 (termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2))
            (fun w0 => (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 (b : ℝ) * hermitePhys k1 (c : ℝ)) *
              (c2.toReal * hermitePhys a2 w0 * hermitePhys b2 (b : ℝ) * hermitePhys k2 (c : ℝ))) := by
          have hm := ((hermitePhys_mul_even_L1 (a := a1) (b := a2) (by omega)).smul coef).mono (D2 := 15) (by omega) hcoef_bd
          rcases hm with ⟨g, hg, hgeq⟩
          refine ⟨g, hg, fun w0 => ?_⟩
          rw [← hgeq w0, hzb1_eq, hzk1_eq, hzb2_eq, hzk2_eq, SNat.toReal_eq_intCast c1, SNat.toReal_eq_intCast c2]
          simp only [coef, Int.cast_mul]; ring
        have hrest := ih2 (fun t ht => hrs t (List.mem_cons_of_mem _ ht))
        rcases hterm.add hrest with ⟨g, hg, hgeq⟩
        refine ⟨g, hg.mono (le_refl 15) (by simp only [rowL1Bound7, Nat.mul_add]; exact le_refl _), fun w0 => ?_⟩
        simp only [evalBasisScaled, mul_add]
        exact hgeq w0
    have htail := evalBasisScaled_mul_evenL1 p0 p1 p2 b c hb hc rest1 r2
      (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) h2
    rcases (hhead r2 h2).add htail with ⟨g, hg, hgeq⟩
    refine ⟨g, hg.mono (le_refl 15) (by simp only [rowL1Bound7, Nat.add_mul]; exact le_refl _), fun w0 => ?_⟩
    simp only [evalBasisScaled, add_mul]
    exact hgeq w0

lemma evalQuadScaled_evenPoly3 (p0 p1 p2 n : Nat) (W : List (List SNat))
    (basis : List (List BasisTerm)) (hcheck : checkBasisParDeg p0 p1 p2 n basis = true) :
    IsEvenPoly3 15 (evalQuadScaled n W basis) := by
  simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hcheck
  have hrow_ok : ∀ i : Fin n, ∀ t ∈ basis.getD i.val [], checkTermParDeg p0 p1 p2 t = true := by
    intro i t ht
    have hmem : basis.getD i.val [] ∈ basis := by
      have hi : i.val < basis.length := by rw [hcheck.1]; exact i.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hcheck.2 _ hmem t ht
  unfold evalQuadScaled
  refine IsEvenPoly3.sum Finset.univ 15 _ fun i _ => ?_
  refine IsEvenPoly3.sum Finset.univ 15 _ fun j _ => ?_
  have hprod := evalBasisScaled_mul_evenPoly3 p0 p1 p2 (basis.getD i.val []) (basis.getD j.val [])
    (hrow_ok i) (hrow_ok j)
  rcases hprod.smul (matEntry W i.val j.val) with ⟨c, hc⟩
  exact ⟨c, fun w0 w1 w2 => by rw [← hc w0 w1 w2]; ring⟩

/-! ### Part 5: Pure Boolean `S₃`-Symmetry Checker on `List BasisTerm` -/

def termKey (a b k : Nat) : Nat := Nat.add (Nat.mul 256 a) (Nat.add (Nat.mul 16 b) k)

def coeffAtKey (key : Nat) : List BasisTerm → SNat
  | [] => SNat.p 0
  | (c, a, b, k) :: rest =>
    if Nat.beq (termKey a b k) key then snatAdd c (coeffAtKey key rest)
    else coeffAtKey key rest

def swap01Terms (ts : List BasisTerm) : List BasisTerm :=
  ts.map fun (c, a, b, k) => (c, b, a, k)

def swap12Terms (ts : List BasisTerm) : List BasisTerm :=
  ts.map fun (c, a, b, k) => (c, a, k, b)

def scaleTerms (s : SNat) (ts : List BasisTerm) : List BasisTerm :=
  ts.map fun (c, a, b, k) => (snatMul s c, a, b, k)

def termsEq (l1 l2 : List BasisTerm) : Bool :=
  let keys1 := l1.map fun (_, a, b, k) => termKey a b k
  let keys2 := l2.map fun (_, a, b, k) => termKey a b k
  (keys1 ++ keys2).all fun key => snatEq (coeffAtKey key l1) (coeffAtKey key l2)

lemma termKey_inj {a1 b1 k1 a2 b2 k2 : Nat}
    (hb1 : b1 < 16) (hk1 : k1 < 16) (hb2 : b2 < 16) (hk2 : k2 < 16)
    (heq : termKey a1 b1 k1 = termKey a2 b2 k2) :
    a1 = a2 ∧ b1 = b2 ∧ k1 = k2 := by
  simp only [termKey, Nat.add_eq, Nat.mul_eq] at heq
  omega

lemma evalBasisScaled_swap01 : ∀ (ts : List BasisTerm) (w0 w1 w2 : ℝ),
    evalBasisScaled (swap01Terms ts) w0 w1 w2 = evalBasisScaled ts w1 w0 w2
  | [], _, _, _ => rfl
  | (c, a, b, k) :: rest, w0, w1, w2 => by
    dsimp only [swap01Terms]
    rw [List.map_cons, evalBasisScaled, evalBasisScaled]
    have ih := evalBasisScaled_swap01 rest w0 w1 w2
    dsimp only [swap01Terms] at ih
    rw [ih]; ring

lemma evalBasisScaled_swap12 : ∀ (ts : List BasisTerm) (w0 w1 w2 : ℝ),
    evalBasisScaled (swap12Terms ts) w0 w1 w2 = evalBasisScaled ts w0 w2 w1
  | [], _, _, _ => rfl
  | (c, a, b, k) :: rest, w0, w1, w2 => by
    dsimp only [swap12Terms]
    rw [List.map_cons, evalBasisScaled, evalBasisScaled]
    have ih := evalBasisScaled_swap12 rest w0 w1 w2
    dsimp only [swap12Terms] at ih
    rw [ih]; ring

lemma evalBasisScaled_scale (s : SNat) : ∀ (ts : List BasisTerm) (w0 w1 w2 : ℝ),
    evalBasisScaled (scaleTerms s ts) w0 w1 w2 = s.toReal * evalBasisScaled ts w0 w1 w2
  | [], _, _, _ => by simp [scaleTerms, evalBasisScaled]
  | (c, a, b, k) :: rest, w0, w1, w2 => by
    dsimp only [scaleTerms]
    rw [List.map_cons, evalBasisScaled, evalBasisScaled, snatMul_toReal]
    have ih := evalBasisScaled_scale s rest w0 w1 w2
    dsimp only [scaleTerms] at ih
    rw [ih]; ring

lemma evalBasisScaled_append : ∀ (l1 l2 : List BasisTerm) (w0 w1 w2 : ℝ),
    evalBasisScaled (l1 ++ l2) w0 w1 w2 = evalBasisScaled l1 w0 w1 w2 + evalBasisScaled l2 w0 w1 w2
  | [], _, _, _, _ => by simp [evalBasisScaled]
  | (c, a, b, k) :: rest, l2, w0, w1, w2 => by
    simp only [List.cons_append, evalBasisScaled, evalBasisScaled_append rest l2]
    ring

/-- Express `evalBasisScaled ts w0 w1 w2` as a finite sum grouped by `key < 4096`! -/
lemma evalBasisScaled_eq_sum_keys (w0 w1 w2 : ℝ) :
    ∀ (ts : List BasisTerm),
    (∀ t ∈ ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16) →
    evalBasisScaled ts w0 w1 w2 =
      ∑ key ∈ Finset.range 4096,
        (coeffAtKey key ts).toReal *
          hermitePhys (key / 256) w0 * hermitePhys ((key / 16) % 16) w1 * hermitePhys (key % 16) w2
  | [], _ => by simp [evalBasisScaled, coeffAtKey, SNat.toReal]
  | (c, a, b, k) :: rest, hbd => by
    have hh := hbd (c, a, b, k) (List.mem_cons_self ..); dsimp only at hh
    have ht : ∀ t ∈ rest, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 :=
      fun t hm => hbd t (List.mem_cons_of_mem _ hm)
    rw [evalBasisScaled, evalBasisScaled_eq_sum_keys w0 w1 w2 rest ht]
    have hkey_lt : termKey a b k < 4096 := by simp only [termKey, Nat.add_eq, Nat.mul_eq]; omega
    have ha_eq : termKey a b k / 256 = a := by simp only [termKey, Nat.add_eq, Nat.mul_eq]; omega
    have hb_eq : (termKey a b k / 16) % 16 = b := by simp only [termKey, Nat.add_eq, Nat.mul_eq]; omega
    have hk_eq : termKey a b k % 16 = k := by simp only [termKey, Nat.add_eq, Nat.mul_eq]; omega
    have hdelta : c.toReal * hermitePhys a w0 * hermitePhys b w1 * hermitePhys k w2 =
        ∑ key ∈ Finset.range 4096,
          (if key = termKey a b k then c.toReal else 0) *
            hermitePhys (key / 256) w0 * hermitePhys ((key / 16) % 16) w1 * hermitePhys (key % 16) w2 := by
      rw [Finset.sum_eq_single (termKey a b k)]
      · simp [ha_eq, hb_eq, hk_eq]
      · intro key _ hne; simp [hne]
      · intro hnm; exact absurd (Finset.mem_range.mpr hkey_lt) hnm
    rw [hdelta, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun key _ => ?_
    simp only [coeffAtKey]
    by_cases he : termKey a b k = key
    · subst he
      have hb : Nat.beq (termKey a b k) (termKey a b k) = true := Nat.beq_eq.mpr rfl
      simp only [hb, ↓reduceIte, snatAdd_toReal]
      ring
    · have hb : Nat.beq (termKey a b k) key = false := by
        cases hc : Nat.beq (termKey a b k) key
        · rfl
        · exfalso; exact he (Nat.beq_eq.mp hc)
      have hne : key ≠ termKey a b k := Ne.symm he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hne, zero_mul, zero_add]

lemma coeffAtKey_eq_zero_of_not_mem (key : Nat) : ∀ (ts : List BasisTerm),
    key ∉ ts.map (fun (_, a, b, k) => termKey a b k) → (coeffAtKey key ts).toReal = 0
  | [], _ => by simp [coeffAtKey, SNat.toReal]
  | (c, a, b, k) :: rest, hnm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    have hb : Nat.beq (termKey a b k) key = false := by
      cases hc : Nat.beq (termKey a b k) key
      · rfl
      · exfalso; exact hnm.1 (Nat.beq_eq.mp hc).symm
    simp only [coeffAtKey, hb, Bool.false_eq_true, ↓reduceIte]
    exact coeffAtKey_eq_zero_of_not_mem key rest hnm.2

lemma termsEq_sound (l1 l2 : List BasisTerm)
    (hb1 : ∀ t ∈ l1, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16)
    (hb2 : ∀ t ∈ l2, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16)
    (hok : termsEq l1 l2 = true) (w0 w1 w2 : ℝ) :
    evalBasisScaled l1 w0 w1 w2 = evalBasisScaled l2 w0 w1 w2 := by
  rw [evalBasisScaled_eq_sum_keys w0 w1 w2 l1 hb1, evalBasisScaled_eq_sum_keys w0 w1 w2 l2 hb2]
  simp only [termsEq, List.all_eq_true, List.mem_append] at hok
  refine Finset.sum_congr rfl fun key _ => ?_
  by_cases hm : key ∈ l1.map (fun (_, a, b, k) => termKey a b k) ∨
                key ∈ l2.map (fun (_, a, b, k) => termKey a b k)
  · rw [snatEq_sound (hok key hm)]
  · push Not at hm
    rw [coeffAtKey_eq_zero_of_not_mem key l1 hm.1, coeffAtKey_eq_zero_of_not_mem key l2 hm.2]

/-! ### Part 6: Block-Level `S₃`-Symmetry Theorems (1D, 2D, 3D) -/

def check1DSymm (s : SNat) (b : List (List BasisTerm)) : Bool :=
  b.all fun row =>
    termsEq (swap01Terms row) (scaleTerms s row) &&
    termsEq (swap12Terms row) (scaleTerms s row)

def check2DSymm (b0 b1 : List (List BasisTerm)) : Bool :=
  Nat.beq b0.length b1.length &&
  (List.range b0.length).all fun i =>
    let r0 := b0.getD i []
    let r1 := b1.getD i []
    termsEq (swap01Terms r0) (scaleTerms (SNat.m 1) r0) &&
    termsEq (swap01Terms r1) r1 &&
    termsEq (scaleTerms (SNat.p 2) (swap12Terms r0)) (r0 ++ r1) &&
    termsEq (scaleTerms (SNat.p 2) (swap12Terms r1)) (scaleTerms (SNat.p 3) r0 ++ scaleTerms (SNat.m 1) r1)

def check3DSymm (s : SNat) (b0 b1 b2 : List (List BasisTerm)) : Bool :=
  Nat.beq b0.length b1.length && Nat.beq b0.length b2.length &&
  (List.range b0.length).all fun i =>
    let r0 := b0.getD i []
    let r1 := b1.getD i []
    let r2 := b2.getD i []
    termsEq (swap01Terms r0) (scaleTerms s r1) &&
    termsEq (swap01Terms r1) (scaleTerms s r0) &&
    termsEq (swap01Terms r2) (scaleTerms s r2) &&
    termsEq (swap12Terms r0) (scaleTerms s r0) &&
    termsEq (swap12Terms r1) (scaleTerms s r2) &&
    termsEq (swap12Terms r2) (scaleTerms s r1)

lemma basisRow_lt16 {p0 p1 p2 n : Nat} {b : List (List BasisTerm)}
    (hpd : checkBasisParDeg p0 p1 p2 n b = true) (i : Fin n) :
    ∀ t ∈ b.getD i.val [], t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hpd
  intro t ht
  have hi : i.val < b.length := by rw [hpd.1]; exact i.isLt
  have hmem : b.getD i.val [] ∈ b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := checkTermParDeg_sound p0 p1 p2 t (hpd.2 _ hmem t ht)
  omega

lemma swap01Terms_lt16 {ts : List BasisTerm} (h : ∀ t ∈ ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16) :
    ∀ t ∈ swap01Terms ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  intro t ht
  simp only [swap01Terms, List.mem_map] at ht
  rcases ht with ⟨⟨c, a, b, k⟩, hm, rfl⟩
  have := h _ hm; exact ⟨this.2.1, this.1, this.2.2⟩

lemma swap12Terms_lt16 {ts : List BasisTerm} (h : ∀ t ∈ ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16) :
    ∀ t ∈ swap12Terms ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  intro t ht
  simp only [swap12Terms, List.mem_map] at ht
  rcases ht with ⟨⟨c, a, b, k⟩, hm, rfl⟩
  have := h _ hm; exact ⟨this.1, this.2.2, this.2.1⟩

lemma scaleTerms_lt16 (s : SNat) {ts : List BasisTerm} (h : ∀ t ∈ ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16) :
    ∀ t ∈ scaleTerms s ts, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  intro t ht
  simp only [scaleTerms, List.mem_map] at ht
  rcases ht with ⟨⟨c, a, b, k⟩, hm, heq⟩
  cases heq
  exact h (c, a, b, k) hm

lemma append_lt16 {l1 l2 : List BasisTerm}
    (h1 : ∀ t ∈ l1, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16)
    (h2 : ∀ t ∈ l2, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16) :
    ∀ t ∈ l1 ++ l2, t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem check1DSymm_sound {p0 p1 p2 n : Nat} (s : SNat) (hs : s.toReal * s.toReal = 1)
    (W : List (List SNat)) (b : List (List BasisTerm))
    (hpd : checkBasisParDeg p0 p1 p2 n b = true) (hsym : check1DSymm s b = true) :
    (∀ x y z, evalQuadScaled n W b y x z = evalQuadScaled n W b x y z) ∧
    (∀ x y z, evalQuadScaled n W b x z y = evalQuadScaled n W b x y z) := by
  have hblen : b.length = n := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq] at hpd; exact hpd.1
  simp only [check1DSymm, List.all_eq_true, Bool.and_eq_true] at hsym
  have hmem : ∀ i : Fin n, b.getD i.val [] ∈ b := fun i => by
    have hi : i.val < b.length := by rw [hblen]; exact i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  constructor
  · intro x y z
    unfold evalQuadScaled
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd i))
      (scaleTerms_lt16 s (basisRow_lt16 hpd i)) (hsym _ (hmem i)).1 x y z
    have hj := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd j))
      (scaleTerms_lt16 s (basisRow_lt16 hpd j)) (hsym _ (hmem j)).1 x y z
    rw [evalBasisScaled_swap01, evalBasisScaled_scale] at hi hj
    rw [hi, hj]
    calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b.getD i.val []) x y z) *
          (s.toReal * evalBasisScaled (b.getD j.val []) x y z)
        = (s.toReal * s.toReal) * (matEntry W i.val j.val *
            evalBasisScaled (b.getD i.val []) x y z * evalBasisScaled (b.getD j.val []) x y z) := by ring
      _ = _ := by rw [hs, one_mul]
  · intro x y z
    unfold evalQuadScaled
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd i))
      (scaleTerms_lt16 s (basisRow_lt16 hpd i)) (hsym _ (hmem i)).2 x y z
    have hj := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd j))
      (scaleTerms_lt16 s (basisRow_lt16 hpd j)) (hsym _ (hmem j)).2 x y z
    rw [evalBasisScaled_swap12, evalBasisScaled_scale] at hi hj
    rw [hi, hj]
    calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b.getD i.val []) x y z) *
          (s.toReal * evalBasisScaled (b.getD j.val []) x y z)
        = (s.toReal * s.toReal) * (matEntry W i.val j.val *
            evalBasisScaled (b.getD i.val []) x y z * evalBasisScaled (b.getD j.val []) x y z) := by ring
      _ = _ := by rw [hs, one_mul]

theorem check2DSymm_sound {p0 p1 p2 n : Nat}
    (W : List (List SNat)) (b0 b1 : List (List BasisTerm))
    (hpd0 : checkBasisParDeg p0 p1 p2 n b0 = true)
    (hpd1 : checkBasisParDeg p0 p1 p2 n b1 = true)
    (hsym : check2DSymm b0 b1 = true) :
    (∀ x y z, 3 * evalQuadScaled n W b0 y x z + evalQuadScaled n W b1 y x z =
              3 * evalQuadScaled n W b0 x y z + evalQuadScaled n W b1 x y z) ∧
    (∀ x y z, 3 * evalQuadScaled n W b0 x z y + evalQuadScaled n W b1 x z y =
              3 * evalQuadScaled n W b0 x y z + evalQuadScaled n W b1 x y z) := by
  have hb0len : b0.length = n := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq] at hpd0; exact hpd0.1
  simp only [check2DSymm, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hsym
  have hi_ok : ∀ i : Fin n,
      termsEq (swap01Terms (b0.getD i.val [])) (scaleTerms (SNat.m 1) (b0.getD i.val [])) = true ∧
      termsEq (swap01Terms (b1.getD i.val [])) (b1.getD i.val []) = true ∧
      termsEq (scaleTerms (SNat.p 2) (swap12Terms (b0.getD i.val []))) (b0.getD i.val [] ++ b1.getD i.val []) = true ∧
      termsEq (scaleTerms (SNat.p 2) (swap12Terms (b1.getD i.val [])))
        (scaleTerms (SNat.p 3) (b0.getD i.val []) ++ scaleTerms (SNat.m 1) (b1.getD i.val [])) = true := by
    intro i
    have h := hsym.2 i.val (by rw [hb0len]; exact i.isLt)
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  constructor
  · intro x y z
    unfold evalQuadScaled
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi0 := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd0 i))
      (scaleTerms_lt16 _ (basisRow_lt16 hpd0 i)) (hi_ok i).1 x y z
    have hj0 := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd0 j))
      (scaleTerms_lt16 _ (basisRow_lt16 hpd0 j)) (hi_ok j).1 x y z
    have hi1 := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd1 i))
      (basisRow_lt16 hpd1 i) (hi_ok i).2.1 x y z
    have hj1 := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd1 j))
      (basisRow_lt16 hpd1 j) (hi_ok j).2.1 x y z
    rw [evalBasisScaled_swap01, evalBasisScaled_scale] at hi0 hj0
    rw [evalBasisScaled_swap01] at hi1 hj1
    simp only [SNat.toReal, Nat.cast_one] at hi0 hj0
    rw [hi0, hj0, hi1, hj1]; ring
  · intro x y z
    unfold evalQuadScaled
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi0 := termsEq_sound _ _ (scaleTerms_lt16 _ (swap12Terms_lt16 (basisRow_lt16 hpd0 i)))
      (append_lt16 (basisRow_lt16 hpd0 i) (basisRow_lt16 hpd1 i)) (hi_ok i).2.2.1 x y z
    have hj0 := termsEq_sound _ _ (scaleTerms_lt16 _ (swap12Terms_lt16 (basisRow_lt16 hpd0 j)))
      (append_lt16 (basisRow_lt16 hpd0 j) (basisRow_lt16 hpd1 j)) (hi_ok j).2.2.1 x y z
    have hi1 := termsEq_sound _ _ (scaleTerms_lt16 _ (swap12Terms_lt16 (basisRow_lt16 hpd1 i)))
      (append_lt16 (scaleTerms_lt16 _ (basisRow_lt16 hpd0 i)) (scaleTerms_lt16 _ (basisRow_lt16 hpd1 i)))
      (hi_ok i).2.2.2 x y z
    have hj1 := termsEq_sound _ _ (scaleTerms_lt16 _ (swap12Terms_lt16 (basisRow_lt16 hpd1 j)))
      (append_lt16 (scaleTerms_lt16 _ (basisRow_lt16 hpd0 j)) (scaleTerms_lt16 _ (basisRow_lt16 hpd1 j)))
      (hi_ok j).2.2.2 x y z
    rw [evalBasisScaled_scale, evalBasisScaled_swap12, evalBasisScaled_append] at hi0 hj0
    rw [evalBasisScaled_scale, evalBasisScaled_swap12, evalBasisScaled_append,
        evalBasisScaled_scale, evalBasisScaled_scale] at hi1 hj1
    simp only [SNat.toReal, Nat.cast_ofNat, Nat.cast_one] at hi0 hj0 hi1 hj1
    have hsi0 : evalBasisScaled (b0.getD i.val []) x z y =
        (evalBasisScaled (b0.getD i.val []) x y z + evalBasisScaled (b1.getD i.val []) x y z) / 2 := by linarith
    have hsj0 : evalBasisScaled (b0.getD j.val []) x z y =
        (evalBasisScaled (b0.getD j.val []) x y z + evalBasisScaled (b1.getD j.val []) x y z) / 2 := by linarith
    have hsi1 : evalBasisScaled (b1.getD i.val []) x z y =
        (3 * evalBasisScaled (b0.getD i.val []) x y z - evalBasisScaled (b1.getD i.val []) x y z) / 2 := by linarith
    have hsj1 : evalBasisScaled (b1.getD j.val []) x z y =
        (3 * evalBasisScaled (b0.getD j.val []) x y z - evalBasisScaled (b1.getD j.val []) x y z) / 2 := by linarith
    rw [hsi0, hsj0, hsi1, hsj1]; ring

theorem check3DSymm_sound {p0 p1 n : Nat} (s : SNat) (hs : s.toReal * s.toReal = 1)
    (W : List (List SNat)) (b0 b1 b2 : List (List BasisTerm))
    (hpd0 : checkBasisParDeg p0 p1 p1 n b0 = true)
    (hpd1 : checkBasisParDeg p1 p0 p1 n b1 = true)
    (hpd2 : checkBasisParDeg p1 p1 p0 n b2 = true)
    (hsym : check3DSymm s b0 b1 b2 = true) :
    (∀ x y z, evalQuadScaled n W b0 y x z + evalQuadScaled n W b1 y x z + evalQuadScaled n W b2 y x z =
              evalQuadScaled n W b0 x y z + evalQuadScaled n W b1 x y z + evalQuadScaled n W b2 x y z) ∧
    (∀ x y z, evalQuadScaled n W b0 x z y + evalQuadScaled n W b1 x z y + evalQuadScaled n W b2 x z y =
              evalQuadScaled n W b0 x y z + evalQuadScaled n W b1 x y z + evalQuadScaled n W b2 x y z) := by
  have hb0len : b0.length = n := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq] at hpd0; exact hpd0.1
  simp only [check3DSymm, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hsym
  have hi_ok : ∀ i : Fin n,
      termsEq (swap01Terms (b0.getD i.val [])) (scaleTerms s (b1.getD i.val [])) = true ∧
      termsEq (swap01Terms (b1.getD i.val [])) (scaleTerms s (b0.getD i.val [])) = true ∧
      termsEq (swap01Terms (b2.getD i.val [])) (scaleTerms s (b2.getD i.val [])) = true ∧
      termsEq (swap12Terms (b0.getD i.val [])) (scaleTerms s (b0.getD i.val [])) = true ∧
      termsEq (swap12Terms (b1.getD i.val [])) (scaleTerms s (b2.getD i.val [])) = true ∧
      termsEq (swap12Terms (b2.getD i.val [])) (scaleTerms s (b1.getD i.val [])) = true := by
    intro i
    have h := hsym.2 i.val (by rw [hb0len]; exact i.isLt)
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  constructor
  · intro x y z
    have h0 : evalQuadScaled n W b0 y x z = evalQuadScaled n W b1 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd0 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd1 i)) (hi_ok i).1 x y z
      have hj := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd0 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd1 j)) (hi_ok j).1 x y z
      rw [evalBasisScaled_swap01, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b1.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b1.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b1.getD i.val []) x y z * evalBasisScaled (b1.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    have h1 : evalQuadScaled n W b1 y x z = evalQuadScaled n W b0 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd1 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd0 i)) (hi_ok i).2.1 x y z
      have hj := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd1 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd0 j)) (hi_ok j).2.1 x y z
      rw [evalBasisScaled_swap01, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b0.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b0.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b0.getD i.val []) x y z * evalBasisScaled (b0.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    have h2 : evalQuadScaled n W b2 y x z = evalQuadScaled n W b2 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd2 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd2 i)) (hi_ok i).2.2.1 x y z
      have hj := termsEq_sound _ _ (swap01Terms_lt16 (basisRow_lt16 hpd2 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd2 j)) (hi_ok j).2.2.1 x y z
      rw [evalBasisScaled_swap01, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b2.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b2.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b2.getD i.val []) x y z * evalBasisScaled (b2.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    rw [h0, h1, h2]; ring
  · intro x y z
    have h0 : evalQuadScaled n W b0 x z y = evalQuadScaled n W b0 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd0 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd0 i)) (hi_ok i).2.2.2.1 x y z
      have hj := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd0 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd0 j)) (hi_ok j).2.2.2.1 x y z
      rw [evalBasisScaled_swap12, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b0.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b0.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b0.getD i.val []) x y z * evalBasisScaled (b0.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    have h1 : evalQuadScaled n W b1 x z y = evalQuadScaled n W b2 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd1 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd2 i)) (hi_ok i).2.2.2.2.1 x y z
      have hj := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd1 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd2 j)) (hi_ok j).2.2.2.2.1 x y z
      rw [evalBasisScaled_swap12, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b2.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b2.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b2.getD i.val []) x y z * evalBasisScaled (b2.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    have h2 : evalQuadScaled n W b2 x z y = evalQuadScaled n W b1 x y z := by
      unfold evalQuadScaled
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd2 i))
        (scaleTerms_lt16 s (basisRow_lt16 hpd1 i)) (hi_ok i).2.2.2.2.2 x y z
      have hj := termsEq_sound _ _ (swap12Terms_lt16 (basisRow_lt16 hpd2 j))
        (scaleTerms_lt16 s (basisRow_lt16 hpd1 j)) (hi_ok j).2.2.2.2.2 x y z
      rw [evalBasisScaled_swap12, evalBasisScaled_scale] at hi hj
      rw [hi, hj]
      calc matEntry W i.val j.val * (s.toReal * evalBasisScaled (b1.getD i.val []) x y z) *
            (s.toReal * evalBasisScaled (b1.getD j.val []) x y z)
          = (s.toReal * s.toReal) * (matEntry W i.val j.val *
              evalBasisScaled (b1.getD i.val []) x y z * evalBasisScaled (b1.getD j.val []) x y z) := by ring
        _ = _ := by rw [hs, one_mul]
    rw [h0, h1, h2]; ring

/-- Helper: `L¹` bound for `evalQuadScaled n W basis (·) b c` when `b, c ≤ 7`! -/
def matAbsSum : List (List SNat) → Nat
  | [] => 0
  | r :: rs => r.foldl (fun acc x => Nat.add acc (snatAbs x)) 0 + matAbsSum rs

def maxRowL1 : List (List BasisTerm) → Nat
  | [] => 0
  | r :: rs => Nat.max (rowL1Bound7 r) (maxRowL1 rs)

lemma list_abs_le_foldl (x : SNat) : ∀ (row : List SNat) (acc : Nat),
    x ∈ row → snatAbs x ≤ row.foldl (fun a y => Nat.add a (snatAbs y)) acc := by
  intro row
  induction row with
  | nil => intro _ h; simp at h
  | cons y ys ih =>
    intro acc hm
    have hacc_le : ∀ (l : List SNat) (a : Nat), a ≤ l.foldl (fun a y => Nat.add a (snatAbs y)) a := by
      intro l
      induction l with
      | nil => intro a; exact le_refl a
      | cons z zs ihz =>
        intro a
        simp only [List.foldl_cons, Nat.add_eq]
        exact le_trans (Nat.le_add_right a _) (ihz (a + snatAbs z))
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact le_trans (by simp [Nat.add_eq]) (hacc_le ys _)
    · exact ih _ hm'

lemma evalQuadScaled_evenL1 (p0 p1 p2 n b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7)
    (W : List (List SNat)) (basis : List (List BasisTerm))
    (hWlen : W.length = n) (hWrows : ∀ i : Fin n, (W.getD i.val []).length = n)
    (hpd : checkBasisParDeg p0 p1 p2 n basis = true) :
    IsEvenIntPolyL1 15 (n * n * matAbsSum W * (maxRowL1 basis * maxRowL1 basis))
      (fun w0 => evalQuadScaled n W basis w0 (b : ℝ) (c : ℝ)) := by
  have hrow_ok : ∀ i : Fin n, ∀ t ∈ basis.getD i.val [], checkTermParDeg p0 p1 p2 t = true := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hpd
    intro i t ht
    have hi : i.val < basis.length := by rw [hpd.1]; exact i.isLt
    have hmem : basis.getD i.val [] ∈ basis := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hpd.2 _ hmem t ht
  have hrow_le_max : ∀ (bs : List (List BasisTerm)) (r : List BasisTerm), r ∈ bs → rowL1Bound7 r ≤ maxRowL1 bs := by
    intro bs
    induction bs with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro r hr
      simp only [maxRowL1]
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Nat.le_max_left _ _
      · exact le_trans (ih r hr') (Nat.le_max_right _ _)
  have hblen : basis.length = n := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq] at hpd; exact hpd.1
  have hW_entry_le : ∀ i j : Fin n, ∃ z : ℤ, matEntry W i.val j.val = (z : ℝ) ∧ z.natAbs ≤ matAbsSum W := by
    intro i j
    have hi : i.val < W.length := by rw [hWlen]; exact i.isLt
    have hj : j.val < W[i.val].length := by
      have hr := hWrows i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
      rw [hr]; exact j.isLt
    refine ⟨(W[i.val][j.val]).toInt, ?_, ?_⟩
    · simp only [matEntry, getSNatR, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        SNat.toReal_eq_intCast]
    · rw [← snatAbs_eq_toInt_natAbs]
      have hmem_row : W[i.val] ∈ W := List.getElem_mem hi
      have hmem_el : W[i.val][j.val] ∈ W[i.val] := List.getElem_mem hj
      have hle_row := list_abs_le_foldl _ _ 0 hmem_el
      have hrow_le_mat : ∀ (M : List (List SNat)) (r : List SNat), r ∈ M →
          r.foldl (fun a y => Nat.add a (snatAbs y)) 0 ≤ matAbsSum M := by
        intro M
        induction M with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
          intro r hr
          simp only [matAbsSum]
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact Nat.le_add_right _ _
          · exact le_trans (ih r hr') (Nat.le_add_left _ _)
      exact le_trans hle_row (hrow_le_mat W _ hmem_row)
  unfold evalQuadScaled
  have hsum := IsEvenIntPolyL1.sum Finset.univ 15
    (fun _ : Fin n => ∑ _ : Fin n, matAbsSum W * (maxRowL1 basis * maxRowL1 basis))
    (fun i w0 => ∑ j : Fin n, matEntry W i.val j.val *
      evalBasisScaled (basis.getD i.val []) w0 (b : ℝ) (c : ℝ) *
      evalBasisScaled (basis.getD j.val []) w0 (b : ℝ) (c : ℝ)) (by
      intro i _
      refine IsEvenIntPolyL1.sum Finset.univ 15
        (fun _ : Fin n => matAbsSum W * (maxRowL1 basis * maxRowL1 basis)) _ fun j _ => ?_
      rcases hW_entry_le i j with ⟨z, hzeq, hzbd⟩
      have hi_mem : basis.getD i.val [] ∈ basis := by
        have hi : i.val < basis.length := by rw [hblen]; exact i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hj_mem : basis.getD j.val [] ∈ basis := by
        have hj : j.val < basis.length := by rw [hblen]; exact j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hprod := evalBasisScaled_mul_evenL1 p0 p1 p2 b c hb hc
        (basis.getD i.val []) (basis.getD j.val []) (hrow_ok i) (hrow_ok j)
      have hsc := (hprod.smul z).mono (le_refl 15) (Nat.mul_le_mul hzbd
        (Nat.mul_le_mul (hrow_le_max _ _ hi_mem) (hrow_le_max _ _ hj_mem)))
      rcases hsc with ⟨g, hg, hgeq⟩
      exact ⟨g, hg, fun w0 => by rw [← hgeq w0, hzeq]; ring⟩)
  refine hsum.mono (le_refl 15) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)


/-! ### Part 5 (Degree-14 for Tail-SOS S1): Structural Checkers for Parity/Degree (`IsEvenPoly3 14` & `IsEvenIntPolyL1 14`) -/

def checkTermParDeg14 (p0 p1 p2 : Nat) (t : BasisTerm) : Bool :=
  let (_, a, b, k) := t
  Nat.beq (Nat.mod a 2) p0 &&
  Nat.beq (Nat.mod b 2) p1 &&
  Nat.beq (Nat.mod k 2) p2 &&
  Nat.ble (Nat.add (Nat.add a b) k) 14

def checkBasisParDeg14 (p0 p1 p2 n : Nat) (basis : List (List BasisTerm)) : Bool :=
  Nat.beq basis.length n &&
  basis.all fun row => row.all (checkTermParDeg14 p0 p1 p2)

lemma checkTermParDeg14_sound (p0 p1 p2 : Nat) (t : BasisTerm)
    (h : checkTermParDeg14 p0 p1 p2 t = true) :
    t.2.1 % 2 = p0 ∧ t.2.2.1 % 2 = p1 ∧ t.2.2.2 % 2 = p2 ∧ t.2.1 + t.2.2.1 + t.2.2.2 ≤ 14 := by
  rcases t with ⟨co, a, b, k⟩
  simp only [checkTermParDeg14, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Product of two `evalBasisScaled` rows with the same parity `(p0, p1, p2)` and degree `≤ 14`
    is an `IsEvenPoly3 14` polynomial! -/
lemma evalBasisScaled_mul_evenPoly3_14 (p0 p1 p2 : Nat) :
    ∀ (r1 r2 : List BasisTerm),
    (∀ t ∈ r1, checkTermParDeg14 p0 p1 p2 t = true) →
    (∀ t ∈ r2, checkTermParDeg14 p0 p1 p2 t = true) →
    IsEvenPoly3 14 (fun w0 w1 w2 => evalBasisScaled r1 w0 w1 w2 * evalBasisScaled r2 w0 w1 w2)
  | [], _, _, _ => by simpa [evalBasisScaled] using IsEvenPoly3.zero 14
  | (c1, a1, b1, k1) :: rest1, r2, h1, h2 => by
    have hr1 : IsEvenPoly3 14 (fun w0 w1 w2 =>
        evalBasisScaled rest1 w0 w1 w2 * evalBasisScaled r2 w0 w1 w2) :=
      evalBasisScaled_mul_evenPoly3_14 p0 p1 p2 rest1 r2
        (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) h2
    have hhead_mul : ∀ (rs : List BasisTerm), (∀ t ∈ rs, checkTermParDeg14 p0 p1 p2 t = true) →
        IsEvenPoly3 14 (fun w0 w1 w2 =>
          (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 w1 * hermitePhys k1 w2) *
            evalBasisScaled rs w0 w1 w2) := by
      intro rs hrs
      induction rs with
      | nil => simpa [evalBasisScaled] using IsEvenPoly3.zero 14
      | cons t2 rest2 ih2 =>
        rcases t2 with ⟨c2, a2, b2, k2⟩
        have ht1 := checkTermParDeg14_sound p0 p1 p2 (c1, a1, b1, k1) (h1 _ (List.mem_cons_self ..))
        have ht2 := checkTermParDeg14_sound p0 p1 p2 (c2, a2, b2, k2) (hrs _ (List.mem_cons_self ..))
        dsimp only at ht1 ht2
        have hsep : IsEvenPoly3 14 (fun w0 w1 w2 =>
            (hermitePhys a1 w0 * hermitePhys a2 w0) *
            (hermitePhys b1 w1 * hermitePhys b2 w1) *
            (hermitePhys k1 w2 * hermitePhys k2 w2)) :=
          IsEvenPoly3.sep (by omega)
            (hermitePhys_mul_even_L1 (by omega))
            (hermitePhys_mul_even_L1 (by omega))
            (hermitePhys_mul_even_L1 (by omega))
        have hterm : IsEvenPoly3 14 (fun w0 w1 w2 =>
            (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 w1 * hermitePhys k1 w2) *
            (c2.toReal * hermitePhys a2 w0 * hermitePhys b2 w1 * hermitePhys k2 w2)) := by
          have hs := hsep.smul (c1.toReal * c2.toReal)
          rcases hs with ⟨c, hc⟩
          exact ⟨c, fun w0 w1 w2 => by rw [← hc w0 w1 w2]; ring⟩
        have hrest := ih2 (fun t ht => hrs t (List.mem_cons_of_mem _ ht))
        rcases hterm.add hrest with ⟨c, hc⟩
        exact ⟨c, fun w0 w1 w2 => by simp only [evalBasisScaled, mul_add]; exact hc w0 w1 w2⟩
    rcases (hhead_mul r2 h2).add hr1 with ⟨c, hc⟩
    exact ⟨c, fun w0 w1 w2 => by simp only [evalBasisScaled, add_mul]; exact hc w0 w1 w2⟩

/-- Product of two `evalBasisScaled` rows at fixed `b, c ≤ 7` satisfies `IsEvenIntPolyL1 14 (rowL1Bound7 r1 * rowL1Bound7 r2)`! -/
lemma evalBasisScaled_mul_evenL1_14 (p0 p1 p2 b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    ∀ (r1 r2 : List BasisTerm),
    (∀ t ∈ r1, checkTermParDeg14 p0 p1 p2 t = true) →
    (∀ t ∈ r2, checkTermParDeg14 p0 p1 p2 t = true) →
    IsEvenIntPolyL1 14 (rowL1Bound7 r1 * rowL1Bound7 r2)
      (fun w0 => evalBasisScaled r1 w0 (b : ℝ) (c : ℝ) * evalBasisScaled r2 w0 (b : ℝ) (c : ℝ))
  | [], _, _, _ => by
    have h0 := (IsIntPolyL1.const 0).mono (D2 := 14) (M2 := 0) (Nat.zero_le 14) (Nat.zero_le 0)
    exact ⟨fun _ => 0, by simpa [rowL1Bound7] using h0, fun _ => by simp [evalBasisScaled]⟩
  | (c1, a1, b1, k1) :: rest1, r2, h1, h2 => by
    have hhead : ∀ (rs : List BasisTerm), (∀ t ∈ rs, checkTermParDeg14 p0 p1 p2 t = true) →
        IsEvenIntPolyL1 14 (termL1Bound7 (c1, a1, b1, k1) * rowL1Bound7 rs)
          (fun w0 => (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 (b : ℝ) * hermitePhys k1 (c : ℝ)) *
            evalBasisScaled rs w0 (b : ℝ) (c : ℝ)) := by
      intro rs hrs
      induction rs with
      | nil =>
        have h0 := (IsIntPolyL1.const 0).mono (D2 := 14) (M2 := 0) (Nat.zero_le 14) (Nat.zero_le 0)
        exact ⟨fun _ => 0, by simpa [rowL1Bound7] using h0, fun _ => by simp [evalBasisScaled]⟩
      | cons t2 rest2 ih2 =>
        rcases t2 with ⟨c2, a2, b2, k2⟩
        have ht1 := checkTermParDeg14_sound p0 p1 p2 (c1, a1, b1, k1) (h1 _ (List.mem_cons_self ..))
        have ht2 := checkTermParDeg14_sound p0 p1 p2 (c2, a2, b2, k2) (hrs _ (List.mem_cons_self ..))
        dsimp only at ht1 ht2
        rcases hermitePhys_nat_int_bound b1 b with ⟨zb1, hzb1_eq, hzb1_bd⟩
        rcases hermitePhys_nat_int_bound k1 c with ⟨zk1, hzk1_eq, hzk1_bd⟩
        rcases hermitePhys_nat_int_bound b2 b with ⟨zb2, hzb2_eq, hzb2_bd⟩
        rcases hermitePhys_nat_int_bound k2 c with ⟨zk2, hzk2_eq, hzk2_bd⟩
        have hbm : max b 1 ≤ 7 := by omega
        have hcm : max c 1 ≤ 7 := by omega
        have hzb1_7 : zb1.natAbs ≤ H7Bound b1 := le_trans hzb1_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
        have hzk1_7 : zk1.natAbs ≤ H7Bound k1 := le_trans hzk1_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
        have hzb2_7 : zb2.natAbs ≤ H7Bound b2 := le_trans hzb2_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
        have hzk2_7 : zk2.natAbs ≤ H7Bound k2 := le_trans hzk2_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
        let coef : ℤ := c1.toInt * zb1 * zk1 * (c2.toInt * zb2 * zk2)
        have hcoef_bd : coef.natAbs * (L1H a1 * L1H a2) ≤
            termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2) := by
          have hcabs : coef.natAbs = snatAbs c1 * zb1.natAbs * zk1.natAbs * (snatAbs c2 * zb2.natAbs * zk2.natAbs) := by
            simp only [coef, Int.natAbs_mul, snatAbs_eq_toInt_natAbs]
          rw [hcabs]
          have h1' : snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1 ≤ termL1Bound7 (c1, a1, b1, k1) := by
            simp only [termL1Bound7]
            have := Nat.mul_le_mul (Nat.mul_le_mul_left (snatAbs c1) hzb1_7) hzk1_7
            calc snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1
                = (snatAbs c1 * zb1.natAbs * zk1.natAbs) * L1H a1 := rfl
              _ ≤ (snatAbs c1 * H7Bound b1 * H7Bound k1) * L1H a1 := Nat.mul_le_mul_right _ this
              _ = snatAbs c1 * L1H a1 * H7Bound b1 * H7Bound k1 := by ring
          have h2' : snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2 ≤ termL1Bound7 (c2, a2, b2, k2) := by
            simp only [termL1Bound7]
            have := Nat.mul_le_mul (Nat.mul_le_mul_left (snatAbs c2) hzb2_7) hzk2_7
            calc snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2
                = (snatAbs c2 * zb2.natAbs * zk2.natAbs) * L1H a2 := rfl
              _ ≤ (snatAbs c2 * H7Bound b2 * H7Bound k2) * L1H a2 := Nat.mul_le_mul_right _ this
              _ = snatAbs c2 * L1H a2 * H7Bound b2 * H7Bound k2 := by ring
          calc snatAbs c1 * zb1.natAbs * zk1.natAbs * (snatAbs c2 * zb2.natAbs * zk2.natAbs) * (L1H a1 * L1H a2)
              = (snatAbs c1 * zb1.natAbs * zk1.natAbs * L1H a1) * (snatAbs c2 * zb2.natAbs * zk2.natAbs * L1H a2) := by ring
            _ ≤ termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2) := Nat.mul_le_mul h1' h2'
        have hterm : IsEvenIntPolyL1 14 (termL1Bound7 (c1, a1, b1, k1) * termL1Bound7 (c2, a2, b2, k2))
            (fun w0 => (c1.toReal * hermitePhys a1 w0 * hermitePhys b1 (b : ℝ) * hermitePhys k1 (c : ℝ)) *
              (c2.toReal * hermitePhys a2 w0 * hermitePhys b2 (b : ℝ) * hermitePhys k2 (c : ℝ))) := by
          have hm := ((hermitePhys_mul_even_L1 (a := a1) (b := a2) (by omega)).smul coef).mono (D2 := 14) (by omega) hcoef_bd
          rcases hm with ⟨g, hg, hgeq⟩
          refine ⟨g, hg, fun w0 => ?_⟩
          rw [← hgeq w0, hzb1_eq, hzk1_eq, hzb2_eq, hzk2_eq, SNat.toReal_eq_intCast c1, SNat.toReal_eq_intCast c2]
          simp only [coef, Int.cast_mul]; ring
        have hrest := ih2 (fun t ht => hrs t (List.mem_cons_of_mem _ ht))
        rcases hterm.add hrest with ⟨g, hg, hgeq⟩
        refine ⟨g, hg.mono (le_refl 14) (by simp only [rowL1Bound7, Nat.mul_add]; exact le_refl _), fun w0 => ?_⟩
        simp only [evalBasisScaled, mul_add]
        exact hgeq w0
    have htail := evalBasisScaled_mul_evenL1_14 p0 p1 p2 b c hb hc rest1 r2
      (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) h2
    rcases (hhead r2 h2).add htail with ⟨g, hg, hgeq⟩
    refine ⟨g, hg.mono (le_refl 14) (by simp only [rowL1Bound7, Nat.add_mul]; exact le_refl _), fun w0 => ?_⟩
    simp only [evalBasisScaled, add_mul]
    exact hgeq w0

lemma evalQuadScaled_evenPoly3_14 (p0 p1 p2 n : Nat) (W : List (List SNat))
    (basis : List (List BasisTerm)) (hcheck : checkBasisParDeg14 p0 p1 p2 n basis = true) :
    IsEvenPoly3 14 (evalQuadScaled n W basis) := by
  simp only [checkBasisParDeg14, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hcheck
  have hrow_ok : ∀ i : Fin n, ∀ t ∈ basis.getD i.val [], checkTermParDeg14 p0 p1 p2 t = true := by
    intro i t ht
    have hmem : basis.getD i.val [] ∈ basis := by
      have hi : i.val < basis.length := by rw [hcheck.1]; exact i.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hcheck.2 _ hmem t ht
  unfold evalQuadScaled
  refine IsEvenPoly3.sum Finset.univ 14 _ fun i _ => ?_
  refine IsEvenPoly3.sum Finset.univ 14 _ fun j _ => ?_
  have hprod := evalBasisScaled_mul_evenPoly3_14 p0 p1 p2 (basis.getD i.val []) (basis.getD j.val [])
    (hrow_ok i) (hrow_ok j)
  rcases hprod.smul (matEntry W i.val j.val) with ⟨c, hc⟩
  exact ⟨c, fun w0 w1 w2 => by rw [← hc w0 w1 w2]; ring⟩


lemma evalQuadScaled_evenL1_14 (p0 p1 p2 n b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7)
    (W : List (List SNat)) (basis : List (List BasisTerm))
    (hWlen : W.length = n) (hWrows : ∀ i : Fin n, (W.getD i.val []).length = n)
    (hpd : checkBasisParDeg14 p0 p1 p2 n basis = true) :
    IsEvenIntPolyL1 14 (n * n * matAbsSum W * (maxRowL1 basis * maxRowL1 basis))
      (fun w0 => evalQuadScaled n W basis w0 (b : ℝ) (c : ℝ)) := by
  have hrow_ok : ∀ i : Fin n, ∀ t ∈ basis.getD i.val [], checkTermParDeg14 p0 p1 p2 t = true := by
    simp only [checkBasisParDeg14, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hpd
    intro i t ht
    have hi : i.val < basis.length := by rw [hpd.1]; exact i.isLt
    have hmem : basis.getD i.val [] ∈ basis := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hpd.2 _ hmem t ht
  have hrow_le_max : ∀ (bs : List (List BasisTerm)) (r : List BasisTerm), r ∈ bs → rowL1Bound7 r ≤ maxRowL1 bs := by
    intro bs
    induction bs with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro r hr
      simp only [maxRowL1]
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Nat.le_max_left _ _
      · exact le_trans (ih r hr') (Nat.le_max_right _ _)
  have hblen : basis.length = n := by
    simp only [checkBasisParDeg14, Bool.and_eq_true, Nat.beq_eq] at hpd; exact hpd.1
  have hW_entry_le : ∀ i j : Fin n, ∃ z : ℤ, matEntry W i.val j.val = (z : ℝ) ∧ z.natAbs ≤ matAbsSum W := by
    intro i j
    have hi : i.val < W.length := by rw [hWlen]; exact i.isLt
    have hj : j.val < W[i.val].length := by
      have hr := hWrows i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
      rw [hr]; exact j.isLt
    refine ⟨(W[i.val][j.val]).toInt, ?_, ?_⟩
    · simp only [matEntry, getSNatR, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        SNat.toReal_eq_intCast]
    · rw [← snatAbs_eq_toInt_natAbs]
      have hmem_row : W[i.val] ∈ W := List.getElem_mem hi
      have hmem_el : W[i.val][j.val] ∈ W[i.val] := List.getElem_mem hj
      have hle_row := list_abs_le_foldl _ _ 0 hmem_el
      have hrow_le_mat : ∀ (M : List (List SNat)) (r : List SNat), r ∈ M →
          r.foldl (fun a y => Nat.add a (snatAbs y)) 0 ≤ matAbsSum M := by
        intro M
        induction M with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
          intro r hr
          simp only [matAbsSum]
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact Nat.le_add_right _ _
          · exact le_trans (ih r hr') (Nat.le_add_left _ _)
      exact le_trans hle_row (hrow_le_mat W _ hmem_row)
  unfold evalQuadScaled
  have hsum := IsEvenIntPolyL1.sum Finset.univ 14
    (fun _ : Fin n => ∑ _ : Fin n, matAbsSum W * (maxRowL1 basis * maxRowL1 basis))
    (fun i w0 => ∑ j : Fin n, matEntry W i.val j.val *
      evalBasisScaled (basis.getD i.val []) w0 (b : ℝ) (c : ℝ) *
      evalBasisScaled (basis.getD j.val []) w0 (b : ℝ) (c : ℝ)) (by
      intro i _
      refine IsEvenIntPolyL1.sum Finset.univ 14
        (fun _ : Fin n => matAbsSum W * (maxRowL1 basis * maxRowL1 basis)) _ fun j _ => ?_
      rcases hW_entry_le i j with ⟨z, hzeq, hzbd⟩
      have hi_mem : basis.getD i.val [] ∈ basis := by
        have hi : i.val < basis.length := by rw [hblen]; exact i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hj_mem : basis.getD j.val [] ∈ basis := by
        have hj : j.val < basis.length := by rw [hblen]; exact j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hprod := evalBasisScaled_mul_evenL1_14 p0 p1 p2 b c hb hc
        (basis.getD i.val []) (basis.getD j.val []) (hrow_ok i) (hrow_ok j)
      have hsc := (hprod.smul z).mono (le_refl 14) (Nat.mul_le_mul hzbd
        (Nat.mul_le_mul (hrow_le_max _ _ hi_mem) (hrow_le_max _ _ hj_mem)))
      rcases hsc with ⟨g, hg, hgeq⟩
      exact ⟨g, hg, fun w0 => by rw [← hgeq w0, hzeq]; ring⟩)
  refine hsum.mono (le_refl 14) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

end Octahedron
