/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pure GMP-`Nat` Biased Bernstein Subdivision Engine (`D = 15` and `D = 30`)

Kernel-computable exact-integer midpoint de Casteljau subdivision on `Δ₂ × [0, 1]` using
pure GMP-`Nat` arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.ble`, `Nat.blt`)
with constant bias `BIAS` and ceiling right-shifts (`ceilDivPow2`).
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-- O(1) lookup table for `2^k` (`k ≤ 30`), avoiding repeated `Nat.pow` reduction in kernels. -/
@[inline] def pow2Tbl : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608 | 24 => 16777216
  | 25 => 33554432 | 26 => 67108864 | 27 => 134217728 | 28 => 268435456 | 29 => 536870912
  | 30 => 1073741824
  | k => Nat.pow 2 k

lemma pow2Tbl_eq (k : Nat) : pow2Tbl k = 2 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
  | k + 31 => rfl

/-- Exact ceiling division `⌈x / 2^k⌉` in pure GMP `Nat`. -/
@[inline] def ceilDivPow2 (x k : Nat) : Nat :=
  let p := pow2Tbl k
  Nat.div (Nat.add x (Nat.sub p 1)) p

lemma le_ceilDivPow2_mul (x k : Nat) : (x : ℝ) ≤ ((ceilDivPow2 x k : Nat) : ℝ) * (2 : ℝ) ^ k := by
  have hp_eq : pow2Tbl k = 2 ^ k := pow2Tbl_eq k
  have hp_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hnat : x ≤ ceilDivPow2 x k * 2 ^ k := by
    have hc : ceilDivPow2 x k = (x + (2 ^ k - 1)) / 2 ^ k := by
      unfold ceilDivPow2; rw [hp_eq]; rfl
    rw [hc]
    have hdiv := Nat.div_add_mod (x + (2 ^ k - 1)) (2 ^ k)
    have hmod : (x + (2 ^ k - 1)) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp_pos
    have hmul : (x + (2 ^ k - 1)) / 2 ^ k * 2 ^ k = 2 ^ k * ((x + (2 ^ k - 1)) / 2 ^ k) := Nat.mul_comm _ _
    omega
  have hr : ((x : Nat) : ℝ) ≤ ((ceilDivPow2 x k * 2 ^ k : Nat) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_pow] using hr

/-- Exact real 1D Bernstein polynomial evaluation of explicit degree `d` (non-dependent!). -/
noncomputable def evalB1R (d : Nat) (xs : List ℝ) (u v : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (xs.getD j.val 0) * ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val)

/-- Real midpoint averaging step `[a0, a1, ...] ↦ [(a0+a1)/2, ...]`. -/
noncomputable def dcStepR : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => ((a + b) / 2) :: dcStepR (b :: rest)

lemma dcStepR_length : ∀ xs : List ℝ, (dcStepR xs).length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [dcStepR, List.length_cons, Nat.add_sub_cancel]
    have ih := dcStepR_length (b :: rest)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih
    rw [ih]

lemma dcStepR_getD : ∀ (xs : List ℝ) (j : Nat), j < xs.length - 1 →
    (dcStepR xs).getD j 0 = (xs.getD j 0 + xs.getD (j + 1) 0) / 2
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, 0, _ => rfl
  | a :: b :: rest, j + 1, h => by
    simp only [dcStepR, List.getD_cons_succ]
    apply dcStepR_getD (b :: rest) j
    simp only [List.length_cons] at h ⊢; omega

/-- Drop the last element of a list. -/
def dropLastR : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLastR xs

lemma dropLastR_length : ∀ xs : List ℝ, (dropLastR xs).length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [dropLastR, List.length_cons, Nat.add_sub_cancel]
    have ih := dropLastR_length (b :: rest)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih
    rw [ih]

lemma dropLastR_getD : ∀ (xs : List ℝ) (j : Nat), j < xs.length - 1 →
    (dropLastR xs).getD j 0 = xs.getD j 0
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: b :: rest, 0, _ => rfl
  | x :: b :: rest, j + 1, h => by
    simp only [dropLastR, List.getD_cons_succ]
    apply dropLastR_getD (b :: rest) j
    simp only [List.length_cons] at h ⊢; omega

/-- Fundamental Pascal recurrence for 1D Bernstein evaluation! -/
lemma evalB1R_succ (d : Nat) (x0 : ℝ) (rest : List ℝ) (hlen : rest.length = d + 1) (u v : ℝ) :
    evalB1R (d + 1) (x0 :: rest) u v =
      v * evalB1R d (dropLastR (x0 :: rest)) u v + u * evalB1R d rest u v := by
  unfold evalB1R
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ j : Fin (d + 1), (dropLastR (x0 :: rest)).getD j.val 0 = (x0 :: rest).getD j.val 0 :=
    fun j => dropLastR_getD (x0 :: rest) j.val (by simp [hlen]; omega)
  simp_rw [h1]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_succ]
  rw [Fin.sum_univ_castSucc (f := fun k : Fin (d + 1) =>
      (x0 :: rest).getD (k.val + 1) 0 * ((Nat.choose (d + 1) (k.val + 1) : Nat) : ℝ) * u ^ (k.val + 1) * v ^ (d + 1 - (k.val + 1)))]
  rw [Fin.sum_univ_succ (f := fun j : Fin (d + 1) =>
      v * ((x0 :: rest).getD j.val 0 * ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val)))]
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (d + 1) =>
      u * (rest.getD j.val 0 * ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val)))]
  have hint :
      (∑ k : Fin d, (x0 :: rest).getD (k.val + 1) 0 * ((Nat.choose (d + 1) (k.val + 1) : Nat) : ℝ) * u ^ (k.val + 1) * v ^ (d + 1 - (k.val + 1))) =
      (∑ k : Fin d, v * ((x0 :: rest).getD (k.val + 1) 0 * ((Nat.choose d (k.val + 1) : Nat) : ℝ) * u ^ (k.val + 1) * v ^ (d - (k.val + 1)))) +
      (∑ k : Fin d, u * (rest.getD k.val 0 * ((Nat.choose d k.val : Nat) : ℝ) * u ^ k.val * v ^ (d - k.val))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < d := k.isLt
    have hch : ((Nat.choose (d + 1) (k.val + 1) : Nat) : ℝ) =
        ((Nat.choose d k.val : Nat) : ℝ) + ((Nat.choose d (k.val + 1) : Nat) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ d k.val
    have hexp1 : d + 1 - (k.val + 1) = d - k.val := by omega
    have hexp2 : d - k.val = (d - (k.val + 1)) + 1 := by omega
    simp only [List.getD_cons_succ]
    rw [hch, hexp1, hexp2, pow_succ, pow_succ]
    ring
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero,
    Fin.val_last, Nat.choose_self, Nat.sub_self, Fin.val_succ, Fin.val_castSucc, List.getD_cons_succ]
  simp only [List.getD_cons_succ] at hint
  rw [hint, pow_succ, pow_succ]
  ring

/-- Real midpoint de Casteljau left sub-polygon list! -/
noncomputable def dcLeftR : Nat → List ℝ → List ℝ
  | 0, xs => match xs with | [] => [] | h :: _ => [h]
  | k + 1, xs => match xs with | [] => [] | h :: _ => h :: dcLeftR k (dcStepR xs)

lemma dcLeftR_length : ∀ (k : Nat) (xs : List ℝ), xs.length = k + 1 → (dcLeftR k xs).length = k + 1
  | 0, [_], _ => rfl
  | k + 1, x :: y :: rest, h => by
    simp only [dcLeftR, List.length_cons]
    have h1 : (dcStepR (x :: y :: rest)).length = k + 1 := by
      rw [dcStepR_length]; simp only [List.length_cons] at h ⊢; omega
    rw [dcLeftR_length k _ h1]

lemma dropLastR_dcStepR : ∀ xs : List ℝ, dropLastR (dcStepR xs) = dcStepR (dropLastR xs)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    simp only [dcStepR, dropLastR]
    congr 1
    exact dropLastR_dcStepR (b :: c :: rest)

lemma dropLastR_dcLeftR : ∀ (k : Nat) (xs : List ℝ), xs.length = k + 2 →
    dropLastR (dcLeftR (k + 1) xs) = dcLeftR k (dropLastR xs)
  | 0, [a, b], _ => rfl
  | k + 1, a :: b :: c :: rest, h => by
    have h1 : (dcStepR (a :: b :: c :: rest)).length = k + 2 := by
      rw [dcStepR_length]; simp only [List.length_cons] at h ⊢; omega
    have hne : dcLeftR (k + 1) (dcStepR (a :: b :: c :: rest)) ≠ [] := by
      intro hemp
      have hl := dcLeftR_length (k + 1) (dcStepR (a :: b :: c :: rest)) h1
      rw [hemp] at hl; simp at hl
    change dropLastR (a :: dcLeftR (k + 1) (dcStepR (a :: b :: c :: rest))) =
      a :: dcLeftR k (dcStepR (a :: b :: dropLastR (c :: rest)))
    cases hd : dcLeftR (k + 1) (dcStepR (a :: b :: c :: rest)) with
    | nil => exact absurd hd hne
    | cons y ys =>
      simp only [dropLastR]
      congr 1
      rw [← hd, dropLastR_dcLeftR k (dcStepR (a :: b :: c :: rest)) h1, dropLastR_dcStepR]
      rfl

/-- EXACT 1D DE CASTELJAU LEFT SUBDIVISION IDENTITY! -/
theorem evalB1R_dcLeftR : ∀ (d : Nat) (xs : List ℝ), xs.length = d + 1 →
    ∀ u v : ℝ, evalB1R d xs u v = evalB1R d (dcLeftR d xs) (2 * u) (v - u)
  | 0, [a], _, u, v => by simp [evalB1R, dcLeftR]
  | d + 1, a :: b :: rest, hlen, u, v => by
    have hstep_len : (dcStepR (a :: b :: rest)).length = d + 1 := by
      rw [dcStepR_length, hlen]; omega
    have hdrop_len : (dropLastR (a :: b :: rest)).length = d + 1 := by
      rw [dropLastR_length, hlen]; omega
    have havg : evalB1R d (dcStepR (a :: b :: rest)) u v =
        (evalB1R d (dropLastR (a :: b :: rest)) u v + evalB1R d (b :: rest) u v) / 2 := by
      unfold evalB1R
      rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < (a :: b :: rest).length - 1 := by omega
      rw [dcStepR_getD _ j.val hj, dropLastR_getD _ j.val hj, List.getD_cons_succ]
      ring
    rw [evalB1R_succ d a (b :: rest) (by simp at hlen ⊢; omega)]
    have hsplit : v * evalB1R d (dropLastR (a :: b :: rest)) u v + u * evalB1R d (b :: rest) u v =
        (v - u) * evalB1R d (dropLastR (a :: b :: rest)) u v + (2 * u) * evalB1R d (dcStepR (a :: b :: rest)) u v := by
      rw [havg]; ring
    rw [hsplit]
    rw [evalB1R_dcLeftR d (dropLastR (a :: b :: rest)) hdrop_len u v,
        evalB1R_dcLeftR d (dcStepR (a :: b :: rest)) hstep_len u v]
    have hdl := dropLastR_dcLeftR d (a :: b :: rest) hlen
    have hll : (dcLeftR d (dcStepR (a :: b :: rest))).length = d + 1 :=
      dcLeftR_length d _ hstep_len
    simp only [dcLeftR] at hdl ⊢
    rw [← hdl, ← evalB1R_succ d a (dcLeftR d (dcStepR (a :: b :: rest))) hll (2 * u) (v - u)]

/-- Reverse invariance of 1D Bernstein: `evalB1R d xs.reverse u v = evalB1R d xs v u`. -/
lemma evalB1R_reverse (d : Nat) (xs : List ℝ) (hlen : xs.length = d + 1) (u v : ℝ) :
    evalB1R d xs.reverse u v = evalB1R d xs v u := by
  unfold evalB1R
  refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun j _ => ?_
  have hrev_val : (Fin.revPerm j).val = d - j.val := by simp
  have hget : xs.reverse.getD j.val 0 = xs.getD (Fin.revPerm j).val 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_reverse, hlen]; exact j.isLt),
        List.getElem?_eq_getElem (by rw [hlen]; exact (Fin.revPerm j).isLt),
        Option.getD_some, Option.getD_some, List.getElem_reverse]
    congr 1; rw [hlen, hrev_val]; omega
  have hch : Nat.choose d j.val = Nat.choose d (Fin.revPerm j).val := by
    rw [hrev_val]; exact (Nat.choose_symm (by omega)).symm
  have he2 : d - (Fin.revPerm j).val = j.val := by rw [hrev_val]; omega
  rw [hget, hch, he2, hrev_val]
  ring

lemma dcStepR_reverse : ∀ xs : List ℝ, dcStepR xs.reverse = (dcStepR xs).reverse := by
  intro xs
  refine List.ext_getElem ?_ ?_
  · rw [dcStepR_length, List.length_reverse, List.length_reverse, dcStepR_length]
  · intro i h1 h2
    have hlen : (dcStepR xs).length = xs.length - 1 := dcStepR_length xs
    have hi : i < xs.length - 1 := by rw [dcStepR_length, List.length_reverse] at h1; exact h1
    have hget1 : (dcStepR xs.reverse)[i] = (dcStepR xs.reverse).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    have hget2 : (dcStepR xs).reverse[i] = (dcStepR xs).getD (xs.length - 2 - i) 0 := by
      rw [List.getElem_reverse, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : xs.length - 2 - i < (dcStepR xs).length), Option.getD_some]
      congr 1; omega
    rw [hget1, hget2, dcStepR_getD _ i (by rw [List.length_reverse]; exact hi),
        dcStepR_getD _ (xs.length - 2 - i) (by omega)]
    have hr1 : xs.reverse.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some, List.getElem_reverse]
    have hr2 : xs.reverse.getD (i + 1) 0 = xs.getD (xs.length - 2 - i) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some, List.getElem_reverse]
      congr 1; omega
    have hidx2 : xs.length - 2 - i + 1 = xs.length - 1 - i := by omega
    rw [hr1, hr2, hidx2, add_comm]

theorem evalB1R_dcRight_via_reverse (d : Nat) (xs : List ℝ) (hlen : xs.length = d + 1) (u v : ℝ) :
    evalB1R d xs u v = evalB1R d (dcLeftR d xs.reverse).reverse (u - v) (2 * v) := by
  have h1 : (dcLeftR d xs.reverse).length = d + 1 := dcLeftR_length d _ (by rw [List.length_reverse]; exact hlen)
  rw [evalB1R_reverse d _ h1, ← evalB1R_dcLeftR d xs.reverse (by rw [List.length_reverse]; exact hlen) v u,
      evalB1R_reverse d xs hlen]

-- ===========================================================================
-- Pure GMP-`Nat` Biased 1D De Casteljau + Soundness
-- ===========================================================================

@[inline] def dcStepN : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => Nat.add a b :: dcStepN (b :: rest)

@[inline] def lastN : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: xs => lastN xs

def dcGoN : Nat → List Nat → List Nat → List Nat → List Nat × List Nat
  | 0, _, accL, accR => (accL.reverse, accR)
  | k + 1, cur, accL, accR =>
    match dcStepN cur with
    | [] => (accL.reverse, accR)
    | h :: t => dcGoN k (h :: t) (h :: accL) (lastN (h :: t) :: accR)

def normL (idx : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ceilDivPow2 x idx :: normL (Nat.add idx 1) xs

def normR (d idx : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ceilDivPow2 x (Nat.sub d idx) :: normR d (Nat.add idx 1) xs

def dc1DSplitNat (row : List Nat) : List Nat × List Nat :=
  match row with
  | [] => ([], [])
  | h :: t =>
    let d := t.length
    match dcGoN d (h :: t) [h] [lastN (h :: t)] with
    | (ls, rs) => (normL 0 ls, normR d 0 rs)

noncomputable def unbiasRow (bias : Nat) (row : List Nat) : List ℝ :=
  row.map fun (x : Nat) => (x : ℝ) - (bias : ℝ)

noncomputable def unbiasScaled (bias k : Nat) (row : List Nat) : List ℝ :=
  row.map fun (x : Nat) => (x : ℝ) / (2 : ℝ) ^ k - (bias : ℝ)

lemma dcStepN_unbias (bias k : Nat) : ∀ row : List Nat,
    unbiasScaled bias (k + 1) (dcStepN row) = dcStepR (unbiasScaled bias k row)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [dcStepN, unbiasScaled, List.map_cons]
    simp only [dcStepR, Nat.add_eq, Nat.cast_add]
    congr 1
    · rw [pow_succ]; ring
    · exact dcStepN_unbias bias k (b :: rest)

lemma dcStepN_length : ∀ row : List Nat, (dcStepN row).length = row.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [dcStepN, List.length_cons, Nat.add_sub_cancel]
    have ih := dcStepN_length (b :: rest)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih
    rw [ih]

lemma lastN_eq_getLast (row : List Nat) (hne : row ≠ []) :
    lastN row = row.getLast hne := by
  induction row with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [lastN, List.getLast_cons (List.cons_ne_nil b bs)]
      exact ih (List.cons_ne_nil b bs)

lemma dcGoN_spec : ∀ (rem : Nat) (cur accL accR : List Nat),
    cur.length = rem + 1 →
    (dcGoN rem cur accL accR).1 = accL.reverse ++ (dcGoN rem cur [] []).1 ∧
    (dcGoN rem cur accL accR).2 = (dcGoN rem cur [] []).2 ++ accR
  | 0, _, accL, accR, _ => by simp [dcGoN]
  | r + 1, cur, accL, accR, hlen => by
    have hnxt_len : (dcStepN cur).length = r + 1 := by rw [dcStepN_length, hlen]; omega
    cases hnxt : dcStepN cur with
    | nil => rw [hnxt] at hnxt_len; simp at hnxt_len
    | cons h t =>
      simp only [dcGoN, hnxt]
      have h1 := dcGoN_spec r (h :: t) (h :: accL) (lastN (h :: t) :: accR) (by rw [← hnxt]; exact hnxt_len)
      have h2 := dcGoN_spec r (h :: t) [h] [lastN (h :: t)] (by rw [← hnxt]; exact hnxt_len)
      constructor
      · rw [h1.1, h2.1]; simp [List.reverse_cons, List.append_assoc]
      · rw [h1.2, h2.2]; simp [List.append_assoc]

lemma dcLeftR_unbias_eq (bias : Nat) : ∀ (rem k : Nat) (cur : List Nat),
    cur.length = rem + 1 →
    let ls := cur.head! :: (dcGoN rem cur [] []).1
    ls.length = rem + 1 ∧
    ∀ j : Fin (rem + 1),
      ((ls.getD j.val 0 : Nat) : ℝ) / (2 : ℝ) ^ (k + j.val) - (bias : ℝ) =
      (dcLeftR rem (unbiasScaled bias k cur)).getD j.val 0
  | 0, k, [a], _ => by
    refine ⟨rfl, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst hj; simp [dcGoN, dcLeftR, unbiasScaled]
  | r + 1, k, a :: b :: rest, hlen => by
    have hnxt_len : (dcStepN (a :: b :: rest)).length = r + 1 := by
      rw [dcStepN_length, hlen]; omega
    cases hnxt : dcStepN (a :: b :: rest) with
    | nil => rw [hnxt] at hnxt_len; simp at hnxt_len
    | cons h t =>
      have ih := dcLeftR_unbias_eq bias r (k + 1) (h :: t) (by rw [← hnxt]; exact hnxt_len)
      have hspec := (dcGoN_spec r (h :: t) [h] [lastN (h :: t)] (by rw [← hnxt]; exact hnxt_len)).1
      simp only [dcGoN, hnxt, List.head!_cons] at ih hspec ⊢
      rw [hspec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      refine ⟨by simpa [List.length_cons] using ih.1, fun j => ?_⟩
      cases j using Fin.cases with
      | zero => simp [dcLeftR, unbiasScaled]
      | succ j' =>
        have hstep := dcStepN_unbias bias k (a :: b :: rest)
        rw [hnxt] at hstep
        have hdcl : dcLeftR (r + 1) (unbiasScaled bias k (a :: b :: rest)) =
            (((a : ℝ) / (2 : ℝ) ^ k - (bias : ℝ)) :: dcLeftR r (dcStepR (unbiasScaled bias k (a :: b :: rest)))) := by
          simp [unbiasScaled, dcLeftR]
        rw [hdcl]
        simp only [Fin.val_succ, List.getD_cons_succ]
        have hexp : k + (j'.val + 1) = (k + 1) + j'.val := by omega
        rw [hexp, ← hstep]
        exact ih.2 j'

lemma dcRightR_unbias_eq (bias : Nat) : ∀ (rem k : Nat) (cur : List Nat),
    cur.length = rem + 1 →
    let rs := (dcGoN rem cur [] []).2 ++ [lastN cur]
    rs.length = rem + 1 ∧
    ∀ j : Fin (rem + 1),
      ((rs.getD j.val 0 : Nat) : ℝ) / (2 : ℝ) ^ (k + (rem - j.val)) - (bias : ℝ) =
      (dcLeftR rem (unbiasScaled bias k cur).reverse).reverse.getD j.val 0
  | 0, k, [a], _ => by
    refine ⟨rfl, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst hj; simp [dcGoN, lastN, dcLeftR, unbiasScaled]
  | r + 1, k, a :: b :: rest, hlen => by
    have hnxt_len : (dcStepN (a :: b :: rest)).length = r + 1 := by
      rw [dcStepN_length, hlen]; omega
    cases hnxt : dcStepN (a :: b :: rest) with
    | nil => rw [hnxt] at hnxt_len; simp at hnxt_len
    | cons h t =>
      have ih := dcRightR_unbias_eq bias r (k + 1) (h :: t) (by rw [← hnxt]; exact hnxt_len)
      have hspec := (dcGoN_spec r (h :: t) [h] [lastN (h :: t)] (by rw [← hnxt]; exact hnxt_len)).2
      simp only [dcGoN, hnxt] at ih hspec ⊢
      rw [hspec]
      refine ⟨by simpa [List.length_append] using ih.1, fun j => ?_⟩
      have hrev_cons : ∃ lr, (unbiasScaled bias k (a :: b :: rest)).reverse =
          (((lastN (a :: b :: rest) : Nat) : ℝ) / (2 : ℝ) ^ k - (bias : ℝ)) :: lr := by
        have hne : unbiasScaled bias k (a :: b :: rest) ≠ [] := by simp [unbiasScaled]
        cases hr : (unbiasScaled bias k (a :: b :: rest)).reverse with
        | nil =>
          have : (unbiasScaled bias k (a :: b :: rest)).reverse.length = 0 := by rw [hr]; rfl
          simp [unbiasScaled] at this
        | cons x xs =>
          refine ⟨xs, ?_⟩
          have hx : x = (unbiasScaled bias k (a :: b :: rest)).getLast hne := by
            have hgl := List.getLast_eq_head_reverse (l := unbiasScaled bias k (a :: b :: rest)) hne
            simp only [hr, List.head_cons] at hgl
            exact hgl.symm
          rw [hx]
          unfold unbiasScaled at hne ⊢
          rw [List.getLast_map, ← lastN_eq_getLast (a :: b :: rest) (List.cons_ne_nil _ _)]
      rcases hrev_cons with ⟨lr, hlr⟩
      have hstep_rev : dcStepR (unbiasScaled bias k (a :: b :: rest)).reverse = (unbiasScaled bias (k + 1) (h :: t)).reverse := by
        rw [dcStepR_reverse, ← dcStepN_unbias bias k (a :: b :: rest), hnxt]
      have hdc_eq : (dcLeftR (r + 1) (unbiasScaled bias k (a :: b :: rest)).reverse).reverse =
          (dcLeftR r (unbiasScaled bias (k + 1) (h :: t)).reverse).reverse ++
          [(((lastN (a :: b :: rest) : Nat) : ℝ) / (2 : ℝ) ^ k - (bias : ℝ))] := by
        conv_lhs => rw [hlr]
        simp only [dcLeftR, List.reverse_cons]
        rw [← hlr, hstep_rev]
      rw [hdc_eq]
      have hlen_rhs : (dcLeftR r (unbiasScaled bias (k + 1) (h :: t)).reverse).reverse.length = r + 1 := by
        rw [List.length_reverse, dcLeftR_length r _ (by rw [List.length_reverse, unbiasScaled, List.length_map]; rw [← hnxt]; exact hnxt_len)]
      by_cases hlast : j.val = r + 1
      · rw [hlast, Nat.sub_self, add_zero]
        have hget1 : (((dcGoN r (h :: t) [] []).2 ++ [lastN (h :: t)]) ++ [lastN (a :: b :: rest)]).getD (r + 1) 0 =
            lastN (a :: b :: rest) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ih.1, Nat.sub_self]; rfl
        have hget2 : ((dcLeftR r (unbiasScaled bias (k + 1) (h :: t)).reverse).reverse ++
            [(((lastN (a :: b :: rest) : Nat) : ℝ) / (2 : ℝ) ^ k - (bias : ℝ))]).getD (r + 1) 0 =
            (((lastN (a :: b :: rest) : Nat) : ℝ) / (2 : ℝ) ^ k - (bias : ℝ)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_rhs, Nat.sub_self]; rfl
        rw [hget1, hget2]
      · have hjlt : j.val < r + 1 := by omega
        let j' : Fin (r + 1) := ⟨j.val, hjlt⟩
        have hget1 : (((dcGoN r (h :: t) [] []).2 ++ [lastN (h :: t)]) ++ [lastN (a :: b :: rest)]).getD j.val 0 =
            ((dcGoN r (h :: t) [] []).2 ++ [lastN (h :: t)]).getD j'.val 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        have hget2 : ((dcLeftR r (unbiasScaled bias (k + 1) (h :: t)).reverse).reverse ++
            [(((lastN (a :: b :: rest) : Nat) : ℝ) / (2 : ℝ) ^ k - (bias : ℝ))]).getD j.val 0 =
            (dcLeftR r (unbiasScaled bias (k + 1) (h :: t)).reverse).reverse.getD j'.val 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        rw [hget1, hget2]
        have hexp : k + (r + 1 - j.val) = (k + 1) + (r - j'.val) := by dsimp [j']; omega
        rw [hexp]
        exact ih.2 j'

lemma normL_length : ∀ (idx : Nat) (xs : List Nat), (normL idx xs).length = xs.length
  | _, [] => rfl
  | idx, _ :: xs => by simp [normL, normL_length (idx + 1) xs]

lemma normR_length : ∀ (d idx : Nat) (xs : List Nat), (normR d idx xs).length = xs.length
  | _, _, [] => rfl
  | d, idx, _ :: xs => by simp [normR, normR_length d (idx + 1) xs]

lemma normL_getD : ∀ (idx : Nat) (xs : List Nat) (j : Nat), j < xs.length →
    (normL idx xs).getD j 0 = ceilDivPow2 (xs.getD j 0) (idx + j)
  | _, [], _, h => by simp at h
  | idx, x :: xs, 0, _ => by simp [normL]
  | idx, x :: xs, j + 1, h => by
    simp only [normL, List.getD_cons_succ, Nat.add_eq]
    rw [normL_getD (idx + 1) xs j (by simp at h; omega)]
    congr 1; omega

lemma normR_getD : ∀ (d idx : Nat) (xs : List Nat) (j : Nat), j < xs.length →
    (normR d idx xs).getD j 0 = ceilDivPow2 (xs.getD j 0) (d - (idx + j))
  | _, _, [], _, h => by simp at h
  | d, idx, x :: xs, 0, _ => by simp [normR]
  | d, idx, x :: xs, j + 1, h => by
    simp only [normR, List.getD_cons_succ, Nat.add_eq, Nat.sub_eq]
    rw [normR_getD d (idx + 1) xs j (by simp at h; omega)]
    congr 1; omega

lemma evalB1R_mono (d : Nat) (xs ys : List ℝ)
    (hle : ∀ j : Fin (d + 1), xs.getD j.val 0 ≤ ys.getD j.val 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    evalB1R d xs u v ≤ evalB1R d ys u v := by
  unfold evalB1R
  refine Finset.sum_le_sum fun j _ => ?_
  have hcoef : 0 ≤ ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val) := by positivity
  have hj := hle j
  nlinarith

lemma unbiasRow_getD (bias : Nat) (xs : List Nat) (j : Nat) (hj : j < xs.length) :
    (unbiasRow bias xs).getD j 0 = ((xs.getD j 0 : Nat) : ℝ) - (bias : ℝ) := by
  rw [unbiasRow, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, Option.getD_some]

/-- MASTER 1D SOUNDNESS THEOREM FOR `dc1DSplitNat`! -/
theorem dc1DSplitNat_sound (bias d : Nat) (row : List Nat) (hlen : row.length = d + 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (dc1DSplitNat row).1.length = d + 1 ∧ (dc1DSplitNat row).2.length = d + 1 ∧
    (u ≤ v → evalB1R d (unbiasRow bias row) u v ≤ evalB1R d (unbiasRow bias (dc1DSplitNat row).1) (2 * u) (v - u)) ∧
    (v ≤ u → evalB1R d (unbiasRow bias row) u v ≤ evalB1R d (unbiasRow bias (dc1DSplitNat row).2) (u - v) (2 * v)) := by
  cases row with
  | nil => simp at hlen
  | cons h t =>
    have htlen : t.length = d := by simp only [List.length_cons] at hlen; omega
    have hspec := dcGoN_spec d (h :: t) [h] [lastN (h :: t)] hlen
    have hLspec := dcLeftR_unbias_eq bias d 0 (h :: t) hlen
    simp only [List.head!_cons] at hLspec
    have hRspec := dcRightR_unbias_eq bias d 0 (h :: t) hlen
    have hls_eq : (dcGoN d (h :: t) [h] [lastN (h :: t)]).1 = h :: (dcGoN d (h :: t) [] []).1 := by
      simpa using hspec.1
    have hrs_eq : (dcGoN d (h :: t) [h] [lastN (h :: t)]).2 = (dcGoN d (h :: t) [] []).2 ++ [lastN (h :: t)] := by
      simpa using hspec.2
    have hfst : (dc1DSplitNat (h :: t)).1 = normL 0 (h :: (dcGoN d (h :: t) [] []).1) := by
      simp only [dc1DSplitNat, htlen, hls_eq]
    have hsnd : (dc1DSplitNat (h :: t)).2 = normR d 0 ((dcGoN d (h :: t) [] []).2 ++ [lastN (h :: t)]) := by
      simp only [dc1DSplitNat, htlen, hrs_eq]
    rw [hfst, hsnd]
    have hLlen : (normL 0 (h :: (dcGoN d (h :: t) [] []).1)).length = d + 1 := by
      rw [normL_length]; exact hLspec.1
    have hRlen : (normR d 0 ((dcGoN d (h :: t) [] []).2 ++ [lastN (h :: t)])).length = d + 1 := by
      rw [normR_length]; exact hRspec.1
    refine ⟨hLlen, hRlen, ?_, ?_⟩
    · intro huv
      have hunb : unbiasRow bias (h :: t) = unbiasScaled bias 0 (h :: t) := by
        simp [unbiasRow, unbiasScaled]
      have hus_len : (unbiasScaled bias 0 (h :: t)).length = d + 1 := by simp [unbiasScaled]; simpa using hlen
      rw [hunb, evalB1R_dcLeftR d (unbiasScaled bias 0 (h :: t)) hus_len u v]
      refine evalB1R_mono d _ _ ?_ (by linarith) (by linarith)
      intro j
      rw [← hLspec.2 j, unbiasRow_getD bias _ j.val (by rw [hLlen]; exact j.isLt),
          normL_getD 0 _ j.val (by rw [hLspec.1]; exact j.isLt)]
      simp only [zero_add]
      have hdiv := le_ceilDivPow2_mul ((h :: (dcGoN d (h :: t) [] []).1).getD j.val 0) j.val
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ j.val := by positivity
      have hdiv' := (div_le_iff₀ hp_pos).mpr hdiv
      linarith
    · intro hvu
      have hunb : unbiasRow bias (h :: t) = unbiasScaled bias 0 (h :: t) := by
        simp [unbiasRow, unbiasScaled]
      have hus_len : (unbiasScaled bias 0 (h :: t)).length = d + 1 := by simp [unbiasScaled]; simpa using hlen
      rw [hunb, evalB1R_dcRight_via_reverse d (unbiasScaled bias 0 (h :: t)) hus_len u v]
      refine evalB1R_mono d _ _ ?_ (by linarith) (by linarith)
      intro j
      rw [← hRspec.2 j, unbiasRow_getD bias _ j.val (by rw [hRlen]; exact j.isLt),
          normR_getD d 0 _ j.val (by rw [hRspec.1]; exact j.isLt)]
      simp only [zero_add]
      have hdiv := le_ceilDivPow2_mul (((dcGoN d (h :: t) [] []).2 ++ [lastN (h :: t)]).getD j.val 0) (d - j.val)
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (d - j.val) := by positivity
      have hdiv' := (div_le_iff₀ hp_pos).mpr hdiv
      linarith

end Octahedron
