module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Octahedron.HermiteFourier
public import Octahedron.PolyInterp

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedron.Kronecker

1D Kronecker substitution uniqueness for integer-coefficient polynomials with an `L¹` bound,
plus exact integer-coefficient polynomial representations of `hermitePhys n` and
`hermitePhys (2 * k) (√2 * z)`.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-! ### Part 1: Base-`B` Signed-Digit Uniqueness (1D Kronecker Substitution) -/

/-- If `∑ i < N, c i * B^i = 0` in `ℤ` with `|c i| < B` for all `i < N`, then `c i = 0` for all `i < N`. -/
lemma int_base_unique : ∀ (N : ℕ) (B : ℕ) (c : ℕ → ℤ),
    0 < B →
    (∀ i < N, (c i).natAbs < B) →
    (∑ i ∈ Finset.range N, c i * (B : ℤ) ^ i) = 0 →
    ∀ i < N, c i = 0
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | N + 1, B, c, hB, hbd, hsum, i, hi => by
    rw [Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one] at hsum
    have hpow : ∀ k : ℕ, (B : ℤ) ^ (k + 1) = (B : ℤ) * (B : ℤ) ^ k := fun k => by
      rw [pow_succ']
    have hfactor : (∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ (k + 1)) =
        (B : ℤ) * (∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpow]; ring
    rw [hfactor] at hsum
    have hdvd : (B : ℤ) ∣ c 0 := by
      refine ⟨-(∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k), ?_⟩
      linarith
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hpos : 0 < (c 0).natAbs := Int.natAbs_pos.mpr hne
      have hdvdN : B ∣ (c 0).natAbs := Int.ofNat_dvd_left.mp hdvd
      have hle : B ≤ (c 0).natAbs := Nat.le_of_dvd hpos hdvdN
      have hlt : (c 0).natAbs < B := hbd 0 (Nat.zero_lt_succ N)
      omega
    rw [hc0, add_zero] at hsum
    have hBne : (B : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hB)
    have htail : (∑ k ∈ Finset.range N, c (k + 1) * (B : ℤ) ^ k) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hBne
    cases i with
    | zero => exact hc0
    | succ i' =>
      exact int_base_unique N B (fun k => c (k + 1)) hB
        (fun k hk => hbd (k + 1) (Nat.succ_lt_succ hk)) htail i' (Nat.lt_of_succ_lt_succ hi)

/-- An integer-coefficient univariate polynomial of degree `≤ D` with `L¹` coefficient sum `≤ M`. -/
def IsIntPolyL1 (D M : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℤ,
    (∑ i ∈ Finset.range (D + 1), (c i).natAbs) ≤ M ∧
    ∀ x : ℝ, f x = ∑ i ∈ Finset.range (D + 1), (c i : ℝ) * x ^ i

/-- An even integer-coefficient univariate polynomial `∑ i ≤ D, c_i * (x^2)^i` with `L¹` sum `≤ M`. -/
def IsEvenIntPolyL1 (D M : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IsIntPolyL1 D M g ∧ ∀ x : ℝ, f x = g (x ^ 2)

/-- 1D Kronecker uniqueness: if `f` has `IsIntPolyL1 D M f`, `M < B`, and `f B = 0`, then `f ≡ 0`! -/
theorem kronecker_poly1_eq_zero {D M B : ℕ} {f : ℝ → ℝ}
    (hf : IsIntPolyL1 D M f) (hMB : M < B) (hzero : f (B : ℝ) = 0) :
    ∀ x : ℝ, f x = 0 := by
  rcases hf with ⟨c, hL1, hfeq⟩
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le M) hMB
  have hsumR : (∑ i ∈ Finset.range (D + 1), (c i : ℝ) * (B : ℝ) ^ i) = 0 := by
    rw [← hfeq (B : ℝ)]; exact hzero
  have hsumZ : (∑ i ∈ Finset.range (D + 1), c i * (B : ℤ) ^ i) = 0 := by
    have hcast : (((∑ i ∈ Finset.range (D + 1), c i * (B : ℤ) ^ i) : ℤ) : ℝ) = 0 := by
      push_cast; exact hsumR
    exact_mod_cast hcast
  have hbd : ∀ i < D + 1, (c i).natAbs < B := fun i hi => by
    have hle : (c i).natAbs ≤ ∑ j ∈ Finset.range (D + 1), (c j).natAbs :=
      Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    omega
  have hc0 := int_base_unique (D + 1) B c hB hbd hsumZ
  intro x
  rw [hfeq x]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc0 i (Finset.mem_range.mp hi)]
  simp

/-- Two `IsIntPolyL1` functions that agree at `B > M1 + M2` are identically equal on `ℝ`! -/
theorem kronecker_poly1_eq {D M1 M2 B : ℕ} {f g : ℝ → ℝ}
    (hf : IsIntPolyL1 D M1 f) (hg : IsIntPolyL1 D M2 g)
    (hB : M1 + M2 < B) (heq : f (B : ℝ) = g (B : ℝ)) :
    ∀ x : ℝ, f x = g x := by
  rcases hf with ⟨cf, hL1f, hfeq⟩
  rcases hg with ⟨cg, hL1g, hgeq⟩
  have hdiff : IsIntPolyL1 D (M1 + M2) (fun x => f x - g x) := by
    refine ⟨fun i => cf i - cg i, ?_, ?_⟩
    · calc ∑ i ∈ Finset.range (D + 1), (cf i - cg i).natAbs
          ≤ ∑ i ∈ Finset.range (D + 1), ((cf i).natAbs + (cg i).natAbs) :=
            Finset.sum_le_sum fun i _ => Int.natAbs_sub_le (cf i) (cg i)
        _ = (∑ i ∈ Finset.range (D + 1), (cf i).natAbs) +
            (∑ i ∈ Finset.range (D + 1), (cg i).natAbs) := Finset.sum_add_distrib
        _ ≤ M1 + M2 := Nat.add_le_add hL1f hL1g
    · intro x; dsimp only
      rw [hfeq x, hgeq x, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hz := kronecker_poly1_eq_zero hdiff hB (by simp [heq])
  intro x
  have hzx := hz x
  linarith

/-- Even 1D Kronecker uniqueness: if `f, g` have `IsEvenIntPolyL1`, `M1 + M2 < W^2`,
    and `f W = g W`, then `∀ x : ℝ, f x = g x`! -/
theorem kronecker_even_poly1_eq {D M1 M2 W : ℕ} {f g : ℝ → ℝ}
    (hf : IsEvenIntPolyL1 D M1 f) (hg : IsEvenIntPolyL1 D M2 g)
    (hW : M1 + M2 < W * W) (heq : f (W : ℝ) = g (W : ℝ)) :
    ∀ x : ℝ, f x = g x := by
  rcases hf with ⟨pf, hpf, hfeq⟩
  rcases hg with ⟨pg, hpg, hgeq⟩
  have hB : pf ((W * W : ℕ) : ℝ) = pg ((W * W : ℕ) : ℝ) := by
    have hsq : ((W * W : ℕ) : ℝ) = (W : ℝ) ^ 2 := by push_cast; ring
    rw [hsq, ← hfeq (W : ℝ), ← hgeq (W : ℝ)]
    exact heq
  have hall := kronecker_poly1_eq hpf hpg hW hB
  intro x
  rw [hfeq x, hgeq x, hall (x ^ 2)]

/-! ### Part 2: Closure Lemmas for `IsIntPolyL1` and `IsEvenIntPolyL1` -/

lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma IsIntPolyL1.mono {D1 D2 M1 M2 : ℕ} {f : ℝ → ℝ}
    (hD : D1 ≤ D2) (hM : M1 ≤ M2) (hf : IsIntPolyL1 D1 M1 f) : IsIntPolyL1 D2 M2 f := by
  rcases hf with ⟨c, hL1, hfeq⟩
  refine ⟨fun i => if i ≤ D1 then c i else 0, ?_, ?_⟩
  · have hsum : (∑ i ∈ Finset.range (D2 + 1), (if i ≤ D1 then c i else 0).natAbs) =
        ∑ i ∈ Finset.range (D1 + 1), (c i).natAbs := by
      have hsub : Finset.range (D1 + 1) ⊆ Finset.range (D2 + 1) :=
        Finset.range_mono (Nat.succ_le_succ hD)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ D1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hi']
      · intro i _ hni
        have hgt : ¬ i ≤ D1 := by
          intro hle; exact hni (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [hgt]
    rw [hsum]; omega
  · intro x
    rw [hfeq x]
    have hsub : Finset.range (D1 + 1) ⊆ Finset.range (D2 + 1) :=
      Finset.range_mono (Nat.succ_le_succ hD)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ D1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hi']
    · intro i _ hni
      have hgt : ¬ i ≤ D1 := by
        intro hle; exact hni (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hgt]

lemma IsIntPolyL1.const (a : ℤ) : IsIntPolyL1 0 a.natAbs (fun _ => (a : ℝ)) := by
  refine ⟨fun i => if i = 0 then a else 0, ?_, ?_⟩
  · simp
  · intro x; simp

lemma IsIntPolyL1.var : IsIntPolyL1 1 1 (fun x => x) := by
  refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
  · simp [Finset.sum_range_succ]
  · intro x; simp

lemma IsIntPolyL1.add {D M1 M2 : ℕ} {f g : ℝ → ℝ}
    (hf : IsIntPolyL1 D M1 f) (hg : IsIntPolyL1 D M2 g) :
    IsIntPolyL1 D (M1 + M2) (fun x => f x + g x) := by
  rcases hf with ⟨cf, hL1f, hfeq⟩
  rcases hg with ⟨cg, hL1g, hgeq⟩
  refine ⟨fun i => cf i + cg i, ?_, ?_⟩
  · calc ∑ i ∈ Finset.range (D + 1), (cf i + cg i).natAbs
        ≤ ∑ i ∈ Finset.range (D + 1), ((cf i).natAbs + (cg i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_add_le (cf i) (cg i)
      _ = (∑ i ∈ Finset.range (D + 1), (cf i).natAbs) +
          (∑ i ∈ Finset.range (D + 1), (cg i).natAbs) := Finset.sum_add_distrib
      _ ≤ M1 + M2 := Nat.add_le_add hL1f hL1g
  · intro x; dsimp only
    rw [hfeq x, hgeq x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma IsIntPolyL1.sub {D M1 M2 : ℕ} {f g : ℝ → ℝ}
    (hf : IsIntPolyL1 D M1 f) (hg : IsIntPolyL1 D M2 g) :
    IsIntPolyL1 D (M1 + M2) (fun x => f x - g x) := by
  rcases hf with ⟨cf, hL1f, hfeq⟩
  rcases hg with ⟨cg, hL1g, hgeq⟩
  refine ⟨fun i => cf i - cg i, ?_, ?_⟩
  · calc ∑ i ∈ Finset.range (D + 1), (cf i - cg i).natAbs
        ≤ ∑ i ∈ Finset.range (D + 1), ((cf i).natAbs + (cg i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_sub_le (cf i) (cg i)
      _ = (∑ i ∈ Finset.range (D + 1), (cf i).natAbs) +
          (∑ i ∈ Finset.range (D + 1), (cg i).natAbs) := Finset.sum_add_distrib
      _ ≤ M1 + M2 := Nat.add_le_add hL1f hL1g
  · intro x; dsimp only
    rw [hfeq x, hgeq x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma IsIntPolyL1.smul {D M : ℕ} (a : ℤ) {f : ℝ → ℝ} (hf : IsIntPolyL1 D M f) :
    IsIntPolyL1 D (a.natAbs * M) (fun x => (a : ℝ) * f x) := by
  rcases hf with ⟨cf, hL1f, hfeq⟩
  refine ⟨fun i => a * cf i, ?_, ?_⟩
  · calc ∑ i ∈ Finset.range (D + 1), (a * cf i).natAbs
        = ∑ i ∈ Finset.range (D + 1), a.natAbs * (cf i).natAbs :=
          Finset.sum_congr rfl fun i _ => Int.natAbs_mul a (cf i)
      _ = a.natAbs * ∑ i ∈ Finset.range (D + 1), (cf i).natAbs := (Finset.mul_sum ..).symm
      _ ≤ a.natAbs * M := Nat.mul_le_mul_left a.natAbs hL1f
  · intro x; dsimp only
    rw [hfeq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma IsIntPolyL1.mul {D1 D2 M1 M2 : ℕ} {f g : ℝ → ℝ}
    (hf : IsIntPolyL1 D1 M1 f) (hg : IsIntPolyL1 D2 M2 g) :
    IsIntPolyL1 (D1 + D2) (M1 * M2) (fun x => f x * g x) := by
  rcases hf with ⟨cf, hL1f, hfeq⟩
  rcases hg with ⟨cg, hL1g, hgeq⟩
  let cf' : ℕ → ℤ := fun i => if i ≤ D1 then cf i else 0
  let cg' : ℕ → ℤ := fun j => if j ≤ D2 then cg j else 0
  let ch : ℕ → ℤ := fun k => ∑ i ∈ Finset.range (k + 1), cf' i * cg' (k - i)
  refine ⟨ch, ?_, ?_⟩
  · have htri : ∀ k, (ch k).natAbs ≤ ∑ i ∈ Finset.range (k + 1), (cf' i).natAbs * (cg' (k - i)).natAbs := by
      intro k
      calc (ch k).natAbs
          ≤ ∑ i ∈ Finset.range (k + 1), (cf' i * cg' (k - i)).natAbs := natAbs_sum_le _ _
        _ = ∑ i ∈ Finset.range (k + 1), (cf' i).natAbs * (cg' (k - i)).natAbs :=
            Finset.sum_congr rfl fun i _ => Int.natAbs_mul _ _
    have hconv : (∑ k ∈ Finset.range (D1 + D2 + 1), ∑ i ∈ Finset.range (k + 1), (cf' i).natAbs * (cg' (k - i)).natAbs) =
        (∑ i ∈ Finset.range (D1 + 1), (cf i).natAbs) * (∑ j ∈ Finset.range (D2 + 1), (cg j).natAbs) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let S := (Finset.range (D1 + D2 + 1)).sigma (fun k => Finset.range (k + 1))
      rw [← Finset.sum_sigma (s := Finset.range (D1 + D2 + 1)) (t := fun k => Finset.range (k + 1)) (f := fun p => (cf' p.2).natAbs * (cg' (p.1 - p.2)).natAbs)]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2 ≤ D1 ∧ p.1 - p.2 ≤ D2)]
      have hzero_not : ∑ p ∈ S.filter (fun p => ¬(p.2 ≤ D1 ∧ p.1 - p.2 ≤ D2)),
          (cf' p.2).natAbs * (cg' (p.1 - p.2)).natAbs = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnot := (Finset.mem_filter.mp hp).2
        by_cases h1 : p.2 ≤ D1
        · have h2 : ¬(p.1 - p.2 ≤ D2) := fun h => hnot ⟨h1, h⟩
          simp [cg', h2]
        · simp [cf', h1]
      rw [hzero_not, add_zero]
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩
      · intro p1 hp1 p2 hp2 h
        have hS1 := Finset.mem_sigma.mp (Finset.mem_filter.mp hp1).1
        have hS2 := Finset.mem_sigma.mp (Finset.mem_filter.mp hp2).1
        have hle1 : p1.2 ≤ p1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS1.2)
        have hle2 : p2.2 ≤ p2.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS2.2)
        have h2eq : p1.2 = p2.2 := congrArg Prod.fst h
        have hsubeq : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Prod.snd h
        have h1eq : p1.1 = p2.1 := by omega
        exact Sigma.ext h1eq (heq_of_eq h2eq)
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have h1 : q.1 ≤ D1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
        have h2 : q.2 ≤ D2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
            Finset.mem_range.mpr (by dsimp; omega)⟩, h1, by dsimp; omega⟩
        · ext <;> simp
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        simp [cf', cg', h1, h2]
    calc ∑ k ∈ Finset.range (D1 + D2 + 1), (ch k).natAbs
        ≤ ∑ k ∈ Finset.range (D1 + D2 + 1), ∑ i ∈ Finset.range (k + 1), (cf' i).natAbs * (cg' (k - i)).natAbs :=
          Finset.sum_le_sum fun k _ => htri k
      _ = (∑ i ∈ Finset.range (D1 + 1), (cf i).natAbs) * (∑ j ∈ Finset.range (D2 + 1), (cg j).natAbs) := hconv
      _ ≤ M1 * M2 := Nat.mul_le_mul hL1f hL1g
  · intro x; dsimp only
    rw [hfeq x, hgeq x, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hchR : ∀ k, (ch k : ℝ) * x ^ k = ∑ i ∈ Finset.range (k + 1), (cf' i : ℝ) * (cg' (k - i) : ℝ) * x ^ k := by
      intro k
      simp only [ch, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    simp_rw [hchR]
    let S := (Finset.range (D1 + D2 + 1)).sigma (fun k => Finset.range (k + 1))
    rw [← Finset.sum_sigma (s := Finset.range (D1 + D2 + 1)) (t := fun k => Finset.range (k + 1)) (f := fun p => (cf' p.2 : ℝ) * (cg' (p.1 - p.2) : ℝ) * x ^ p.1)]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2 ≤ D1 ∧ p.1 - p.2 ≤ D2)]
    have hzero_not : ∑ p ∈ S.filter (fun p => ¬(p.2 ≤ D1 ∧ p.1 - p.2 ≤ D2)),
        (cf' p.2 : ℝ) * (cg' (p.1 - p.2) : ℝ) * x ^ p.1 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.2 ≤ D1
      · have h2 : ¬(p.1 - p.2 ≤ D2) := fun h => hnot ⟨h1, h⟩
        simp [cg', h2]
      · simp [cf', h1]
    rw [hzero_not, add_zero]
    symm
    refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩
    · intro p1 hp1 p2 hp2 h
      have hS1 := Finset.mem_sigma.mp (Finset.mem_filter.mp hp1).1
      have hS2 := Finset.mem_sigma.mp (Finset.mem_filter.mp hp2).1
      have hle1 : p1.2 ≤ p1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS1.2)
      have hle2 : p2.2 ≤ p2.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS2.2)
      have h2eq : p1.2 = p2.2 := congrArg Prod.fst h
      have hsubeq : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Prod.snd h
      have h1eq : p1.1 = p2.1 := by omega
      exact Sigma.ext h1eq (heq_of_eq h2eq)
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have h1 : q.1 ≤ D1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
      have h2 : q.2 ≤ D2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_range.mpr (by dsimp; omega)⟩, h1, by dsimp; omega⟩
      · ext <;> simp
    · intro p hp
      have hS := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1
      have hle : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS.2)
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      simp only [cf', cg', h1, h2, ↓reduceIte]
      have hpow : x ^ p.1 = x ^ p.2 * x ^ (p.1 - p.2) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]; ring

lemma IsIntPolyL1.sum {ι : Type*} (s : Finset ι) (D : ℕ) (M : ι → ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsIntPolyL1 D (M i) (f i)) :
    IsIntPolyL1 D (∑ i ∈ s, M i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (IsIntPolyL1.const 0).mono (Nat.zero_le D) (le_refl 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma IsIntPolyL1.eval_int_abs_le {D M : ℕ} {f : ℝ → ℝ} (hf : IsIntPolyL1 D M f) (a : ℕ) :
    ∃ z : ℤ, f (a : ℝ) = (z : ℝ) ∧ z.natAbs ≤ M * (max a 1) ^ D := by
  rcases hf with ⟨c, hL1, hfeq⟩
  refine ⟨∑ i ∈ Finset.range (D + 1), c i * (a : ℤ) ^ i, ?_, ?_⟩
  · rw [hfeq (a : ℝ)]; push_cast; rfl
  · calc (∑ i ∈ Finset.range (D + 1), c i * (a : ℤ) ^ i).natAbs
        ≤ ∑ i ∈ Finset.range (D + 1), (c i * (a : ℤ) ^ i).natAbs := natAbs_sum_le _ _
      _ = ∑ i ∈ Finset.range (D + 1), (c i).natAbs * a ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ i ∈ Finset.range (D + 1), (c i).natAbs * (max a 1) ^ D := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : a ^ i ≤ (max a 1) ^ i := Nat.pow_le_pow_left (le_max_left a 1) i
          have h2 : (max a 1) ^ i ≤ (max a 1) ^ D := Nat.pow_le_pow_right (le_max_right a 1) hiD
          exact Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = (∑ i ∈ Finset.range (D + 1), (c i).natAbs) * (max a 1) ^ D := (Finset.sum_mul ..).symm
      _ ≤ M * (max a 1) ^ D := Nat.mul_le_mul_right _ hL1

lemma IsEvenIntPolyL1.mono {D1 D2 M1 M2 : ℕ} {f : ℝ → ℝ}
    (hD : D1 ≤ D2) (hM : M1 ≤ M2) (hf : IsEvenIntPolyL1 D1 M1 f) : IsEvenIntPolyL1 D2 M2 f := by
  rcases hf with ⟨g, hg, hfeq⟩
  exact ⟨g, hg.mono hD hM, hfeq⟩

lemma IsEvenIntPolyL1.add {D M1 M2 : ℕ} {f1 f2 : ℝ → ℝ}
    (h1 : IsEvenIntPolyL1 D M1 f1) (h2 : IsEvenIntPolyL1 D M2 f2) :
    IsEvenIntPolyL1 D (M1 + M2) (fun x => f1 x + f2 x) := by
  rcases h1 with ⟨g1, hg1, he1⟩
  rcases h2 with ⟨g2, hg2, he2⟩
  exact ⟨fun t => g1 t + g2 t, hg1.add hg2, fun x => by dsimp only; rw [he1, he2]⟩

lemma IsEvenIntPolyL1.smul {D M : ℕ} (a : ℤ) {f : ℝ → ℝ} (hf : IsEvenIntPolyL1 D M f) :
    IsEvenIntPolyL1 D (a.natAbs * M) (fun x => (a : ℝ) * f x) := by
  rcases hf with ⟨g, hg, he⟩
  exact ⟨fun t => (a : ℝ) * g t, hg.smul a, fun x => by dsimp only; rw [he]⟩

lemma IsEvenIntPolyL1.sum {ι : Type*} (s : Finset ι) (D : ℕ) (M : ι → ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsEvenIntPolyL1 D (M i) (f i)) :
    IsEvenIntPolyL1 D (∑ i ∈ s, M i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simpa using (IsIntPolyL1.const 0).mono (Nat.zero_le D) (le_refl 0), fun _ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

/-! ### Part 3: Hermite `L¹` Bounds and Even-Hermite `H_{2k}(√2 * z)` Recurrence -/

/-- Exact `L¹` bound for `hermitePhys n`. -/
def L1H : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * L1H (k + 1) + 2 * (k + 1) * L1H k

/-- Even/odd `IsIntPolyL1` decomposition of `hermitePhys n` by strong induction. -/
lemma hermitePhys_parity_L1 : ∀ n : ℕ,
    (n % 2 = 0 → ∃ g : ℝ → ℝ, IsIntPolyL1 (n / 2) (L1H n) g ∧ ∀ x : ℝ, hermitePhys n x = g (x ^ 2)) ∧
    (n % 2 = 1 → ∃ g : ℝ → ℝ, IsIntPolyL1 (n / 2) (L1H n) g ∧ ∀ x : ℝ, hermitePhys n x = x * g (x ^ 2))
  | 0 => ⟨fun _ => ⟨fun _ => 1, by simpa [L1H] using IsIntPolyL1.const 1, fun x => by simp [hermitePhys]⟩,
          fun h => by omega⟩
  | 1 => ⟨fun h => by omega,
          fun _ => ⟨fun _ => 2, by simpa [L1H] using IsIntPolyL1.const 2, fun x => by simp [hermitePhys]; ring⟩⟩
  | k + 2 => by
    have ih1 := hermitePhys_parity_L1 (k + 1)
    have ih0 := hermitePhys_parity_L1 k
    constructor
    · intro hev
      have hk0 : k % 2 = 0 := by omega
      have hk1 : (k + 1) % 2 = 1 := by omega
      rcases ih1.2 hk1 with ⟨g1, hg1, h1eq⟩
      rcases ih0.1 hk0 with ⟨g0, hg0, h0eq⟩
      refine ⟨fun t => (2 : ℝ) * (t * g1 t) - ((2 * (k + 1) : ℕ) : ℝ) * g0 t, ?_, ?_⟩
      · have hA : IsIntPolyL1 ((k + 2) / 2) (2 * L1H (k + 1)) (fun t => (2 : ℝ) * (t * g1 t)) := by
          have hm := (IsIntPolyL1.var.mul hg1).smul (2 : ℤ)
          refine hm.mono (by omega) (by simp)
        have hB : IsIntPolyL1 ((k + 2) / 2) (2 * (k + 1) * L1H k)
            (fun t => ((2 * (k + 1) : ℕ) : ℝ) * g0 t) := by
          have hm := hg0.smul ((2 * (k + 1) : ℕ) : ℤ)
          have hm' := hm.mono (D2 := (k + 2) / 2) (M2 := 2 * (k + 1) * L1H k) (by omega) (by rw [Int.natAbs_natCast])
          simpa using hm'
        simpa [L1H] using hA.sub hB
      · intro x
        simp only [hermitePhys, h1eq x, h0eq x]
        push_cast; ring
    · intro hodd
      have hk0 : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      rcases ih1.1 hk1 with ⟨g1, hg1, h1eq⟩
      rcases ih0.2 hk0 with ⟨g0, hg0, h0eq⟩
      refine ⟨fun t => (2 : ℝ) * g1 t - ((2 * (k + 1) : ℕ) : ℝ) * g0 t, ?_, ?_⟩
      · have hA : IsIntPolyL1 ((k + 2) / 2) (2 * L1H (k + 1)) (fun t => (2 : ℝ) * g1 t) := by
          have hm := hg1.smul (2 : ℤ)
          refine hm.mono (by omega) (by simp)
        have hB : IsIntPolyL1 ((k + 2) / 2) (2 * (k + 1) * L1H k)
            (fun t => ((2 * (k + 1) : ℕ) : ℝ) * g0 t) := by
          have hm := hg0.smul ((2 * (k + 1) : ℕ) : ℤ)
          have hm' := hm.mono (D2 := (k + 2) / 2) (M2 := 2 * (k + 1) * L1H k) (by omega) (by rw [Int.natAbs_natCast])
          simpa using hm'
        simpa [L1H] using hA.sub hB
      · intro x
        simp only [hermitePhys, h1eq x, h0eq x]
        push_cast; ring

/-- Product of two same-parity `hermitePhys` is an even integer polynomial with `L¹ ≤ L1H a * L1H b`! -/
lemma hermitePhys_mul_even_L1 {a b : ℕ} (hpar : a % 2 = b % 2) :
    IsEvenIntPolyL1 ((a + b) / 2) (L1H a * L1H b) (fun x => hermitePhys a x * hermitePhys b x) := by
  by_cases ha : a % 2 = 0
  · have hb : b % 2 = 0 := by omega
    rcases (hermitePhys_parity_L1 a).1 ha with ⟨ga, hga, haeq⟩
    rcases (hermitePhys_parity_L1 b).1 hb with ⟨gb, hgb, hbeq⟩
    refine ⟨fun t => ga t * gb t, (hga.mul hgb).mono (by omega) (le_refl _), fun x => by dsimp only; rw [haeq, hbeq]⟩
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rcases (hermitePhys_parity_L1 a).2 ha1 with ⟨ga, hga, haeq⟩
    rcases (hermitePhys_parity_L1 b).2 hb1 with ⟨gb, hgb, hbeq⟩
    refine ⟨fun t => t * (ga t * gb t), ?_, fun x => by dsimp only; rw [haeq, hbeq]; ring⟩
    have hm := IsIntPolyL1.var.mul (hga.mul hgb)
    simpa [one_mul] using hm.mono (by omega) (le_refl _)

/-- Integer value & magnitude bound of `hermitePhys n a` for `a : ℕ`. -/
lemma hermitePhys_nat_int_bound (n a : ℕ) :
    ∃ z : ℤ, hermitePhys n (a : ℝ) = (z : ℝ) ∧ z.natAbs ≤ L1H n * (max a 1) ^ n := by
  by_cases hn : n % 2 = 0
  · rcases (hermitePhys_parity_L1 n).1 hn with ⟨g, hg, hgeq⟩
    rcases hg.eval_int_abs_le (a * a) with ⟨z, hzeq, hzbd⟩
    refine ⟨z, ?_, ?_⟩
    · rw [hgeq (a : ℝ)]
      have hsq : ((a * a : ℕ) : ℝ) = (a : ℝ) ^ 2 := by push_cast; ring
      rw [← hsq, hzeq]
    · have hmax : max (a * a) 1 = (max a 1) * (max a 1) := by
        rcases le_or_gt a 1 with h | h
        · have h1 : a * a ≤ 1 := by nlinarith
          simp [max_eq_right h, max_eq_right h1]
        · have h1 : 1 ≤ a * a := by nlinarith
          simp [max_eq_left (le_of_lt h), max_eq_left h1]
      rw [hmax] at hzbd
      have hpow : (max a 1 * max a 1) ^ (n / 2) = (max a 1) ^ n := by
        rw [← sq, ← pow_mul]
        congr 1; omega
      rw [hpow] at hzbd
      exact hzbd
  · have hn1 : n % 2 = 1 := by omega
    rcases (hermitePhys_parity_L1 n).2 hn1 with ⟨g, hg, hgeq⟩
    rcases hg.eval_int_abs_le (a * a) with ⟨z, hzeq, hzbd⟩
    refine ⟨(a : ℤ) * z, ?_, ?_⟩
    · rw [hgeq (a : ℝ)]
      have hsq : ((a * a : ℕ) : ℝ) = (a : ℝ) ^ 2 := by push_cast; ring
      rw [← hsq, hzeq]; push_cast; ring
    · have hmax : max (a * a) 1 = (max a 1) * (max a 1) := by
        rcases le_or_gt a 1 with h | h
        · have h1 : a * a ≤ 1 := by nlinarith
          simp [max_eq_right h, max_eq_right h1]
        · have h1 : 1 ≤ a * a := by nlinarith
          simp [max_eq_left (le_of_lt h), max_eq_left h1]
      rw [hmax] at hzbd
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hpow : (max a 1) * (max a 1 * max a 1) ^ (n / 2) = (max a 1) ^ n := by
        rw [← sq, ← pow_mul, ← pow_succ']
        congr 1; omega
      calc a * z.natAbs
          ≤ max a 1 * (L1H n * (max a 1 * max a 1) ^ (n / 2)) :=
            Nat.mul_le_mul (le_max_left a 1) hzbd
        _ = L1H n * (max a 1 * (max a 1 * max a 1) ^ (n / 2)) := by ring
        _ = L1H n * (max a 1) ^ n := by rw [hpow]

/-- Exact recurrence for `H_{2k}(√2 * z)` as a polynomial in `t = z^2`. -/
def evalHEven : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 8 * t - 2
  | j + 2, t =>
    (8 * t - ((8 * (j + 1) + 2 : ℕ) : ℝ)) * evalHEven (j + 1) t -
      ((8 * (j + 1) * (2 * (j + 1) - 1) : ℕ) : ℝ) * evalHEven j t

/-- Exact `L¹` bound for `evalHEven k`. -/
def L1He : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | j + 2 => (8 * (j + 1) + 10) * L1He (j + 1) + 8 * (j + 1) * (2 * (j + 1) - 1) * L1He j

lemma evalHEven_eq_hermitePhys : ∀ (k : ℕ) (z : ℝ),
    evalHEven k (z ^ 2) = hermitePhys (2 * k) (Real.sqrt 2 * z)
  | 0, z => by simp [evalHEven, hermitePhys]
  | 1, z => by
    simp only [evalHEven, hermitePhys]
    have hsq : (Real.sqrt 2 * z) ^ 2 = 2 * z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; nlinarith
  | j + 2, z => by
    have ih1 := evalHEven_eq_hermitePhys (j + 1) z
    have ih0 := evalHEven_eq_hermitePhys j z
    set u := Real.sqrt 2 * z
    have hu2 : u ^ 2 = 2 * z ^ 2 := by
      simp only [u, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    -- Derive 2-step recurrence for hermitePhys (2j+4) from 1-step recurrence!
    have hstep : hermitePhys (2 * (j + 2)) u =
        (4 * u ^ 2 - ((8 * (j + 1) + 2 : ℕ) : ℝ)) * hermitePhys (2 * (j + 1)) u -
        ((8 * (j + 1) * (2 * (j + 1) - 1) : ℕ) : ℝ) * hermitePhys (2 * j) u := by
      have h2j4 : 2 * (j + 2) = (2 * j + 2) + 2 := by omega
      have h2j3 : 2 * j + 3 = (2 * j + 1) + 2 := by omega
      have h2j2 : 2 * (j + 1) = (2 * j) + 2 := by omega
      have ha : hermitePhys ((2 * j + 2) + 2) u =
          2 * u * hermitePhys (2 * j + 3) u - 2 * ((2 * j + 3 : ℕ) : ℝ) * hermitePhys (2 * j + 2) u := by
        simp only [hermitePhys]
      have hb : hermitePhys ((2 * j + 1) + 2) u =
          2 * u * hermitePhys (2 * j + 2) u - 2 * ((2 * j + 2 : ℕ) : ℝ) * hermitePhys (2 * j + 1) u := by
        simp only [hermitePhys]
      have hc : hermitePhys ((2 * j) + 2) u =
          2 * u * hermitePhys (2 * j + 1) u - 2 * ((2 * j + 1 : ℕ) : ℝ) * hermitePhys (2 * j) u := by
        simp only [hermitePhys]
      rw [h2j4, ha, h2j3, hb, h2j2]
      have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
      rw [hsub]
      push_cast at hc ⊢
      have h2u : 2 * u * hermitePhys (2 * j + 1) u =
          hermitePhys (2 * j + 2) u + 2 * (2 * (j : ℝ) + 1) * hermitePhys (2 * j) u := by
        linarith
      calc 2 * u * (2 * u * hermitePhys (2 * j + 2) u - 2 * (2 * (j : ℝ) + 2) * hermitePhys (2 * j + 1) u) -
            2 * (2 * (j : ℝ) + 1 + 2) * hermitePhys (2 * j + 2) u
          = 4 * u ^ 2 * hermitePhys (2 * j + 2) u - 2 * (2 * (j : ℝ) + 3) * hermitePhys (2 * j + 2) u -
            2 * (2 * (j : ℝ) + 2) * (2 * u * hermitePhys (2 * j + 1) u) := by ring
        _ = 4 * u ^ 2 * hermitePhys (2 * j + 2) u - 2 * (2 * (j : ℝ) + 3) * hermitePhys (2 * j + 2) u -
            2 * (2 * (j : ℝ) + 2) * (hermitePhys (2 * j + 2) u + 2 * (2 * (j : ℝ) + 1) * hermitePhys (2 * j) u) := by
            rw [h2u]
        _ = (4 * u ^ 2 - (8 * ((j : ℝ) + 1) + 2)) * hermitePhys (2 * j + 2) u -
            8 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1) * hermitePhys (2 * j) u := by ring
    simp only [evalHEven, ih1, ih0]
    rw [hstep, hu2]
    ring

lemma evalHEven_L1 : ∀ k : ℕ, IsIntPolyL1 k (L1He k) (evalHEven k)
  | 0 => by simpa [evalHEven, L1He] using IsIntPolyL1.const 1
  | 1 => by
    have h1 := (IsIntPolyL1.var.smul (8 : ℤ)).sub ((IsIntPolyL1.const 2).mono (Nat.zero_le 1) (le_refl 2))
    simpa [evalHEven, L1He] using h1
  | j + 2 => by
    have ih1 := evalHEven_L1 (j + 1)
    have ih0 := evalHEven_L1 j
    have hlin : IsIntPolyL1 1 (8 * (j + 1) + 10) (fun t => 8 * t - ((8 * (j + 1) + 2 : ℕ) : ℝ)) := by
      have hA := IsIntPolyL1.var.smul (8 : ℤ)
      have hB := (IsIntPolyL1.const ((8 * (j + 1) + 2 : ℕ) : ℤ)).mono (Nat.zero_le 1) (le_refl _)
      have hsub := hA.sub hB
      simpa [Int.natAbs_natCast] using hsub.mono (le_refl 1) (by omega)
    have hterm1 : IsIntPolyL1 (j + 2) ((8 * (j + 1) + 10) * L1He (j + 1))
        (fun t => (8 * t - ((8 * (j + 1) + 2 : ℕ) : ℝ)) * evalHEven (j + 1) t) := by
      exact (hlin.mul ih1).mono (by omega) (le_refl _)
    have hterm2 : IsIntPolyL1 (j + 2) (8 * (j + 1) * (2 * (j + 1) - 1) * L1He j)
        (fun t => ((8 * (j + 1) * (2 * (j + 1) - 1) : ℕ) : ℝ) * evalHEven j t) := by
      have hm := ih0.smul ((8 * (j + 1) * (2 * (j + 1) - 1) : ℕ) : ℤ)
      have hm' := hm.mono (D2 := j + 2) (M2 := 8 * (j + 1) * (2 * (j + 1) - 1) * L1He j) (by omega) (by rw [Int.natAbs_natCast])
      simpa using hm'
    simpa [evalHEven, L1He] using hterm1.sub hterm2

/-! ### Part 4: `IsEvenPoly3` Closure Helpers for `PolyInterp.lean` -/

/-- `f` is a polynomial in `(x^2, y^2, z^2)` of total degree `≤ D`. -/
def IsEvenPoly3 (D : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℕ → ℕ → ℝ, ∀ x y z : ℝ, f x y z = evalPoly3 D c (x ^ 2) (y ^ 2) (z ^ 2)

lemma IsEvenPoly3.zero (D : ℕ) : IsEvenPoly3 D (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => 0, fun _ _ _ => by simp [evalPoly3]⟩

lemma IsEvenPoly3.add {D : ℕ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : IsEvenPoly3 D f) (hg : IsEvenPoly3 D g) :
    IsEvenPoly3 D (fun x y z => f x y z + g x y z) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  refine ⟨fun i j k => cf i j k + cg i j k, fun x y z => ?_⟩
  dsimp only; rw [hcf, hcg]
  simp only [evalPoly3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma IsEvenPoly3.smul {D : ℕ} (a : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsEvenPoly3 D f) :
    IsEvenPoly3 D (fun x y z => a * f x y z) := by
  rcases hf with ⟨cf, hcf⟩
  refine ⟨fun i j k => a * cf i j k, fun x y z => ?_⟩
  dsimp only; rw [hcf]
  simp only [evalPoly3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma IsEvenPoly3.sum {ι : Type*} (s : Finset ι) (D : ℕ) (f : ι → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsEvenPoly3 D (f i)) :
    IsEvenPoly3 D (fun x y z => ∑ i ∈ s, f i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsEvenPoly3.zero D
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Separable product of three 1D even polynomials of degrees `d0, d1, d2` with `d0+d1+d2 ≤ D`. -/
lemma IsEvenPoly3.sep {D d0 d1 d2 M0 M1 M2 : ℕ} (hd : d0 + d1 + d2 ≤ D)
    {f0 f1 f2 : ℝ → ℝ}
    (h0 : IsEvenIntPolyL1 d0 M0 f0) (h1 : IsEvenIntPolyL1 d1 M1 f1) (h2 : IsEvenIntPolyL1 d2 M2 f2) :
    IsEvenPoly3 D (fun x y z => f0 x * f1 y * f2 z) := by
  rcases h0 with ⟨g0, ⟨c0, _, hc0⟩, hf0⟩
  rcases h1 with ⟨g1, ⟨c1, _, hc1⟩, hf1⟩
  rcases h2 with ⟨g2, ⟨c2, _, hc2⟩, hf2⟩
  let c : ℕ → ℕ → ℕ → ℝ := fun i j k =>
    if i ≤ d0 ∧ j ≤ d1 ∧ k ≤ d2 then (c0 i : ℝ) * (c1 j : ℝ) * (c2 k : ℝ) else 0
  refine ⟨c, fun x y z => ?_⟩
  dsimp only; rw [hf0, hf1, hf2, hc0, hc1, hc2]
  unfold evalPoly3
  have hL :
      (∑ i ∈ Finset.range (d0 + 1), (c0 i : ℝ) * (x ^ 2) ^ i) *
      (∑ j ∈ Finset.range (d1 + 1), (c1 j : ℝ) * (y ^ 2) ^ j) *
      (∑ k ∈ Finset.range (d2 + 1), (c2 k : ℝ) * (z ^ 2) ^ k) =
      ∑ i ∈ Finset.range (d0 + 1), ∑ j ∈ Finset.range (d1 + 1), ∑ k ∈ Finset.range (d2 + 1),
        (c0 i : ℝ) * (c1 j : ℝ) * (c2 k : ℝ) * (x ^ 2) ^ i * (y ^ 2) ^ j * (z ^ 2) ^ k := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (↑(c0 i) * (x ^ 2) ^ i * ∑ j ∈ Finset.range (d1 + 1), ↑(c1 j) * (y ^ 2) ^ j) *
        (∑ k ∈ Finset.range (d2 + 1), ↑(c2 k) * (z ^ 2) ^ k) =
        (∑ j ∈ Finset.range (d1 + 1), ↑(c0 i) * (x ^ 2) ^ i * (↑(c1 j) * (y ^ 2) ^ j)) *
        (∑ k ∈ Finset.range (d2 + 1), ↑(c2 k) * (z ^ 2) ^ k) := by congr 1; rw [Finset.mul_sum]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (show d0 + 1 ≤ D + 1 by omega))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_subset (Finset.range_mono (show d1 + 1 ≤ D + 1 - i by omega))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.sum_subset (Finset.range_mono (show d2 + 1 ≤ D + 1 - i - j by omega))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ d2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [c, hi', hj', hk']
      · intro k _ hnk
        have hgt : ¬ k ≤ d2 := fun h => hnk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [c, hgt]
    · intro j _ hnj
      have hgt : ¬ j ≤ d1 := fun h => hnj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      refine Finset.sum_eq_zero fun k _ => by simp [c, hgt]
  · intro i _ hni
    have hgt : ¬ i ≤ d0 := fun h => hni (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [c, hgt]


lemma IsEvenIntPolyL1.mul_quad {D M : ℕ} (c1 c2 : ℤ) {f : ℝ → ℝ} (hf : IsEvenIntPolyL1 D M f) :
    IsEvenIntPolyL1 (D + 1) ((c1.natAbs + c2.natAbs) * M)
      (fun x => ((c1 : ℝ) * x ^ 2 + (c2 : ℝ)) * f x) := by
  rcases hf with ⟨g, hg, hfeq⟩
  have hlin : IsIntPolyL1 1 (c1.natAbs + c2.natAbs) (fun t => (c1 : ℝ) * t + (c2 : ℝ)) := by
    have h1 := IsIntPolyL1.var.smul c1
    have h2 := (IsIntPolyL1.const c2).mono (D2 := 1) (M2 := c2.natAbs) (Nat.zero_le 1) (le_refl _)
    simpa [mul_one] using h1.add h2
  have hmul := (hlin.mul hg).mono (D2 := D + 1) (M2 := (c1.natAbs + c2.natAbs) * M) (by omega) (le_refl _)
  exact ⟨_, hmul, fun x => by dsimp only; rw [hfeq x]⟩

lemma IsEvenPoly3.mono {D1 D2 : ℕ} (hD : D1 ≤ D2) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsEvenPoly3 D1 f) :
    IsEvenPoly3 D2 f := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun i j k => if i + j + k ≤ D1 then c i j k else 0, fun x y z => ?_⟩
  rw [hc x y z]
  unfold evalPoly3
  dsimp only
  refine (Finset.sum_congr rfl fun i hi => ?_).trans
    (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) fun i hi hni => ?_)
  · have hi' : i < D1 + 1 := Finset.mem_range.mp hi
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_)
    · have hj' : j < D1 + 1 - i := Finset.mem_range.mp hj
      refine (Finset.sum_congr rfl fun k hk => ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk => ?_)
      · have hk' : k < D1 + 1 - i - j := Finset.mem_range.mp hk
        have hle : i + j + k ≤ D1 := by omega
        simp [hle]
      · simp only [Finset.mem_range] at hk hnk
        have hgt : ¬ (i + j + k ≤ D1) := by omega
        simp [hgt]
    · simp only [Finset.mem_range] at hj hnj
      refine Finset.sum_eq_zero fun k _ => ?_
      have hgt : ¬ (i + j + k ≤ D1) := by omega
      simp [hgt]
  · simp only [Finset.mem_range] at hi hni
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    have hgt : ¬ (i + j + k ≤ D1) := by omega
    simp [hgt]

lemma IsEvenPoly3.mul_coord_sq {D : ℕ} {f : ℝ → ℝ → ℝ → ℝ} (hf : IsEvenPoly3 D f) :
    IsEvenPoly3 (D + 1) (fun x y z => x ^ 2 * f x y z) ∧
    IsEvenPoly3 (D + 1) (fun x y z => y ^ 2 * f x y z) ∧
    IsEvenPoly3 (D + 1) (fun x y z => z ^ 2 * f x y z) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i j k => if i = 0 then 0 else c (i - 1) j k, fun x y z => ?_⟩
    dsimp only; rw [hc x y z]; unfold evalPoly3; dsimp only; symm
    rw [Finset.sum_range_succ']
    have h0 : ∑ j ∈ Finset.range (D + 1 + 1 - 0), ∑ k ∈ Finset.range (D + 1 + 1 - 0 - j),
        (if (0 : ℕ) = 0 then (0 : ℝ) else c (0 - 1) j k) * (x ^ 2) ^ 0 * (y ^ 2) ^ j * (z ^ 2) ^ k = 0 := by
      simp
    rw [h0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have heq : D + 1 + 1 - (i + 1) = D + 1 - i := by omega
    rw [heq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ]; ring
  · refine ⟨fun i j k => if j = 0 then 0 else c i (j - 1) k, fun x y z => ?_⟩
    dsimp only; rw [hc x y z]; unfold evalPoly3; dsimp only; symm
    rw [Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), ∑ k ∈ Finset.range (D + 1 + 1 - (D + 1) - j),
        (if j = 0 then (0 : ℝ) else c (D + 1) (j - 1) k) * (x ^ 2) ^ (D + 1) * (y ^ 2) ^ j * (z ^ 2) ^ k = 0 := by
      have : D + 1 + 1 - (D + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mul_sum]
    have hsplit : D + 1 + 1 - i = (D + 1 - i) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range (D + 1 - i + 1 - 0),
        (if (0 : ℕ) = 0 then (0 : ℝ) else c i (0 - 1) k) * (x ^ 2) ^ i * (y ^ 2) ^ 0 * (z ^ 2) ^ k = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have heq2 : D + 1 - i + 1 - (j + 1) = D + 1 - i - j := by omega
    rw [heq2]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ]; ring
  · refine ⟨fun i j k => if k = 0 then 0 else c i j (k - 1), fun x y z => ?_⟩
    dsimp only; rw [hc x y z]; unfold evalPoly3; dsimp only; symm
    rw [Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), ∑ k ∈ Finset.range (D + 1 + 1 - (D + 1) - j),
        (if k = 0 then (0 : ℝ) else c (D + 1) j (k - 1)) * (x ^ 2) ^ (D + 1) * (y ^ 2) ^ j * (z ^ 2) ^ k = 0 := by
      have : D + 1 + 1 - (D + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mul_sum]
    have hsplit : D + 1 + 1 - i = (D + 1 - i) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]
    have hlastj : ∑ k ∈ Finset.range (D + 1 - i + 1 - (D + 1 - i)),
        (if k = 0 then (0 : ℝ) else c i (D + 1 - i) (k - 1)) * (x ^ 2) ^ i * (y ^ 2) ^ (D + 1 - i) * (z ^ 2) ^ k = 0 := by
      have : D + 1 - i + 1 - (D + 1 - i) = 1 := by omega
      rw [this]; simp
    rw [hlastj, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Finset.mul_sum]
    have hsplitk : D + 1 - i + 1 - j = (D + 1 - i - j) + 1 := by omega
    rw [hsplitk, Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

lemma IsEvenPoly3.mul_r2 {D : ℕ} (c1 c2 : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsEvenPoly3 D f) :
    IsEvenPoly3 (D + 1) (fun x y z => (c1 * (x ^ 2 + y ^ 2 + z ^ 2) + c2) * f x y z) := by
  have hm := hf.mul_coord_sq
  have h1 := ((hm.1.add hm.2.1).add hm.2.2).smul c1
  have h2 := (hf.mono (Nat.le_succ D)).smul c2
  rcases h1.add h2 with ⟨c, hc⟩
  exact ⟨c, fun x y z => by rw [← hc x y z]; ring⟩

end Octahedron
