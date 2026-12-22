/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact 3D Simplex Polynomial Interpolation (174-Point Identity Theorem)

Proves `poly3_eq_zero_of_eval_simplex` and `symm_even_poly3_eq_of_sorted_eval`:
any two `S₃`-symmetric polynomials of degree `≤ 15` in `(w₀², w₁², w₂²)` that agree on the
`174` sorted nonnegative integer points `(a, b, c)` (`a ≥ b ≥ c ≥ 0`, `a + b + c ≤ 15`) are
identically equal for all `(w₀, w₁, w₂) ∈ ℝ³`.
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-- 1D polynomial evaluation of degree `≤ D`. -/
def evalPoly1 (D : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (D + 1), c i * x ^ i

/-- 2D polynomial evaluation of total degree `≤ D`. -/
def evalPoly2 (D : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1 - i), c i j * x ^ i * y ^ j

/-- 3D polynomial evaluation of total degree `≤ D`. -/
def evalPoly3 (D : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (D + 1),
    ∑ j ∈ Finset.range (D + 1 - i),
      ∑ k ∈ Finset.range (D + 1 - i - j),
        c i j k * x ^ i * y ^ j * z ^ k

/-- Univariate interpolation: a degree `≤ D` polynomial vanishing at `D + 1` distinct points is identically 0. -/
theorem poly1_eq_zero_of_eval (D : ℕ) (c : ℕ → ℝ) (px : ℕ → ℝ) (hpx : Function.Injective px)
    (h0 : ∀ a ≤ D, evalPoly1 D c (px a) = 0) :
    ∀ x : ℝ, evalPoly1 D c x = 0 := by
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (D + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hPeval : ∀ x : ℝ, P.eval x = evalPoly1 D c x := by
    intro x
    change (Polynomial.evalRingHom x) P = _
    simp [P, evalPoly1, map_sum]
  have hdeg : P.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (Polynomial.C (c i) * Polynomial.X ^ i).natDegree
        ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + i := by simp
      _ = i := zero_add i
      _ ≤ D := hi'
  have hPzero : P = 0 := by
    by_contra hne
    let S : Finset ℝ := (Finset.range (D + 1)).image px
    have hcard : S.card = D + 1 := by
      rw [Finset.card_image_of_injective _ hpx, Finset.card_range]
    have hsub : S.val ⊆ P.roots := by
      intro r hr
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨a, ha, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hPeval]
      exact h0 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    have hle : S.card ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    have hroots : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro x
  rw [← hPeval x, hPzero, Polynomial.eval_zero]

/-- Algebraic factor lemma: `y^j - y0^j = (y - y0) * ∑_{m < j} y^m * y0^(j - 1 - m)`. -/
lemma pow_sub_pow_factor (y y0 : ℝ) : ∀ j : ℕ,
    y ^ j - y0 ^ j = (y - y0) * ∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - 1 - m)
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have ih := pow_sub_pow_factor y y0 j
    have hshift : (∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - m)) =
        y0 * ∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < j := Finset.mem_range.mp hm
      have hexp : j - m = (j - 1 - m) + 1 := by omega
      rw [hexp, pow_succ]; ring
    calc y ^ (j + 1) - y0 ^ (j + 1)
        = (y - y0) * y ^ j + y0 * (y ^ j - y0 ^ j) := by ring
      _ = (y - y0) * y ^ j + y0 * ((y - y0) * ∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - 1 - m)) := by rw [ih]
      _ = (y - y0) * (y0 * ∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - 1 - m) + y ^ j) := by ring
      _ = (y - y0) * (∑ m ∈ Finset.range j, y ^ m * y0 ^ (j - m) + y ^ j) := by rw [hshift]

/-- 2D simplex interpolation by induction on degree `D`. -/
theorem poly2_eq_zero_of_eval_simplex : ∀ (D : ℕ) (c : ℕ → ℕ → ℝ) (px py : ℕ → ℝ),
    Function.Injective px → Function.Injective py →
    (∀ a b : ℕ, a + b ≤ D → evalPoly2 D c (px a) (py b) = 0) →
    ∀ x y : ℝ, evalPoly2 D c x y = 0
  | 0, c, px, py, _, _, h0, x, y => by
    have h := h0 0 0 (by omega)
    simp only [evalPoly2, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      pow_zero, mul_one] at h ⊢
    exact h
  | D + 1, c, px, py, hpx, hpy, h0, x, y => by
    let y0 : ℝ := py 0
    -- Step 1: f(x, y0) = 0 for all x (1D interpolation of degree D+1!)
    have hf_y0 : ∀ u : ℝ, evalPoly2 (D + 1) c u y0 = 0 := by
      let c1 : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (D + 2 - i), c i j * y0 ^ j
      have heq1 : ∀ u : ℝ, evalPoly2 (D + 1) c u y0 = evalPoly1 (D + 1) c1 u := by
        intro u
        simp only [evalPoly2, evalPoly1, c1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      intro u
      rw [heq1 u]
      exact poly1_eq_zero_of_eval (D + 1) c1 px hpx (fun a ha => by rw [← heq1]; exact h0 a 0 (by omega)) u
    -- Step 2: Factor out (y - y0) leaving a degree ≤ D polynomial q(x, y)!
    let q : ℕ → ℕ → ℝ := fun i m =>
      ∑ j ∈ Finset.range (D + 2 - i), if m < j then c i j * y0 ^ (j - 1 - m) else 0
    have hfactor : ∀ u v : ℝ, evalPoly2 (D + 1) c u v = (v - y0) * evalPoly2 D q u v := by
      intro u v
      have hsub : evalPoly2 (D + 1) c u v = evalPoly2 (D + 1) c u v - evalPoly2 (D + 1) c u y0 := by
        rw [hf_y0 u, sub_zero]
      rw [hsub]
      simp only [evalPoly2]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      -- Note: outer sum for D+1 has one extra term i = D+1 where j=0 (v^0 - y0^0 = 0)!
      rw [Finset.sum_range_succ]
      have htop : (∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), c (D + 1) j * u ^ (D + 1) * v ^ j) -
          (∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), c (D + 1) j * u ^ (D + 1) * y0 ^ j) = 0 := by
        have h1 : D + 1 + 1 - (D + 1) = 1 := by omega
        rw [h1]; simp
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_sub_distrib]
      have hinner :
          (∑ j ∈ Finset.range (D + 1 + 1 - i), (c i j * u ^ i * v ^ j - c i j * u ^ i * y0 ^ j)) =
          (v - y0) * ∑ j ∈ Finset.range (D + 1 + 1 - i),
            ∑ m ∈ Finset.range j, c i j * u ^ i * (v ^ m * y0 ^ (j - 1 - m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hp := pow_sub_pow_factor v y0 j
        calc c i j * u ^ i * v ^ j - c i j * u ^ i * y0 ^ j
            = c i j * u ^ i * (v ^ j - y0 ^ j) := by ring
          _ = c i j * u ^ i * ((v - y0) * ∑ m ∈ Finset.range j, v ^ m * y0 ^ (j - 1 - m)) := by rw [hp]
          _ = (v - y0) * (c i j * u ^ i * ∑ m ∈ Finset.range j, v ^ m * y0 ^ (j - 1 - m)) := by ring
          _ = (v - y0) * ∑ m ∈ Finset.range j, c i j * u ^ i * (v ^ m * y0 ^ (j - 1 - m)) := by
              rw [Finset.mul_sum]
      rw [hinner]
      congr 1
      -- Swap sums over j < D + 2 - i and m < j (so m < D + 1 - i)!
      have hswap :
          (∑ j ∈ Finset.range (D + 1 + 1 - i), ∑ m ∈ Finset.range j, c i j * u ^ i * (v ^ m * y0 ^ (j - 1 - m))) =
          ∑ j ∈ Finset.range (D + 1 + 1 - i), ∑ m ∈ Finset.range (D + 1 - i),
            if m < j then c i j * y0 ^ (j - 1 - m) * u ^ i * v ^ m else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < D + 1 + 1 - i := Finset.mem_range.mp hj
        have hsub_r : Finset.range j = (Finset.range (D + 1 - i)).filter (· < j) := by
          ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hsub_r, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [q]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    -- Step 3: Apply IH to q on (px, fun b => py (b + 1))!
    have hq0 : ∀ a b : ℕ, a + b ≤ D → evalPoly2 D q (px a) (py (b + 1)) = 0 := by
      intro a b hab
      have hval := h0 a (b + 1) (by omega)
      rw [hfactor] at hval
      have hne : py (b + 1) - y0 ≠ 0 := by
        intro heq
        have : py (b + 1) = py 0 := sub_eq_zero.mp heq
        have := hpy this
        omega
      exact (mul_eq_zero.mp hval).resolve_left hne
    have hpy' : Function.Injective (fun b : ℕ => py (b + 1)) :=
      fun _ _ h => Nat.succ.inj (hpy h)
    have hq_all := poly2_eq_zero_of_eval_simplex D q px (fun b => py (b + 1)) hpx hpy' hq0 x y
    rw [hfactor x y, hq_all, mul_zero]

/-- 3D simplex interpolation by induction on degree `D`. -/
theorem poly3_eq_zero_of_eval_simplex : ∀ (D : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (px py pz : ℕ → ℝ),
    Function.Injective px → Function.Injective py → Function.Injective pz →
    (∀ a b k : ℕ, a + b + k ≤ D → evalPoly3 D c (px a) (py b) (pz k) = 0) →
    ∀ x y z : ℝ, evalPoly3 D c x y z = 0
  | 0, c, px, py, pz, _, _, _, h0, x, y, z => by
    have h := h0 0 0 0 (by omega)
    simp only [evalPoly3, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      pow_zero, mul_one] at h ⊢
    exact h
  | D + 1, c, px, py, pz, hpx, hpy, hpz, h0, x, y, z => by
    let z0 : ℝ := pz 0
    -- Step 1: f(x, y, z0) = 0 for all x, y (2D interpolation of degree D+1!)
    have hf_z0 : ∀ u v : ℝ, evalPoly3 (D + 1) c u v z0 = 0 := by
      let c2 : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ Finset.range (D + 2 - i - j), c i j k * z0 ^ k
      have heq2 : ∀ u v : ℝ, evalPoly3 (D + 1) c u v z0 = evalPoly2 (D + 1) c2 u v := by
        intro u v
        simp only [evalPoly3, evalPoly2, c2]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      intro u v
      rw [heq2 u v]
      exact poly2_eq_zero_of_eval_simplex (D + 1) c2 px py hpx hpy
        (fun a b hab => by rw [← heq2]; exact h0 a b 0 (by omega)) u v
    -- Step 2: Factor out (z - z0) leaving a degree ≤ D polynomial q(x, y, z)!
    let q : ℕ → ℕ → ℕ → ℝ := fun i j m =>
      ∑ k ∈ Finset.range (D + 2 - i - j), if m < k then c i j k * z0 ^ (k - 1 - m) else 0
    have hfactor : ∀ u v w : ℝ, evalPoly3 (D + 1) c u v w = (w - z0) * evalPoly3 D q u v w := by
      intro u v w
      have hsub : evalPoly3 (D + 1) c u v w = evalPoly3 (D + 1) c u v w - evalPoly3 (D + 1) c u v z0 := by
        rw [hf_z0 u v, sub_zero]
      rw [hsub]
      simp only [evalPoly3]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_range_succ]
      have htop_i :
          (∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), ∑ k ∈ Finset.range (D + 1 + 1 - (D + 1) - j),
            c (D + 1) j k * u ^ (D + 1) * v ^ j * w ^ k) -
          (∑ j ∈ Finset.range (D + 1 + 1 - (D + 1)), ∑ k ∈ Finset.range (D + 1 + 1 - (D + 1) - j),
            c (D + 1) j k * u ^ (D + 1) * v ^ j * z0 ^ k) = 0 := by
        have h1 : D + 1 + 1 - (D + 1) = 1 := by omega
        rw [h1]; simp
      rw [htop_i, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hlen_j : D + 1 + 1 - i = (D + 1 - i) + 1 := by omega
      rw [hlen_j, Finset.sum_range_succ]
      have htop_j :
          (∑ k ∈ Finset.range (D + 1 - i + 1 - (D + 1 - i)),
            c i (D + 1 - i) k * u ^ i * v ^ (D + 1 - i) * w ^ k) -
          (∑ k ∈ Finset.range (D + 1 - i + 1 - (D + 1 - i)),
            c i (D + 1 - i) k * u ^ i * v ^ (D + 1 - i) * z0 ^ k) = 0 := by
        have h1 : D + 1 - i + 1 - (D + 1 - i) = 1 := by omega
        rw [h1]; simp
      rw [htop_j, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < D + 1 - i := Finset.mem_range.mp hj
      rw [← Finset.sum_sub_distrib]
      have hinner :
          (∑ k ∈ Finset.range (D + 1 - i + 1 - j),
            (c i j k * u ^ i * v ^ j * w ^ k - c i j k * u ^ i * v ^ j * z0 ^ k)) =
          (w - z0) * ∑ k ∈ Finset.range (D + 1 - i + 1 - j),
            ∑ m ∈ Finset.range k, c i j k * u ^ i * v ^ j * (w ^ m * z0 ^ (k - 1 - m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hp := pow_sub_pow_factor w z0 k
        calc c i j k * u ^ i * v ^ j * w ^ k - c i j k * u ^ i * v ^ j * z0 ^ k
            = c i j k * u ^ i * v ^ j * (w ^ k - z0 ^ k) := by ring
          _ = c i j k * u ^ i * v ^ j * ((w - z0) * ∑ m ∈ Finset.range k, w ^ m * z0 ^ (k - 1 - m)) := by rw [hp]
          _ = (w - z0) * (c i j k * u ^ i * v ^ j * ∑ m ∈ Finset.range k, w ^ m * z0 ^ (k - 1 - m)) := by ring
          _ = (w - z0) * ∑ m ∈ Finset.range k, c i j k * u ^ i * v ^ j * (w ^ m * z0 ^ (k - 1 - m)) := by
              rw [Finset.mul_sum]
      rw [hinner]
      congr 1
      have hswap :
          (∑ k ∈ Finset.range (D + 1 - i + 1 - j),
            ∑ m ∈ Finset.range k, c i j k * u ^ i * v ^ j * (w ^ m * z0 ^ (k - 1 - m))) =
          ∑ k ∈ Finset.range (D + 1 + 1 - i - j), ∑ m ∈ Finset.range (D + 1 - i - j),
            if m < k then c i j k * z0 ^ (k - 1 - m) * u ^ i * v ^ j * w ^ m else 0 := by
        refine Finset.sum_congr (by congr 1; omega) fun k hk => ?_
        have hk' : k < D + 1 + 1 - i - j := Finset.mem_range.mp hk
        have hsub_r : Finset.range k = (Finset.range (D + 1 - i - j)).filter (· < k) := by
          ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hsub_r, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [q]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    -- Step 3: Apply IH to q on (px, py, fun k => pz (k + 1))!
    have hq0 : ∀ a b k : ℕ, a + b + k ≤ D → evalPoly3 D q (px a) (py b) (pz (k + 1)) = 0 := by
      intro a b k habk
      have hval := h0 a b (k + 1) (by omega)
      rw [hfactor] at hval
      have hne : pz (k + 1) - z0 ≠ 0 := by
        intro heq
        have : pz (k + 1) = pz 0 := sub_eq_zero.mp heq
        have := hpz this
        omega
      exact (mul_eq_zero.mp hval).resolve_left hne
    have hpz' : Function.Injective (fun k : ℕ => pz (k + 1)) :=
      fun _ _ h => Nat.succ.inj (hpz h)
    have hq_all := poly3_eq_zero_of_eval_simplex D q px py (fun k => pz (k + 1)) hpx hpy hpz' hq0 x y z
    rw [hfactor x y z, hq_all, mul_zero]

/-- `S₃`-symmetric degree-`≤ D` even polynomial equality from sorted nonnegative integer points! -/
theorem symm_even_poly3_eq_of_sorted_eval (D : ℕ)
    (F G : ℝ → ℝ → ℝ → ℝ)
    (hF_poly : ∃ cF, ∀ w0 w1 w2 : ℝ, F w0 w1 w2 = evalPoly3 D cF (w0 ^ 2) (w1 ^ 2) (w2 ^ 2))
    (hG_poly : ∃ cG, ∀ w0 w1 w2 : ℝ, G w0 w1 w2 = evalPoly3 D cG (w0 ^ 2) (w1 ^ 2) (w2 ^ 2))
    (hF_swap01 : ∀ x y z, F y x z = F x y z)
    (hF_swap12 : ∀ x y z, F x z y = F x y z)
    (hG_swap01 : ∀ x y z, G y x z = G x y z)
    (hG_swap12 : ∀ x y z, G x z y = G x y z)
    (heval : ∀ a b c : ℕ, c ≤ b → b ≤ a → a + b + c ≤ D → F a b c = G a b c) :
    ∀ w0 w1 w2 : ℝ, F w0 w1 w2 = G w0 w1 w2 := by
  rcases hF_poly with ⟨cF, hcF⟩
  rcases hG_poly with ⟨cG, hcG⟩
  let cDiff : ℕ → ℕ → ℕ → ℝ := fun i j k => cF i j k - cG i j k
  have hdiff_eq : ∀ x y z : ℝ, evalPoly3 D cDiff x y z = evalPoly3 D cF x y z - evalPoly3 D cG x y z := by
    intro x y z
    simp only [evalPoly3, cDiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsq_inj : Function.Injective (fun n : ℕ => ((n : ℝ) ^ 2)) := by
    intro a b h
    have hnn_a : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hnn_b : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hab : (a : ℝ) = (b : ℝ) := by nlinarith
    exact Nat.cast_injective hab
  have hF_perm : ∀ a b c : ℕ, a + b + c ≤ D → F a b c = G a b c := by
    intro a b c habc
    -- Sort (a, b, c) using the 2 adjacent swaps!
    by_cases h1 : b ≤ a
    · by_cases h2 : c ≤ b
      · exact heval a b c h2 h1 habc
      · by_cases h3 : c ≤ a
        · rw [← hF_swap12 a b c, ← hG_swap12 a b c]
          exact heval a c b (by omega) h3 (by omega)
        · rw [← hF_swap12 a b c, ← hG_swap12 a b c, ← hF_swap01 a c b, ← hG_swap01 a c b]
          exact heval c a b h1 (by omega) (by omega)
    · by_cases h2 : c ≤ a
      · rw [← hF_swap01 a b c, ← hG_swap01 a b c]
        exact heval b a c h2 (by omega) (by omega)
      · by_cases h3 : c ≤ b
        · rw [← hF_swap01 a b c, ← hG_swap01 a b c, ← hF_swap12 b a c, ← hG_swap12 b a c]
          exact heval b c a (by omega) h3 (by omega)
        · rw [← hF_swap01 a b c, ← hG_swap01 a b c, ← hF_swap12 b a c, ← hG_swap12 b a c,
              ← hF_swap01 b c a, ← hG_swap01 b c a]
          exact heval c b a (by omega) (by omega) (by omega)
  have hzero := poly3_eq_zero_of_eval_simplex D cDiff
    (fun n : ℕ => (n : ℝ) ^ 2) (fun n : ℕ => (n : ℝ) ^ 2) (fun n : ℕ => (n : ℝ) ^ 2)
    hsq_inj hsq_inj hsq_inj
    (fun a b k habk => by
      rw [hdiff_eq, ← hcF, ← hcG, hF_perm a b k habk, sub_self])
  intro w0 w1 w2
  have hz := hzero (w0 ^ 2) (w1 ^ 2) (w2 ^ 2)
  rw [hdiff_eq, ← hcF, ← hcG] at hz
  linarith

end Octahedron
