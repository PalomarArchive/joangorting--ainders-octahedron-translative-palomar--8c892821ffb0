/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Octahedron.Defs
public import Octahedron.CohnElkies

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Geometry of the Regular Octahedron `Oct`

Proves:
1. Exact H-representation: `Oct = { x : E | |x 0| + |x 1| + |x 2| ≤ 1 }`.
2. Difference-body separation (`oct_diff_exterior`): if `(a + ·) '' interior Oct` and
   `(b + ·) '' interior Oct` are disjoint, then `2 ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2|`.
3. Volume upper bound (`volume_Oct_le`): `volume Oct ≤ ENNReal.ofReal (4 / 3)`.
4. Coordinate bound (`mem_Oct_abs_le_one`): every `x ∈ Oct` satisfies `∀ i, |x i| ≤ 1`.
-/

@[expose] public section

namespace Octahedron

open MeasureTheory Filter
open scoped ENNReal Pointwise BigOperators

/-- Closed H-representation of the regular octahedron `Oct`: `|x₀| + |x₁| + |x₂| ≤ 1`. -/
def HPoly : Set E :=
  { x : E | |x 0| + |x 1| + |x 2| ≤ 1 }

/-- Strict open H-representation of `Oct`: `|x₀| + |x₁| + |x₂| < 1`. -/
def strictHPoly : Set E :=
  { x : E | |x 0| + |x 1| + |x 2| < 1 }

private lemma convex_HPoly : Convex ℝ HPoly := by
  intro x hx y hy a b ha hb hab
  simp only [HPoly, Set.mem_ofPred_eq] at hx hy ⊢
  have hcoord : ∀ i : Fin 3, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    intro i
    change |a * x i + b * y i| ≤ a * |x i| + b * |y i|
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  nlinarith

private lemma verts_subset_HPoly :
    ({ !₂[(1 : ℝ), 0, 0], !₂[-1, 0, 0],
       !₂[0, 1, 0], !₂[0, -1, 0],
       !₂[0, 0, 1], !₂[0, 0, -1] } : Set E) ⊆ HPoly := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [HPoly]

lemma Oct_subset_HPoly : Oct ⊆ HPoly :=
  convexHull_min verts_subset_HPoly convex_HPoly

lemma mem_Oct_abs_le_one {x : E} (hx : x ∈ Oct) (i : Fin 3) : |x i| ≤ 1 := by
  have h := Oct_subset_HPoly hx
  simp only [HPoly, Set.mem_ofPred_eq] at h
  have h0 : 0 ≤ |x 0| := abs_nonneg _
  have h1 : 0 ≤ |x 1| := abs_nonneg _
  have h2 : 0 ≤ |x 2| := abs_nonneg _
  fin_cases i <;> dsimp <;> linarith

private lemma mem_Oct_of_vert {v : E}
    (hv : v ∈ ({ !₂[(1 : ℝ), 0, 0], !₂[-1, 0, 0],
                 !₂[0, 1, 0], !₂[0, -1, 0],
                 !₂[0, 0, 1], !₂[0, 0, -1] } : Set E)) :
    v ∈ Oct :=
  subset_convexHull ℝ _ hv

private lemma convex_comb5 {v0 v1 v2 v3 v4 : E}
    (hv0 : v0 ∈ Oct) (hv1 : v1 ∈ Oct) (hv2 : v2 ∈ Oct) (hv3 : v3 ∈ Oct) (hv4 : v4 ∈ Oct)
    {w0 w1 w2 w3 w4 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hsum : w0 + w1 + w2 + w3 + w4 = 1) :
    w0 • v0 + w1 • v1 + w2 • v2 + w3 • v3 + w4 • v4 ∈ Oct := by
  have hconv : Convex ℝ Oct := convex_convexHull ℝ _
  let w : Fin 5 → ℝ := ![w0, w1, w2, w3, w4]
  let z : Fin 5 → E := ![v0, v1, v2, v3, v4]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ w i := by
    intro i _; fin_cases i <;> assumption
  have hws : ∑ i ∈ (Finset.univ : Finset (Fin 5)), w i = 1 := by
    simp [Fin.sum_univ_five, w]; linarith
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 5)), z i ∈ Oct := by
    intro i _; fin_cases i <;> assumption
  have hmem := hconv.sum_mem hw hws hz
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 5)), w i • z i =
      w0 • v0 + w1 • v1 + w2 • v2 + w3 • v3 + w4 • v4 := by
    simp [Fin.sum_univ_five, w, z]
  rwa [heq] at hmem

lemma HPoly_subset_Oct : HPoly ⊆ Oct := by
  intro x hx
  simp only [HPoly, Set.mem_ofPred_eq] at hx
  let v0 : E := if 0 ≤ x 0 then !₂[(1 : ℝ), 0, 0] else !₂[-1, 0, 0]
  let v1 : E := if 0 ≤ x 1 then !₂[(0 : ℝ), 1, 0] else !₂[0, -1, 0]
  let v2 : E := if 0 ≤ x 2 then !₂[(0 : ℝ), 0, 1] else !₂[0, 0, -1]
  let v3 : E := !₂[(1 : ℝ), 0, 0]
  let v4 : E := !₂[(-1 : ℝ), 0, 0]
  have hv0 : v0 ∈ Oct := by
    dsimp [v0]; split_ifs <;> apply mem_Oct_of_vert <;> simp
  have hv1 : v1 ∈ Oct := by
    dsimp [v1]; split_ifs <;> apply mem_Oct_of_vert <;> simp
  have hv2 : v2 ∈ Oct := by
    dsimp [v2]; split_ifs <;> apply mem_Oct_of_vert <;> simp
  have hv3 : v3 ∈ Oct := mem_Oct_of_vert (by simp [v3])
  have hv4 : v4 ∈ Oct := mem_Oct_of_vert (by simp [v4])
  let s : ℝ := |x 0| + |x 1| + |x 2|
  let w3 : ℝ := (1 - s) / 2
  have hw3 : 0 ≤ w3 := by dsimp [w3, s]; linarith
  have hsum : |x 0| + |x 1| + |x 2| + w3 + w3 = 1 := by dsimp [w3, s]; ring
  have hmem := convex_comb5 hv0 hv1 hv2 hv3 hv4
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hw3 hw3 hsum
  have hcomb : |x 0| • v0 + |x 1| • v1 + |x 2| • v2 + w3 • v3 + w3 • v4 = x := by
    ext i
    fin_cases i
    · change |x 0| * v0 0 + |x 1| * v1 0 + |x 2| * v2 0 + w3 * v3 0 + w3 * v4 0 = x 0
      have hv10 : v1 0 = 0 := by dsimp [v1]; split_ifs <;> simp
      have hv20 : v2 0 = 0 := by dsimp [v2]; split_ifs <;> simp
      have hv30 : v3 0 = 1 := by simp [v3]
      have hv40 : v4 0 = -1 := by simp [v4]
      rw [hv10, hv20, hv30, hv40]
      dsimp [v0]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · push Not at h0; simp [abs_of_neg h0]
    · change |x 0| * v0 1 + |x 1| * v1 1 + |x 2| * v2 1 + w3 * v3 1 + w3 * v4 1 = x 1
      have hv01 : v0 1 = 0 := by dsimp [v0]; split_ifs <;> simp
      have hv21 : v2 1 = 0 := by dsimp [v2]; split_ifs <;> simp
      have hv31 : v3 1 = 0 := by simp [v3]
      have hv41 : v4 1 = 0 := by simp [v4]
      rw [hv01, hv21, hv31, hv41]
      dsimp [v1]
      split_ifs with h1
      · simp [abs_of_nonneg h1]
      · push Not at h1; simp [abs_of_neg h1]
    · change |x 0| * v0 2 + |x 1| * v1 2 + |x 2| * v2 2 + w3 * v3 2 + w3 * v4 2 = x 2
      have hv02 : v0 2 = 0 := by dsimp [v0]; split_ifs <;> simp
      have hv12 : v1 2 = 0 := by dsimp [v1]; split_ifs <;> simp
      have hv32 : v3 2 = 0 := by simp [v3]
      have hv42 : v4 2 = 0 := by simp [v4]
      rw [hv02, hv12, hv32, hv42]
      dsimp [v2]
      split_ifs with h2
      · simp [abs_of_nonneg h2]
      · push Not at h2; simp [abs_of_neg h2]
  rwa [hcomb] at hmem

lemma Oct_eq_HPoly : Oct = HPoly :=
  Set.Subset.antisymm Oct_subset_HPoly HPoly_subset_Oct

lemma isOpen_strictHPoly : IsOpen strictHPoly := by
  have hc : ∀ i : Fin 3, Continuous (fun x : E => |x i|) := fun i =>
    continuous_abs.comp ((EuclideanSpace.proj i).continuous)
  have hsum : Continuous (fun x : E => |x 0| + |x 1| + |x 2|) :=
    ((hc 0).add (hc 1)).add (hc 2)
  exact isOpen_lt hsum continuous_const

lemma strictHPoly_subset_interior_Oct : strictHPoly ⊆ interior Oct := by
  refine interior_maximal ?_ isOpen_strictHPoly
  rw [Oct_eq_HPoly]
  intro x hx
  simp only [strictHPoly, HPoly, Set.mem_ofPred_eq] at hx ⊢
  linarith

/-- Difference-body separation for disjoint open octahedron translates:
    if `(a + ·) '' interior Oct` and `(b + ·) '' interior Oct` are disjoint,
    then `2 ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2|`. -/
lemma oct_diff_exterior {a b : E}
    (hdisj : Disjoint ((a + ·) '' interior Oct) ((b + ·) '' interior Oct)) :
    2 ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2| := by
  by_contra hlt
  push Not at hlt
  let u : E := (1 / 2 : ℝ) • (b - a)
  let v : E := (1 / 2 : ℝ) • (a - b)
  have hu : u ∈ strictHPoly := by
    simp only [strictHPoly, Set.mem_ofPred_eq]
    have hci : ∀ i : Fin 3, |u i| = (1 / 2 : ℝ) * |a i - b i| := by
      intro i
      change |(1 / 2 : ℝ) * (b i - a i)| = (1 / 2 : ℝ) * |a i - b i|
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
    rw [hci 0, hci 1, hci 2]
    linarith
  have hv : v ∈ strictHPoly := by
    simp only [strictHPoly, Set.mem_ofPred_eq]
    have hci : ∀ i : Fin 3, |v i| = (1 / 2 : ℝ) * |a i - b i| := by
      intro i
      change |(1 / 2 : ℝ) * (a i - b i)| = (1 / 2 : ℝ) * |a i - b i|
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hci 0, hci 1, hci 2]
    linarith
  have hmeet : a + u = b + v := by
    ext i
    change a i + (1 / 2 : ℝ) * (b i - a i) = b i + (1 / 2 : ℝ) * (a i - b i)
    ring
  have hmemA : a + u ∈ (a + ·) '' interior Oct := ⟨u, strictHPoly_subset_interior_Oct hu, rfl⟩
  have hmemB : a + u ∈ (b + ·) '' interior Oct := ⟨v, strictHPoly_subset_interior_Oct hv, hmeet.symm⟩
  exact Set.disjoint_left.mp hdisj hmemA hmemB

/-- Volume of the closed unit simplex `{p ∈ [0,1]^3 | p.1 + p.2.1 + p.2.2 ≤ 1}` is `1 / 6`. -/
lemma volume_stdSimplexClosed :
    volume ({p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}) =
      ENNReal.ofReal (1 / 6) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}
  have hS_closed : IsClosed S := by
    have heq : S = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.1} ∩ ({p | 0 ≤ p.2.2} ∩ {p | p.1 + p.2.1 + p.2.2 ≤ 1})) := by
      ext p; simp [S]
    rw [heq]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
          (isClosed_le (by fun_prop) continuous_const)))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hvol : volume S = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z) := by
    rw [← lintegral_indicator_one hS_meas]
    change ∫⁻ p : ℝ × (ℝ × ℝ), S.indicator (fun _ => 1) p ∂(volume.prod (volume.prod volume)) = _
    rw [lintegral_prod _ (measurable_const.indicator hS_meas).aemeasurable]
    congr 1; ext x
    have hm : Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) :=
      (measurable_const.indicator hS_meas).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) hm.aemeasurable
  rw [hvol]
  have hz : ∀ x y : ℝ,
      (∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
      if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ENNReal.ofReal (1 - x - y) else 0 := by
    intro x y
    split_ifs with hxy
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
          (Set.Icc (0 : ℝ) (1 - x - y)).indicator (fun _ => 1) := by
        ext z
        by_cases hz : z ∈ Set.Icc (0 : ℝ) (1 - x - y)
        · have hmem : (x, y, z) ∈ S := ⟨hxy.1, hxy.2.1, hz.1, by linarith [hz.2]⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
        · have hnmem : (x, y, z) ∉ S := fun hm => hz ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩
          simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hz]
      rw [heq]
      change ∫⁻ z : ℝ, (Set.Icc (0 : ℝ) (1 - x - y)).indicator 1 z = _
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero]
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) = 0 := by
        ext z
        have hnmem : (x, y, z) ∉ S := fun hm => hxy ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hm.2.2.2]⟩
        simp [Set.indicator_of_notMem hnmem]
      rw [heq]; exact lintegral_zero
  simp_rw [hz]
  have hy : ∀ x : ℝ,
      (∫⁻ y : ℝ, if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ENNReal.ofReal (1 - x - y) else 0) =
      if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0 := by
    intro x
    split_ifs with hx
    · have heq : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ENNReal.ofReal (1 - x - y) else 0) =
          (Set.Icc (0 : ℝ) (1 - x)).indicator (fun y => ENNReal.ofReal (1 - x - y)) := by
        ext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
        · simp [Set.indicator_of_mem hy, hx.1, hy.1, show x + y ≤ 1 by linarith [hy.2]]
        · have hnot : ¬ (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) := fun h => hy ⟨h.2.1, by linarith⟩
          simp [Set.indicator_of_notMem hy, hnot]
      rw [heq, lintegral_indicator measurableSet_Icc]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hx.2])]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - x),
            HasDerivAt (fun y => -((1 - x - y) ^ 2 / 2)) (1 - x - t) t := by
          intro t _
          have h1 : HasDerivAt (fun y : ℝ => 1 - x - y) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 - x)
          have h2 := ((h1.pow 2).div_const 2).neg
          refine h2.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        ring
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; show (0 : ℝ) ≤ 1 - x - y; linarith [hy.2]
    · have heq : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ENNReal.ofReal (1 - x - y) else 0) = 0 := by
        ext y
        have hnot : ¬ (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) := fun h => hx ⟨h.1, by linarith⟩
        simp [hnot]
      rw [heq]; exact lintegral_zero
  simp_rw [hy]
  have heq : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((1 - x) ^ 2 / 2)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx.1, hx.2]
    · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := fun h => hx h
      simp [hnot]
  rw [heq, lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => -((1 - x) ^ 3 / 6)) ((1 - t) ^ 2 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := ((h1.pow 3).div_const 6).neg
      refine h2.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _; show (0 : ℝ) ≤ (1 - x) ^ 2 / 2; positivity

/-- Volume upper bound for the regular octahedron: `volume Oct ≤ 4 / 3`. -/
lemma volume_Oct_le : volume Oct ≤ ENNReal.ofReal (4 / 3) := by
  let toProd : E → ℝ × ℝ × ℝ := fun x => (x 0, x 1, x 2)
  have hmp_toProd : MeasurePreserving toProd volume volume := by
    have hmp_toFin : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have hmp_finToProd : MeasurePreserving (fun f : Fin 3 → ℝ => (f 0, f 1, f 2)) volume volume := by
      have mp1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
      have mp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
      have mp3 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have mp23 : MeasurePreserving (fun g : Fin 2 → ℝ => (g 0, g 1)) volume (volume.prod volume) := by
        have := (MeasurePreserving.id (volume : Measure ℝ)).prod mp3
        have hcomp := this.comp mp2
        exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
      have hcomp := ((MeasurePreserving.id (volume : Measure ℝ)).prod mp23).comp mp1
      exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
    exact hmp_finToProd.comp hmp_toFin
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let octant : Bool × Bool × Bool → Set (ℝ × ℝ × ℝ) := fun b =>
    { p | 0 ≤ sgn b.1 * p.1 ∧ 0 ≤ sgn b.2.1 * p.2.1 ∧ 0 ≤ sgn b.2.2 * p.2.2 ∧
          sgn b.1 * p.1 + sgn b.2.1 * p.2.1 + sgn b.2.2 * p.2.2 ≤ 1 }
  let Cstd : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}
  have hmp_1d : ∀ b : Bool, MeasurePreserving (fun t : ℝ => sgn b * t) volume volume := by
    intro b
    cases b
    · refine (Measure.measurePreserving_neg volume).congr (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      simp [sgn]
    · refine (MeasurePreserving.id volume).congr (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      simp [sgn]
  have hvol_octant : ∀ b : Bool × Bool × Bool, volume (octant b) ≤ ENNReal.ofReal (1 / 6) := by
    intro b
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (sgn b.1 * p.1, sgn b.2.1 * p.2.1, sgn b.2.2 * p.2.2)
    have hmpφ : MeasurePreserving φ volume volume :=
      (hmp_1d b.1).prod ((hmp_1d b.2.1).prod (hmp_1d b.2.2))
    have hpre : φ ⁻¹' Cstd = octant b := by
      ext p; simp [φ, Cstd, octant]
    have hC_closed : IsClosed Cstd := by
      have heq : Cstd = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.1} ∩ ({p | 0 ≤ p.2.2} ∩ {p | p.1 + p.2.1 + p.2.2 ≤ 1})) := by ext p; simp [Cstd]
      rw [heq]
      exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter (isClosed_le (by fun_prop) continuous_const)))
    rw [← hpre, hmpφ.measure_preimage hC_closed.measurableSet.nullMeasurableSet]
    exact le_of_eq volume_stdSimplexClosed
  have hsub : Oct ⊆ toProd ⁻¹' (⋃ b : Bool × Bool × Bool, octant b) := by
    intro x hx
    have h := Oct_subset_HPoly hx
    simp only [HPoly, Set.mem_ofPred_eq] at h
    simp only [Set.mem_preimage, Set.mem_iUnion, toProd, octant, Set.mem_ofPred_eq]
    refine ⟨(decide (0 ≤ x 0), decide (0 ≤ x 1), decide (0 ≤ x 2)), ?_⟩
    have hs : ∀ t : ℝ, sgn (decide (0 ≤ t)) * t = |t| := by
      intro t
      by_cases ht : 0 ≤ t
      · simp [sgn, ht, abs_of_nonneg ht]
      · push Not at ht; simp [sgn, ht.not_ge, abs_of_neg ht]
    rw [hs (x 0), hs (x 1), hs (x 2)]
    exact ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, h⟩
  have hU_meas : MeasurableSet (⋃ b : Bool × Bool × Bool, octant b) := by
    refine MeasurableSet.iUnion fun b => ?_
    have heq : octant b = {p : ℝ × ℝ × ℝ | 0 ≤ sgn b.1 * p.1} ∩ ({p | 0 ≤ sgn b.2.1 * p.2.1} ∩ ({p | 0 ≤ sgn b.2.2 * p.2.2} ∩ {p | sgn b.1 * p.1 + sgn b.2.1 * p.2.1 + sgn b.2.2 * p.2.2 ≤ 1})) := by ext p; simp [octant]
    rw [heq]
    exact ((isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)))).measurableSet
  calc volume Oct
      ≤ volume (toProd ⁻¹' (⋃ b : Bool × Bool × Bool, octant b)) := measure_mono hsub
    _ = volume (⋃ b : Bool × Bool × Bool, octant b) :=
        hmp_toProd.measure_preimage hU_meas.nullMeasurableSet
    _ ≤ ∑' b : Bool × Bool × Bool, volume (octant b) := measure_iUnion_le octant
    _ = ∑ b : Bool × Bool × Bool, volume (octant b) := tsum_fintype _
    _ ≤ ∑ _b : Bool × Bool × Bool, ENNReal.ofReal (1 / 6) :=
        Finset.sum_le_sum fun b _ => hvol_octant b
    _ = ((8 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 6) := by simp
    _ = ENNReal.ofReal (4 / 3) := by
        rw [← ENNReal.ofReal_natCast 8, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; norm_num

end Octahedron
