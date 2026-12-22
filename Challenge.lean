/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Upper Bound `δ_T(Oct) ≤ 950481232 / 1000000000` on the 3D Translative Packing Density of the Regular Octahedron

Defines the regular octahedron `Oct ⊂ ℝ³` as the convex hull of the six vertices
`(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)` in `EuclideanSpace ℝ (Fin 3)` (all twelve edges having
Euclidean length `√2`), arbitrary translative packings `Packing X` (permitting boundary
contact and making no countability or measurability assumption on `X`), upper Lebesgue packing
density `upperDensity X` over Euclidean balls `Metric.ball 0 R`, and the supremum translative
packing density `deltaT`.

States the upper bound `deltaT ≤ 950481232 / 1000000000`, strictly improving the published
bound `0.972912750` of Dostert, Guzmán, de Oliveira Filho, and Vallentin (*Discrete Comput. Geom.*
58, 2017, arXiv:1510.02331; also unchanged in Dostert's 2017 doctoral dissertation Table 3.3),
closing `87.81%` of Dostert et al.'s gap to Minkowski's optimal lattice packing density
`18/19 ≈ 0.947368421` (Minkowski 1904).
-/

@[expose] public section

namespace Octahedron

open MeasureTheory Filter
open scoped ENNReal Pointwise

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Regular octahedron `Oct ⊂ ℝ³` with the six vertices `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)`
(all twelve edges of Euclidean length `√2`). -/
noncomputable def Oct : Set E :=
  convexHull ℝ
    { !₂[(1 : ℝ), 0, 0], !₂[-1, 0, 0],
      !₂[0, 1, 0], !₂[0, -1, 0],
      !₂[0, 0, 1], !₂[0, 0, -1] }

/-- A set of translation vectors `X ⊆ ℝ³` forms a translative packing of `Oct` if the translates
`x + interior Oct` (`x ∈ X`) are pairwise disjoint (boundary contact is permitted). -/
def Packing (X : Set E) : Prop :=
  X.PairwiseDisjoint (fun x => (x + ·) '' interior Oct)

/-- Upper translative packing density of `X + Oct` measured via outer Lebesgue volume in
Euclidean balls `Metric.ball 0 R` as `R → ∞`. -/
noncomputable def upperDensity (X : Set E) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((X + Oct) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum translative packing density `δ_T(Oct)` of the regular octahedron in `ℝ³`
(origin-centered Euclidean-ball convention; yields the same supremum over all packings as
moving-center balls). -/
noncomputable def deltaT : ℝ≥0∞ :=
  ⨆ X : Set E, ⨆ _ : Packing X, upperDensity X

/-- Main upper bound `δ_T(Oct) ≤ 0.950481232`. -/
theorem upper_bound : deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 := by
  sorry

/-- Combined upper bound strictly improving Dostert et al. (*DCG* 2017, `0.972912750`). -/
theorem oct_beats_prior_record :
    deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (972912750 : ℝ≥0∞) / 1000000000 := by
  sorry

end Octahedron
