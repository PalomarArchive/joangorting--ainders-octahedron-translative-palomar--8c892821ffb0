/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Shared Definitions for `Octahedron` (Verbatim Match to `Challenge.lean`)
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

end Octahedron
