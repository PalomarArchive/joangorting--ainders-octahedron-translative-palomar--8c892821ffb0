/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Octahedron.Defs

import Octahedron.Main

/-!
# Solution: Upper Bound `δ_T(Oct) ≤ 950481232 / 1000000000` on the 3D Translative Packing Density of the Regular Octahedron

Proves the two headline theorems matching `Challenge.lean` with zero `sorry`, zero
`native_decide`, zero floating-point arithmetic, and standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.
-/

@[expose] public section

namespace Octahedron

open scoped ENNReal

/-- Main upper bound `δ_T(Oct) ≤ 0.950481232`. -/
theorem upper_bound : deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 :=
  upper_bound_proof

/-- Combined upper bound strictly improving Dostert et al. (*DCG* 2017, `0.972912750`). -/
theorem oct_beats_prior_record :
    deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (972912750 : ℝ≥0∞) / 1000000000 :=
  oct_beats_prior_record_proof

end Octahedron
