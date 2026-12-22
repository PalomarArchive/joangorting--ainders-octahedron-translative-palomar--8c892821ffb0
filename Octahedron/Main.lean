/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Octahedron.Defs
public import Octahedron.PackingBound
public import Octahedron.PolyIdentities
public import Octahedron.TailSOS
public import Octahedron.CertExt1
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Final Assembly for `Octahedron.upper_bound` (`δ_T(Oct) ≤ 950481232 / 1000000000`)

Combines:
1. `evalHerm3DHat_witness_nonneg`: `f̂(u) ≥ 0` everywhere on `ℝ³` (via 10 Cholesky-PSD Gram blocks
   and 27 Kronecker polynomial identities).
2. `evalHerm3D_witness_zero` and `evalHerm3DHat_witness_zero`: exact rational values `f(0)` and `f̂(0)`.
3. `witness_exterior_nonpos`: `f(x) ≤ 0` on the entire exterior
   `∑ |√π x_i| ≥ 31/10` (via `B_3` symmetry reduction to the global Putinar Tail-SOS (|z|^2 >= 38825361/4000000) + bounded sphere-pruned rectangular
   `(Da = 30, Dr = 15)` GMP-`Nat` Bernstein subdivision certificate `oct_exterior_neg`).
4. `deltaT_le_of_witness` + `Real.pi_gt_d20` (`π√π > 1392081999207926961 / 250000000000000000`)
   to establish `deltaT ≤ 950481232 / 1000000000` and strict improvement over
   Dostert et al. (*DCG* 2017, `0.972912750`).

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only.
-/

@[expose] public section

namespace Octahedron

open Real MeasureTheory Filter
open scoped ENNReal

private lemma exists_sorted_B3 (a b c : ℝ) :
    ∃ y0 y1 y2 : ℝ, 0 ≤ y2 ∧ y2 ≤ y1 ∧ y1 ≤ y0 ∧
      y0 + y1 + y2 = |a| + |b| + |c| ∧
      P_monom_scaled y0 y1 y2 = P_monom_scaled a b c := by
  let x0 := |a|; let x1 := |b|; let x2 := |c|
  have hx0 : 0 ≤ x0 := abs_nonneg a
  have hx1 : 0 ≤ x1 := abs_nonneg b
  have hx2 : 0 ≤ x2 := abs_nonneg c
  have habs : P_monom_scaled x0 x1 x2 = P_monom_scaled a b c := P_monom_scaled_abs a b c
  rcases le_total x0 x1 with h01 | h10
  · rcases le_total x1 x2 with h12 | h21
    · refine ⟨x2, x1, x0, hx0, h01, h12, by ring, ?_⟩
      rw [← habs, P_monom_scaled_swap01 x1 x2 x0, P_monom_scaled_swap12 x1 x0 x2, P_monom_scaled_swap01 x0 x1 x2]
    · rcases le_total x0 x2 with h02 | h20
      · refine ⟨x1, x2, x0, hx0, h02, h21, by ring, ?_⟩
        rw [← habs, P_monom_scaled_swap12 x1 x0 x2, P_monom_scaled_swap01 x0 x1 x2]
      · refine ⟨x1, x0, x2, hx2, h20, h01, by ring, ?_⟩
        rw [← habs, P_monom_scaled_swap01 x0 x1 x2]
  · rcases le_total x0 x2 with h02 | h20
    · refine ⟨x2, x0, x1, hx1, h10, h02, by ring, ?_⟩
      rw [← habs, P_monom_scaled_swap01 x0 x2 x1, P_monom_scaled_swap12 x0 x1 x2]
    · rcases le_total x1 x2 with h12 | h21
      · refine ⟨x0, x2, x1, hx1, h12, h20, by ring, ?_⟩
        rw [← habs, P_monom_scaled_swap12 x0 x1 x2]
      · exact ⟨x0, x1, x2, hx2, h21, h10, by ring, habs⟩

/-- Complete exterior nonpositivity of the witness `evalHerm3D witnessTerms`. -/
theorem witness_exterior_nonpos (x : Fin 3 → ℝ)
    (hext : (31 : ℝ) / 10 ≤ |Real.sqrt Real.pi * x 0| + |Real.sqrt Real.pi * x 1| + |Real.sqrt Real.pi * x 2|) :
    evalHerm3D witnessTerms x ≤ 0 := by
  rw [evalHerm3D_witness_eq, P_herm_scaled_eq_P_monom_scaled]
  set z0 := Real.sqrt Real.pi * x 0
  set z1 := Real.sqrt Real.pi * x 1
  set z2 := Real.sqrt Real.pi * x 2
  rcases exists_sorted_B3 z0 z1 z2 with ⟨y0, y1, y2, hy2, hy12, hy01, hsum, hPeq⟩
  have hPnonpos : P_monom_scaled z0 z1 z2 ≤ 0 := by
    rw [← hPeq]
    by_cases htail : (38825361 : ℝ) / 4000000 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2
    · exact oct_tail_nonpos htail
    · exact le_of_lt (oct_compact_neg hy2 hy12 hy01 (by linarith) (lt_of_not_ge htail))
  have hS : (0 : ℝ) < (SCALE_Q : ℝ) := by unfold SCALE_Q; positivity
  have hexp : 0 < Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := Real.exp_pos _
  have hdiv : P_monom_scaled z0 z1 z2 / (SCALE_Q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hPnonpos (le_of_lt hS)
  exact mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hexp)

/-- Strict lower bound `π * √π > 1392081999207926961 / 250000000000000000`. -/
private lemma pi_mul_sqrt_pi_gt :
    (1392081999207926961 : ℝ) / 250000000000000000 < Real.pi * Real.sqrt Real.pi := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq : (Real.pi * Real.sqrt Real.pi) ^ 2 = Real.pi ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpi_pos)]; ring
  have hcube : (3.14159265358979323846 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hnum : ((1392081999207926961 : ℝ) / 250000000000000000) ^ 2 < (3.14159265358979323846 : ℝ) ^ 3 := by
    norm_num
  have hsq_lt : ((1392081999207926961 : ℝ) / 250000000000000000) ^ 2 < (Real.pi * Real.sqrt Real.pi) ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ Real.pi * Real.sqrt Real.pi := by positivity
  nlinarith

/-- Main upper bound `δ_T(Oct) ≤ 0.950481232` (exact rational `950481232 / 1000000000`). -/
theorem upper_bound_proof : deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 := by
  have hf0 : evalHerm3D witnessTerms 0 = (5722745039916367297519 : ℝ) / 5368709120000000000000 :=
    evalHerm3D_witness_zero
  have hg0 : evalHerm3DHat witnessTerms 0 = (6871947673595450484955939 : ℝ) / 6871947673600000000000000 :=
    evalHerm3DHat_witness_zero
  have hmain := deltaT_le_of_witness witnessTerms
    evalHerm3DHat_witness_nonneg
    (by rw [hg0]; norm_num)
    (by rw [hf0]; norm_num)
    witness_exterior_nonpos
  have hscalar :
      (29791 / 6000 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
        (evalHerm3D witnessTerms 0 / evalHerm3DHat witnessTerms 0) ≤
      (950481232 : ℝ) / 1000000000 := by
    rw [hf0, hg0]
    have hpi32 := pi_mul_sqrt_pi_gt
    have hdiv_le : (29791 / 6000 : ℝ) / (Real.pi * Real.sqrt Real.pi) ≤
        (29791 / 6000 : ℝ) / ((1392081999207926961 : ℝ) / 250000000000000000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi32)
    have hrat_pos : (0 : ℝ) ≤
        ((5722745039916367297519 : ℝ) / 5368709120000000000000) /
        ((6871947673595450484955939 : ℝ) / 6871947673600000000000000) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right hdiv_le hrat_pos
    have h2 : (29791 / 6000 : ℝ) / ((1392081999207926961 : ℝ) / 250000000000000000) *
        (((5722745039916367297519 : ℝ) / 5368709120000000000000) /
          ((6871947673595450484955939 : ℝ) / 6871947673600000000000000)) ≤
        (950481232 : ℝ) / 1000000000 := by norm_num
    linarith
  have hof : ENNReal.ofReal ((950481232 : ℝ) / 1000000000) = (950481232 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  calc deltaT
      ≤ ENNReal.ofReal ((29791 / 6000 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
          (evalHerm3D witnessTerms 0 / evalHerm3DHat witnessTerms 0)) := hmain
    _ ≤ ENNReal.ofReal ((950481232 : ℝ) / 1000000000) := ENNReal.ofReal_le_ofReal hscalar
    _ = (950481232 : ℝ≥0∞) / 1000000000 := hof

/-- Combined upper bound strictly improving Dostert et al. (*DCG* 2017, `0.972912750`). -/
theorem oct_beats_prior_record_proof :
    deltaT ≤ (950481232 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (972912750 : ℝ≥0∞) / 1000000000 := by
  have hb := upper_bound_proof
  have h1 : (950481232 : ℝ≥0∞) / 1000000000 < (972912750 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hb, lt_of_le_of_lt hb h1⟩

end Octahedron
