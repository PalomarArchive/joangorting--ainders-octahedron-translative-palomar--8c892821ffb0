module

public import Mathlib.Basic.Real.Basic
public import Octahedron.GramTail
public import Octahedron.WitnessData
public import Octahedron.CheckTail1
public import Octahedron.CheckTail2
public import Octahedron.CheckTail3

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedron.TailSOS

Proves the exact global tail-SOS polynomial identity
  `evalTailRHS z0 z1 z2 = -1572864000000 * P_monom_scaled z0 z1 z2`
on all of `ℝ³` via 27 1D-Kronecker integer evaluations, yielding
`oct_tail_nonpos : (38825361 : ℝ) / 4000000 ≤ z0^2 + z1^2 + z2^2 → P_monom_scaled z0 z1 z2 ≤ 0`.
-/

@[expose] public section

namespace Octahedron

def W_KRON_T : Nat := 87112285931760246646623899502532662132736

private theorem hW_tail_bound : TAIL_RHS_L1_BOUND + (1572864000000 : ℤ).natAbs * PM_L1_BOUND < W_KRON_T * W_KRON_T := by
  decide

private theorem chk_tail_all (b c : Nat) (hcb : c ≤ b) (hbc : 2 * b + c ≤ 15) :
    snatEq (evalTailRHSInt W_KRON_T b c) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T b c))) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | c
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b
    · exact chk_tail_0_0
    · exact chk_tail_1_0
    · exact chk_tail_2_0
    · exact chk_tail_3_0
    · exact chk_tail_4_0
    · exact chk_tail_5_0
    · exact chk_tail_6_0
    · exact chk_tail_7_0
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · exact chk_tail_1_1
    · exact chk_tail_2_1
    · exact chk_tail_3_1
    · exact chk_tail_4_1
    · exact chk_tail_5_1
    · exact chk_tail_6_1
    · exact chk_tail_7_1
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · exact chk_tail_2_2
    · exact chk_tail_3_2
    · exact chk_tail_4_2
    · exact chk_tail_5_2
    · exact chk_tail_6_2
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · exact chk_tail_3_3
    · exact chk_tail_4_3
    · exact chk_tail_5_3
    · exact chk_tail_6_3
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · exact chk_tail_4_4
    · exact chk_tail_5_4
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact chk_tail_5_5
    · omega
  · omega

theorem evalTailRHS_eq_neg_PM :
    ∀ z0 z1 z2 : ℝ, evalTailRHS z0 z1 z2 = -(1572864000000 : ℝ) * P_monom_scaled z0 z1 z2 := by
  have hRHS_ep : IsEvenPoly3 15 (fun x y z => -(1572864000000 : ℝ) * P_monom_scaled x y z) :=
    P_monom_scaled_evenPoly3.smul (-(1572864000000 : ℝ))
  refine symm_even_poly3_eq_of_sorted_eval 15 evalTailRHS (fun x y z => -(1572864000000 : ℝ) * P_monom_scaled x y z)
    evalTailRHS_evenPoly3 hRHS_ep
    evalTailRHS_swap01 evalTailRHS_swap12
    (fun x y z => by rw [P_monom_scaled_swap01])
    (fun x y z => by rw [P_monom_scaled_swap12]) ?_
  intro a b c hcb hba habc
  have hbc : 2 * b + c ≤ 15 := by omega
  have hb7 : b ≤ 7 := by omega
  have hc7 : c ≤ 7 := by omega
  have hpt : evalTailRHS (W_KRON_T : ℝ) (b : ℝ) (c : ℝ) =
      -(1572864000000 : ℝ) * P_monom_scaled (W_KRON_T : ℝ) (b : ℝ) (c : ℝ) := by
    have h := snatEq_sound (chk_tail_all b c hcb hbc)
    rw [evalTailRHSInt_toReal, snatNeg_toReal, snatScaleN_toReal, evalPMInt_toReal] at h
    simpa [Nat.cast_ofNat] using h
  have hpm_l1 : IsEvenIntPolyL1 15 ((1572864000000 : ℤ).natAbs * PM_L1_BOUND)
      (fun w0 => -(1572864000000 : ℝ) * P_monom_scaled w0 (b : ℝ) (c : ℝ)) := by
    have hs := (P_monom_scaled_evenL1 b c hb7 hc7).smul (-(1572864000000 : ℤ))
    rcases hs with ⟨g, hg, hgeq⟩
    exact ⟨g, by simpa using hg, fun w0 => by rw [← hgeq w0]; push_cast; ring⟩
  exact kronecker_even_poly1_eq
    (evalTailRHS_evenL1 b c hb7 hc7)
    hpm_l1
    hW_tail_bound hpt (a : ℝ)

/-- Exact tail-SOS nonpositivity: whenever `z0^2 + z1^2 + z2^2 ≥ 38825361 / 4000000`,
    `P_monom_scaled z0 z1 z2 ≤ 0`! -/
theorem oct_tail_nonpos {z0 z1 z2 : ℝ}
    (hr2 : (38825361 : ℝ) / 4000000 ≤ z0 ^ 2 + z1 ^ 2 + z2 ^ 2) :
    P_monom_scaled z0 z1 z2 ≤ 0 := by
  have hnn := evalTailRHS_nonneg hr2
  rw [evalTailRHS_eq_neg_PM] at hnn
  linarith

end Octahedron
