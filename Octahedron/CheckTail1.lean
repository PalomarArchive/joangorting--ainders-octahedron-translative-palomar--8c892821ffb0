module

public import Octahedron.CholeskyNat
public import Octahedron.GramTail
public import Octahedron.WitnessData

/-!
# Octahedron.CheckTail1

Kronecker equality certificates (`evalTailRHSInt W_KRON_T b c = -1572864000000 * evalPMInt W_KRON_T b c`)
for chunk 1/3 (9 `(b, c)` pairs).
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 4096

def W_KRON_T_1 : Nat := 87112285931760246646623899502532662132736

theorem chk_tail_0_0 : snatEq (evalTailRHSInt W_KRON_T_1 0 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 0 0))) = true := rfl
theorem chk_tail_1_0 : snatEq (evalTailRHSInt W_KRON_T_1 1 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 1 0))) = true := rfl
theorem chk_tail_2_0 : snatEq (evalTailRHSInt W_KRON_T_1 2 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 2 0))) = true := rfl
theorem chk_tail_3_0 : snatEq (evalTailRHSInt W_KRON_T_1 3 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 3 0))) = true := rfl
theorem chk_tail_4_0 : snatEq (evalTailRHSInt W_KRON_T_1 4 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 4 0))) = true := rfl
theorem chk_tail_5_0 : snatEq (evalTailRHSInt W_KRON_T_1 5 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 5 0))) = true := rfl
theorem chk_tail_6_0 : snatEq (evalTailRHSInt W_KRON_T_1 6 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 6 0))) = true := rfl
theorem chk_tail_7_0 : snatEq (evalTailRHSInt W_KRON_T_1 7 0) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 7 0))) = true := rfl
theorem chk_tail_1_1 : snatEq (evalTailRHSInt W_KRON_T_1 1 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_1 1 1))) = true := rfl

end Octahedron
