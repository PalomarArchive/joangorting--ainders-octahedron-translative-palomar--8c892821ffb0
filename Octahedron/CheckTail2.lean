module

public import Octahedron.CholeskyNat
public import Octahedron.GramTail
public import Octahedron.WitnessData

/-!
# Octahedron.CheckTail2

Kronecker equality certificates (`evalTailRHSInt W_KRON_T b c = -1572864000000 * evalPMInt W_KRON_T b c`)
for chunk 2/3 (9 `(b, c)` pairs).
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 4096

def W_KRON_T_2 : Nat := 87112285931760246646623899502532662132736

theorem chk_tail_2_1 : snatEq (evalTailRHSInt W_KRON_T_2 2 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 2 1))) = true := rfl
theorem chk_tail_3_1 : snatEq (evalTailRHSInt W_KRON_T_2 3 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 3 1))) = true := rfl
theorem chk_tail_4_1 : snatEq (evalTailRHSInt W_KRON_T_2 4 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 4 1))) = true := rfl
theorem chk_tail_5_1 : snatEq (evalTailRHSInt W_KRON_T_2 5 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 5 1))) = true := rfl
theorem chk_tail_6_1 : snatEq (evalTailRHSInt W_KRON_T_2 6 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 6 1))) = true := rfl
theorem chk_tail_7_1 : snatEq (evalTailRHSInt W_KRON_T_2 7 1) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 7 1))) = true := rfl
theorem chk_tail_2_2 : snatEq (evalTailRHSInt W_KRON_T_2 2 2) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 2 2))) = true := rfl
theorem chk_tail_3_2 : snatEq (evalTailRHSInt W_KRON_T_2 3 2) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 3 2))) = true := rfl
theorem chk_tail_4_2 : snatEq (evalTailRHSInt W_KRON_T_2 4 2) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_2 4 2))) = true := rfl

end Octahedron
