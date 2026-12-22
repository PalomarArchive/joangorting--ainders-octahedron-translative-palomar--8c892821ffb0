module

public import Octahedron.CholeskyNat
public import Octahedron.GramTail
public import Octahedron.WitnessData

/-!
# Octahedron.CheckTail3

Kronecker equality certificates (`evalTailRHSInt W_KRON_T b c = -1572864000000 * evalPMInt W_KRON_T b c`)
for chunk 3/3 (9 `(b, c)` pairs).
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 4096

def W_KRON_T_3 : Nat := 87112285931760246646623899502532662132736

theorem chk_tail_5_2 : snatEq (evalTailRHSInt W_KRON_T_3 5 2) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 5 2))) = true := rfl
theorem chk_tail_6_2 : snatEq (evalTailRHSInt W_KRON_T_3 6 2) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 6 2))) = true := rfl
theorem chk_tail_3_3 : snatEq (evalTailRHSInt W_KRON_T_3 3 3) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 3 3))) = true := rfl
theorem chk_tail_4_3 : snatEq (evalTailRHSInt W_KRON_T_3 4 3) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 4 3))) = true := rfl
theorem chk_tail_5_3 : snatEq (evalTailRHSInt W_KRON_T_3 5 3) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 5 3))) = true := rfl
theorem chk_tail_6_3 : snatEq (evalTailRHSInt W_KRON_T_3 6 3) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 6 3))) = true := rfl
theorem chk_tail_4_4 : snatEq (evalTailRHSInt W_KRON_T_3 4 4) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 4 4))) = true := rfl
theorem chk_tail_5_4 : snatEq (evalTailRHSInt W_KRON_T_3 5 4) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 5 4))) = true := rfl
theorem chk_tail_5_5 : snatEq (evalTailRHSInt W_KRON_T_3 5 5) (snatNeg (snatScaleN 1572864000000 (evalPMInt W_KRON_T_3 5 5))) = true := rfl

end Octahedron
