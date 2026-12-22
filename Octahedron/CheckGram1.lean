module

public import Octahedron.CholeskyNat
public import Octahedron.GramW
public import Octahedron.WitnessData

/-!
# Octahedron.CheckGram1

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 1/3 (9 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 2048

def W_KRON_1 : Nat := 166153499473114484112975882535043072

theorem chk_gram_0_0 : snatEq (evalGramScaledInt W_KRON_1 0 0) (evalQHInt W_KRON_1 0 0) = true := rfl
theorem chk_gram_1_0 : snatEq (evalGramScaledInt W_KRON_1 1 0) (evalQHInt W_KRON_1 1 0) = true := rfl
theorem chk_gram_2_0 : snatEq (evalGramScaledInt W_KRON_1 2 0) (evalQHInt W_KRON_1 2 0) = true := rfl
theorem chk_gram_3_0 : snatEq (evalGramScaledInt W_KRON_1 3 0) (evalQHInt W_KRON_1 3 0) = true := rfl
theorem chk_gram_4_0 : snatEq (evalGramScaledInt W_KRON_1 4 0) (evalQHInt W_KRON_1 4 0) = true := rfl
theorem chk_gram_5_0 : snatEq (evalGramScaledInt W_KRON_1 5 0) (evalQHInt W_KRON_1 5 0) = true := rfl
theorem chk_gram_6_0 : snatEq (evalGramScaledInt W_KRON_1 6 0) (evalQHInt W_KRON_1 6 0) = true := rfl
theorem chk_gram_7_0 : snatEq (evalGramScaledInt W_KRON_1 7 0) (evalQHInt W_KRON_1 7 0) = true := rfl
theorem chk_gram_1_1 : snatEq (evalGramScaledInt W_KRON_1 1 1) (evalQHInt W_KRON_1 1 1) = true := rfl

end Octahedron
