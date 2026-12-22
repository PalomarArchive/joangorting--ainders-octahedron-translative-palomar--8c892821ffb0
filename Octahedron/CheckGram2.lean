module

public import Octahedron.CholeskyNat
public import Octahedron.GramW
public import Octahedron.WitnessData

/-!
# Octahedron.CheckGram2

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 2/3 (9 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 2048

def W_KRON_2 : Nat := 166153499473114484112975882535043072

theorem chk_gram_2_1 : snatEq (evalGramScaledInt W_KRON_2 2 1) (evalQHInt W_KRON_2 2 1) = true := rfl
theorem chk_gram_3_1 : snatEq (evalGramScaledInt W_KRON_2 3 1) (evalQHInt W_KRON_2 3 1) = true := rfl
theorem chk_gram_4_1 : snatEq (evalGramScaledInt W_KRON_2 4 1) (evalQHInt W_KRON_2 4 1) = true := rfl
theorem chk_gram_5_1 : snatEq (evalGramScaledInt W_KRON_2 5 1) (evalQHInt W_KRON_2 5 1) = true := rfl
theorem chk_gram_6_1 : snatEq (evalGramScaledInt W_KRON_2 6 1) (evalQHInt W_KRON_2 6 1) = true := rfl
theorem chk_gram_7_1 : snatEq (evalGramScaledInt W_KRON_2 7 1) (evalQHInt W_KRON_2 7 1) = true := rfl
theorem chk_gram_2_2 : snatEq (evalGramScaledInt W_KRON_2 2 2) (evalQHInt W_KRON_2 2 2) = true := rfl
theorem chk_gram_3_2 : snatEq (evalGramScaledInt W_KRON_2 3 2) (evalQHInt W_KRON_2 3 2) = true := rfl
theorem chk_gram_4_2 : snatEq (evalGramScaledInt W_KRON_2 4 2) (evalQHInt W_KRON_2 4 2) = true := rfl

end Octahedron
