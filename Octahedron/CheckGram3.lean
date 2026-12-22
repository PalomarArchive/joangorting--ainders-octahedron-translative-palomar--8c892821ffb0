module

public import Octahedron.CholeskyNat
public import Octahedron.GramW
public import Octahedron.WitnessData

/-!
# Octahedron.CheckGram3

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 3/3 (9 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

set_option maxRecDepth 2048

def W_KRON_3 : Nat := 166153499473114484112975882535043072

theorem chk_gram_5_2 : snatEq (evalGramScaledInt W_KRON_3 5 2) (evalQHInt W_KRON_3 5 2) = true := rfl
theorem chk_gram_6_2 : snatEq (evalGramScaledInt W_KRON_3 6 2) (evalQHInt W_KRON_3 6 2) = true := rfl
theorem chk_gram_3_3 : snatEq (evalGramScaledInt W_KRON_3 3 3) (evalQHInt W_KRON_3 3 3) = true := rfl
theorem chk_gram_4_3 : snatEq (evalGramScaledInt W_KRON_3 4 3) (evalQHInt W_KRON_3 4 3) = true := rfl
theorem chk_gram_5_3 : snatEq (evalGramScaledInt W_KRON_3 5 3) (evalQHInt W_KRON_3 5 3) = true := rfl
theorem chk_gram_6_3 : snatEq (evalGramScaledInt W_KRON_3 6 3) (evalQHInt W_KRON_3 6 3) = true := rfl
theorem chk_gram_4_4 : snatEq (evalGramScaledInt W_KRON_3 4 4) (evalQHInt W_KRON_3 4 4) = true := rfl
theorem chk_gram_5_4 : snatEq (evalGramScaledInt W_KRON_3 5 4) (evalQHInt W_KRON_3 5 4) = true := rfl
theorem chk_gram_5_5 : snatEq (evalGramScaledInt W_KRON_3 5 5) (evalQHInt W_KRON_3 5 5) = true := rfl

end Octahedron
