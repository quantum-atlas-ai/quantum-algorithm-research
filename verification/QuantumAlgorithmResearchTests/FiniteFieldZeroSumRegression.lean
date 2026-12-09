module

import QuantumAlgorithmResearch.FiniteFieldZeroSum.OlsonFiltration
import QuantumAlgorithmResearch.FiniteFieldZeroSum.Selection
import QuantumAlgorithmResearch.FiniteFieldZeroSum.EGZSearch
meta import QuantumAlgorithmResearch.FiniteFieldZeroSum.Selection
meta import QuantumAlgorithmResearch.FiniteFieldZeroSum.EGZSearch
meta import Mathlib.Data.ZMod.Defs
meta import Mathlib.Data.Fintype.Defs

/-! Strict consumers for the Lean 4.35 migration: literal zero-sum witnesses at
and below the Olson threshold, coefficient access on the new group-algebra
structure, and executable success/failure cases for both enumeration carriers.
-/

set_option autoImplicit false

open Finset QuantumAlgorithmResearch.FiniteFieldZeroSum

namespace FiniteFieldZeroSumRegression

-- At p = 3, d = 2, length five guarantees a witness; length four does not.
example (v : Fin 5 → Fin 2 → ZMod 3) :
    ∃ I : Finset (Fin 5), I.Nonempty ∧ ∑ i ∈ I, v i = 0 :=
  exists_zeroSumSubset_of_olson (by decide) v

example : ∃ v : Fin 4 → Fin 2 → ZMod 3,
    ¬ ∃ I : Finset (Fin 4), I.Nonempty ∧ ∑ i ∈ I, v i = 0 :=
  exists_not_hasZeroSumSubsetOn_of_lt_threshold (by decide) (by decide)

-- Dimension zero still needs one index for the nonempty witness.
example (v : Fin 1 → Fin 0 → ZMod 3) :
    ∃ I : Finset (Fin 1), I.Nonempty ∧ ∑ i ∈ I, v i = 0 :=
  exists_zeroSumSubset_of_olson (by decide) v

-- The one-dimensional result includes composite moduli.
example {M : ℕ} : 4 ≤ M ↔ ∀ v : Fin M → Fin 1 → ZMod 4,
    ∃ I : Finset (Fin M), I.Nonempty ∧ ∑ i ∈ I, v i = 0 :=
  exists_zeroSumSubset_fin_one_iff (by decide)

-- This coefficient identity needs a commutative ring, without a domain assumption.
example {ι R G : Type*} [CommRing R] [AddCommGroup G]
    (g : ι → G) (a : ι → R)
    (hg : ∀ J : Finset ι, J.Nonempty → ∑ i ∈ J, g i ≠ 0) (J : Finset ι) :
    (∏ i ∈ J, (AddMonoidAlgebra.of' R G (g i) -
      AddMonoidAlgebra.single 0 (a i))).coeff 0 =
        (-1) ^ J.card * ∏ i ∈ J, a i :=
  prod_of'_sub_single_coeff_zero g a hg J

-- The refined traversal bound counts the shrinking pool used by the search.
example {M p : ℕ} (f : Fin M → ZMod p) (k : ℕ) (l : List (Fin M))
    (hl : l.Nodup) :
    poolPeelTests f l k ≤ ∑ j ∈ range k, 2 ^ (l.length - j * p) :=
  poolPeelTests_le_sum f k l hl

#guard firstCollisionData (fun _ => (1 : ZMod 3)) 3 = some (0, 3)
#guard (selectStep (fun _ => (1 : ZMod 3)) 3).isSome
#guard !(selectStep (fun _ => (1 : ZMod 3)) 2).isSome

-- Six ones split into two three-element blocks; a third block cannot fit.
#guard (egzPeelBlocks (fun _ : Fin 6 => (1 : ZMod 3)) univ 2).isSome
#guard !(egzPeelBlocks (fun _ : Fin 6 => (1 : ZMod 3)) univ 3).isSome
#guard (poolPeelData (fun _ : Fin 6 => (1 : ZMod 3)) [0, 1, 2, 3, 4, 5] 2).isSome
#guard !(poolPeelData (fun _ : Fin 6 => (1 : ZMod 3)) [0, 1, 2, 3, 4, 5] 3).isSome

end FiniteFieldZeroSumRegression
