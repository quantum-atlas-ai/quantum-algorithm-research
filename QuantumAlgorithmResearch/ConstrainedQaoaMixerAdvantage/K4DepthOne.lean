module

/-!

# K4 depth-one Taylor ledger for two MIS mixers

The feasible independent sets of `K₄` are the empty set and the four
singletons. Index `0` is empty; index `i > 0` is a singleton. Flip-or-void is
the star adjacency. Flip-or-stay keeps those off-diagonal flips and puts
diagonal weight `3` on every singleton.

`quadCoeff` is the degree-two Taylor coefficient of the expected cardinality
at depth one. `degreeFourNumerator` is `12` times the degree-four coefficient.
Both mixers have quadratic coefficient `4`. The numerators are `-64` and
`-100`, so the degree-four gap is `3` and favors flip-or-void. This file does
not prove the closed forms or the budget supremum.
-/

namespace QuantumAlgorithmResearch.ConstrainedQaoaMixerAdvantage

set_option autoImplicit false

/-- Cardinality of a feasible basis state. -/
public def cost (i : Fin 5) : Int :=
  if i = 0 then 0 else 1

/-- Flip-or-void matrix on the feasible basis. -/
public def voidEntry (i j : Fin 5) : Int :=
  if i = 0 ∧ j ≠ 0 then 1
  else if j = 0 ∧ i ≠ 0 then 1
  else 0

/-- Flip-or-stay matrix: the same flips, plus neighborhood weight on the diagonal. -/
public def stayEntry (i j : Fin 5) : Int :=
  if i = j then
    if i = 0 then 0 else 3
  else
    voidEntry i j

/-- Packed local-generator count of one mixer layer on four vertices. -/
public def packedLayerTerms : Nat := 4

/-- Intra-vertex split-factor count of one flip-or-stay layer. -/
public def staySplitFactors : Nat := 8

/-- Apply a mixer matrix to a feasible vector. -/
def apply (H : Fin 5 → Fin 5 → Int) (v : Fin 5 → Int) : Fin 5 → Int :=
  fun i =>
    H i 0 * v 0 + H i 1 * v 1 + H i 2 * v 2 + H i 3 * v 3 + H i 4 * v 4

/-- The empty independent set. -/
def emptyVec : Fin 5 → Int :=
  fun i => if i = 0 then 1 else 0

/-- Diagonal cost pairing of two real vectors. -/
def costForm (v w : Fin 5 → Int) : Int :=
  cost 0 * v 0 * w 0 + cost 1 * v 1 * w 1 + cost 2 * v 2 * w 2
    + cost 3 * v 3 * w 3 + cost 4 * v 4 * w 4

/-- Degree-two coefficient `⟨H C H⟩` at the empty state. -/
public def quadCoeff (H : Fin 5 → Fin 5 → Int) : Int :=
  let h1 := apply H emptyVec
  costForm h1 h1

/-- Numerator `3⟨H² C H²⟩ - 4⟨H C H³⟩ = 12 c₄`. -/
public def degreeFourNumerator (H : Fin 5 → Fin 5 → Int) : Int :=
  let h1 := apply H emptyVec
  let h2 := apply H h1
  let h3 := apply H h2
  3 * costForm h2 h2 - 4 * costForm h1 h3

/-- Transitions, diagonals, Taylor coefficients, and the split-factor count. -/
def ledgerOk : Bool :=
  let idxs : List Nat := [0, 1, 2, 3, 4]
  let transitions := idxs.all fun i =>
    idxs.all fun j =>
      if h : i < 5 ∧ j < 5 then
        let ii : Fin 5 := ⟨i, h.1⟩
        let jj : Fin 5 := ⟨j, h.2⟩
        (decide (i = j ∨ stayEntry ii jj = voidEntry ii jj)) &&
          (decide (i ≠ j ∨ voidEntry ii jj = 0)) &&
          (decide (i ≠ j ∨ stayEntry ii jj = (if i = 0 then 0 else 3)))
      else
        false
  transitions &&
    (quadCoeff voidEntry == 4) &&
    (quadCoeff stayEntry == 4) &&
    (degreeFourNumerator voidEntry == -64) &&
    (degreeFourNumerator stayEntry == -100) &&
    ((degreeFourNumerator voidEntry - degreeFourNumerator stayEntry) / 12 == 3) &&
    (staySplitFactors == 2 * packedLayerTerms)

/-- The empty state has cost zero, so the first cost phase acts as the identity on it. -/
public theorem empty_cost_zero : cost 0 = 0 := by
  decide

/-- Both depth-one quadratic coefficients equal the vertex count `4`. -/
public theorem quadratic_coefficients_agree :
    quadCoeff voidEntry = 4 ∧ quadCoeff stayEntry = 4 := by
  decide

/-- Twelve times the degree-four coefficients are `-64` and `-100`. -/
public theorem degree_four_numerators :
    degreeFourNumerator voidEntry = -64 ∧ degreeFourNumerator stayEntry = -100 := by
  decide

/-- The degree-four coefficients differ by `3`, with flip-or-void larger. -/
public theorem degree_four_gap :
    (degreeFourNumerator voidEntry - degreeFourNumerator stayEntry) / 12 = 3 := by
  decide

/-- Splitting each stay generator into a flip and a diagonal phase doubles the factor count. -/
public theorem stay_split_doubles_packed :
    staySplitFactors = 2 * packedLayerTerms := by
  decide

/-- The finite ledger of transitions and Taylor coefficients reduces to true. -/
theorem ledger_ok : ledgerOk = true := by
  decide

end QuantumAlgorithmResearch.ConstrainedQaoaMixerAdvantage
