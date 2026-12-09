import QuantumAlgorithmResearch.DenseHistory.ThreeSiteClifford
open Qatlib.Concepts.PauliClifford.PauliAlgebra

/-! Literal consumers of the physical three-spin words, valid mixed witnesses
and actual binary Lüders branches. No time-evolution equality is assumed here. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryThreeSiteRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory.ThreeSite
open scoped BigOperators ComplexOrder

example : gamma 0 = pauliWordOp 3 ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.Y, .I, .I] := rfl
example : gamma 1 = pauliWordOp 3 ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .Z, .I] := rfl
example : gamma 2 = pauliWordOp 3 ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .Y, .I] := rfl
example : gamma 3 = pauliWordOp 3 ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .X, .Z] := rfl

example (v : Fin 4 → ℝ) (α : ℝ) (hv : ∑ j, v j ^ 2 = 1)
    (hα : -1 ≤ α ∧ α ≤ 1) :
    ((1 / 8 : ℝ) • (1 + α • (∑ j, (v j : ℂ) • gamma j))).PosSemidef ∧
      Matrix.trace ((1 / 8 : ℝ) • (1 + α • (∑ j, (v j : ℂ) • gamma j))) = 1 :=
  ⟨witness_posSemidef v α hv hα, witness_trace v α⟩

example (v w : Fin 4 → ℝ) (α : ℝ) :
    (Matrix.trace ((∑ j, (w j : ℂ) • gamma j) *
      ((1 / 8 : ℝ) • (1 + α • (∑ j, (v j : ℂ) • gamma j))))).re =
        α * ∑ j, v j * w j := witness_target v w α

example (v m : Fin 4 → ℝ) (α : ℝ) (hm : ∑ j, m j ^ 2 = 1) (b : Bool) :
    (Matrix.trace
      (((1 / 2 : ℝ) • (1 + (if b then (1 : ℝ) else -1) • observable m)) *
        witness v α *
        (((1 / 2 : ℝ) • (1 + (if b then (1 : ℝ) else -1) • observable m)))ᴴ)).re =
      (1 + (if b then (1 : ℝ) else -1) * α * ∑ j, v j * m j) / 2 :=
  witness_branch_born v m hm α b

example :
    (witness ![3/5, 4/5, 0, 0] (-1/2)).PosSemidef := by
  apply witness_posSemidef
  · norm_num [Fin.sum_univ_succ]
  · norm_num

/-- The sign and the real physical YII component are not interchangeable. -/
example :
    (Matrix.trace (effect ![1,0,0,0] true * witness ![3/5,4/5,0,0] (-1/2) *
      (effect ![1,0,0,0] true)ᴴ)).re = 7/20 := by
  rw [witness_branch_born _ _ (by norm_num [Fin.sum_univ_succ])]
  norm_num [Fin.sum_univ_succ]

example :
    (Matrix.trace (effect ![1,0,0,0] false * witness ![3/5,4/5,0,0] (-1/2) *
      (effect ![1,0,0,0] false)ᴴ)).re = 13/20 := by
  rw [witness_branch_born _ _ (by norm_num [Fin.sum_univ_succ])]
  norm_num [Fin.sum_univ_succ]

/-- Zero bias gives the actual maximally mixed matrix on all three spins. -/
example (v : Fin 4 → ℝ) : witness v 0 = (1/8 : ℝ) • (1 : SpinMatrix) := by
  simp [witness]

example : ¬ (∑ j : Fin 4, (![0,0,0,0] j : ℝ)^2) = 1 := by
  norm_num [Fin.sum_univ_succ]

#print axioms gamma_anticommute
#print axioms gamma_trace_pair
#print axioms observable_square
#print axioms witness_posSemidef
#print axioms witness_target
#print axioms effect_kraus_complete
#print axioms witness_branch_born

end QuantumAlgorithmResearchTests.DenseHistoryThreeSiteRegression
