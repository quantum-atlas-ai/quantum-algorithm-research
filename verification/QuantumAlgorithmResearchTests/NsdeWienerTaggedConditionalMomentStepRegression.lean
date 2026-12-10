module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedConditionalMomentStep

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Strict consumers for the conditional moment recurrence -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedConditionalMomentStepRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- A shared two-point innovation drives both physical coordinates. The
resulting mixed fourth moment stays in the weight-six space and equals
the joint conditional moment at the signed incoming state. -/
theorem correlated_quadratic_cell_mixed_moment :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      P.IsWeightedHomogeneous taggedMomentWeight 6 ∧
        P.eval (fun i => if i = 0 then 1 else if i = 1 then -2 else 1) = 221 := by
  let noise (j : Fin 2) : ℝ := if j = 0 then 0 else 2
  obtain ⟨P, hDegree, hEval⟩ := tagged_joint_cell_moment_pullback
    (fun _ : Fin 2 => 1 / 2) noise (fun j => 2 * noise j) (fun j => noise j ^ 2)
    1 1 1 2 2
  refine ⟨P, hDegree, ?_⟩
  rw [hEval 1 (-2)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  norm_num [Fin.sum_univ_two, noise, h10]

end QuantumAlgorithmResearchTests.NsdeWienerTaggedConditionalMomentStepRegression
