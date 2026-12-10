import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperResources
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormUpperContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent complete contracts preserve all inputs, including totalized branches.
def ExpectedG130 : Prop :=
  (∀ τ : ℚ, (BinomialStructural.source τ).value = BinomialErased.source τ) ∧
  (∀ η : ℚ, (BinomialStructural.precision η).value = BinomialErased.precision η) ∧
  (∀ (c : ℚ × ℚ) (N : ℕ), (BinomialStructural.upper c N).value = BinomialErased.upper c N) ∧
  (∀ (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ),
    (BinomialStructural.parameters d z D Z ε N).value = BinomialErased.parameters d z D Z ε N) ∧
  (∀ A B D N k : ℤ, (BinomialStructural.assembly A B D N k).value = BinomialErased.assembly A B D N k) ∧
  (∀ (c : ℚ × ℚ) (N : ℕ), (BinomialStructural.scalar c N).value = BinomialErased.scalar c N) ∧
  (∀ (t : ℚ) (u : ℚ × ℚ), (BinomialStructural.grades t u).value = BinomialErased.grades t u) ∧
  (∀ (p : BinomialParameterValues) (M : ℕ),
    (BinomialStructural.program p M).value = BinomialErased.program p M) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (BinomialStructural.target d z τ η).value = BinomialErased.target d z τ η)

example : ExpectedG130 :=
  ⟨BinomialStructural.source_value,BinomialStructural.precision_value,BinomialStructural.upper_value,
    BinomialStructural.parameters_value,BinomialStructural.assembly_value,BinomialStructural.scalar_value,
    BinomialStructural.grades_value,BinomialStructural.program_value,BinomialStructural.target_value⟩

def ExpectedG131 : Prop := ∃ C : ℕ, ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  let r := BinomialStructural.target d z τ η
  r.cells ≤ r.work ∧ r.work ≤ C*(binomialTargetInputBits d z τ η+1)^4

example : ExpectedG131 := BinomialStructural.target_input_budget

#print axioms BinomialStructural.budget_chain
#print axioms BinomialStructural.target_budget
#print axioms BinomialStructural.target_input_budget
#print axioms BinomialStructural.target_value
#print axioms BinomialStructural.target_resources

end Tests.MultivarNormUpperContracts
