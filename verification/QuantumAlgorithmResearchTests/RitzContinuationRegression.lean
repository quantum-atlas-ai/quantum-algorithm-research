import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricSelectorMiddle
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeneralAccessResources
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ControlledConstAdd
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellZeroRitz
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Checkpoint consumers: actual words, original zero-shift target and all-N
costs. No assertion of the still-unfinished full selector or alias packer. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.Continuation
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem complete_stopping_matrix :
    ∀ (I K : Type) (m b : ℕ) (A : Fin m → Matrix I K ℂ),
    ((2 : ℂ)^(m*b))⁻¹ •
      (∑ x : Reg (m*b), Fin.lastCases 0 A (GeometricCoinLaw.stop m b x)) =
        ∑ j : Fin m, (GeometricStoppingLaw.ratio (2^b)^j.val*
          (((2^b : ℕ) : ℂ))⁻¹) • A j :=
  fun _ _ => GeometricCoinLaw.raw_matrix_omitted_zero

example (w C : ℕ) (control : Bool) (x y : Reg w) :
    Run 1 (reflectionCompile (ControlledConstAdd.steps w C))
      (Qatlib.Foundations.PureStateMath.Ket (ControlledConstAdd.input w control x y)) =
      Qatlib.Foundations.PureStateMath.Ket (ControlledConstAdd.input w control x
        (fun j => y j ^^ ControlledConstAdd.apply w C control x j)) :=
  ControlledConstAdd.basis w C control x y

example (w C : ℕ) (control : Bool) (x : Reg w) :
    ControlledConstAdd.apply w (ControlledConstAdd.inverseConstant w C) control
      (ControlledConstAdd.apply w C control x) = x :=
  ControlledConstAdd.apply_inverse_left w C control x

example (w C : ℕ) (x : Reg w) : ControlledConstAdd.apply w C false x = x :=
  ControlledConstAdd.apply_false w C x

example (C : ℕ) (control : Bool) (x : Reg 0) :
    ControlledConstAdd.apply 0 C control x = x := by
  funext i
  exact Fin.elim0 i

private theorem complete_all_size_cost :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    GateCount (reflectionCompile (q1MassFreshGeneralSteps N p)) ≤
        2^73*(N.size+p+129)^7 ∧
      q1MassFreshGeneralWidth N p ≤ 2^68*(N.size+p+129)^7 :=
  q1_mass_fresh_D_polynomial_resources_all_sizes

example (p : ℕ) :
    GateCount (reflectionCompile (q1MassFreshGeneralSteps 3 p)) ≤
        2^73*(Nat.size 3+p+129)^7 ∧
      q1MassFreshGeneralWidth 3 p ≤ 2^68*(Nat.size 3+p+129)^7 :=
  q1_mass_fresh_D_polynomial_resources_all_sizes 3 p

/-- The original natural-coordinate correction, with the independently
regularized Greens and original geometric interpolation, has this identity. -/
private theorem complete_original_zero_ritz :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
      (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    WeightedCellZeroGreen.green (2*N) (WeightedCellZeroRitz.paired a)-
      q1GridInterpolation N*((2 : ℂ) • WeightedCellZeroGreen.green N a)*
        (q1GridInterpolation N)ᴴ =
      WeightedCellZeroGreen.meanZeroProjector (2*N)*
        (WeightedCellZeroRitz.naturalOdd N*
          Matrix.diagonal (fun c => 1/(2*(a c : ℂ)))*
          (WeightedCellZeroRitz.naturalOdd N)ᴴ)*
        WeightedCellZeroGreen.meanZeroProjector (2*N) :=
  WeightedCellZeroRitz.natural_correction

#print axioms GeometricSelector.prepare_basis
#print axioms GeometricSelector.middle_action
#print axioms GeometricCoinLaw.raw_matrix_omitted_zero
#print axioms q1_mass_fresh_D_polynomial_resources_all_sizes
#print axioms ControlledConstAdd.basis
#print axioms ControlledConstAdd.apply_inverse_left
#print axioms WeightedCellZeroRitz.natural_correction
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.Continuation
