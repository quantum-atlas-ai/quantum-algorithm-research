import QuantumAlgorithmResearch.TrotterDissipation.RationalHardFamily
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Independent complete rational-family contract and actual fixed-time physical
consumers. These tests do not assert a preparation-oracle query lower bound. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterRationalHardFamily
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling QuantumAlgorithmResearch.TrotterDissipation

def G102 : Prop :=
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (m : ℕ),
    2 ≤ m →
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    let a := rationalHardFamilyA m
    let ω := rationalHardFamilyOmega m
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let κfam := ((ω : ℝ) + (a : ℝ)) / ν
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius ((a : ℝ) * Real.sin 1)
    let M := physicalEvolutionEquiv P Q (a : ℝ) (ω : ℝ) 1
    0 < a ∧ a < ω ∧ ν = 1 ∧ κfam = (m : ℝ) ∧
      3 * (m : ℝ) / 8 ≤ R ∧
      9 * (m : ℝ) ^ 2 / 64 ≤ conditionNumber M) ∧
  (∀ (m : ℕ), 2 ≤ m →
    9 * (m : ℝ) ^ 2 / 64 ≤
      conditionNumber
        (physicalEvolutionEquiv PauliX PauliZ
          (rationalHardFamilyA m : ℝ) (rationalHardFamilyOmega m : ℝ) 1))

example : G102 := rational_hard_family
#print axioms QuantumAlgorithmResearch.TrotterDissipation.rational_hard_family

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not
private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose
private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- The least permitted integer yields the literal rational parameters 3/4
and 5/4, actual frequency one, and family parameter two. -/
theorem minimal_parameter_data :
    rationalHardFamilyA 2 = (3 / 4 : ℚ) ∧
    rationalHardFamilyOmega 2 = (5 / 4 : ℚ) ∧
    (let a := (rationalHardFamilyA 2 : ℝ)
     let ω := (rationalHardFamilyOmega 2 : ℝ)
     let ν := Real.sqrt (ω ^ 2 - a ^ 2)
     ν = 1 ∧ (ω + a) / ν = 2) := by
  norm_num [rationalHardFamilyA, rationalHardFamilyOmega]

/-- The generic layer is consumed at the least legal physical parameters,
with no separately assumed radius or condition-number certificate. -/
theorem minimal_actual_target :
    (3 / 4 : ℝ) ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius ((3 / 4) * Real.sin 1) ∧
    (9 / 16 : ℝ) ≤ conditionNumber
      (physicalEvolutionEquiv PauliX PauliZ (3 / 4) (5 / 4) 1) := by
  have h := (show G102 from rational_hard_family).1 Bool PauliX PauliZ 2
    (by decide) x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
  norm_num [rationalHardFamilyA, rationalHardFamilyOmega] at h
  exact h

/-- The unconditional Pauli consumer gives a nontrivial lower bound for the
actual attenuated exponential at a fixed rational time. -/
theorem large_actual_condition :
    9 ≤ conditionNumber
      (physicalEvolutionEquiv PauliX PauliZ (63 / 16) (65 / 16) 1) := by
  have h := (show G102 from rational_hard_family).2 8 (by decide)
  norm_num [rationalHardFamilyA, rationalHardFamilyOmega] at h
  exact h

/-- Neither excluded integer is a strictly dissipative legal family member;
totalized rational inversion at zero does not provide an extra valid case. -/
theorem excluded_parameter_boundary :
    ¬ (0 < rationalHardFamilyA 0 ∧
      rationalHardFamilyA 0 < rationalHardFamilyOmega 0) ∧
    ¬ (0 < rationalHardFamilyA 1 ∧
      rationalHardFamilyA 1 < rationalHardFamilyOmega 1) := by
  norm_num [rationalHardFamilyA]

#print axioms minimal_parameter_data
#print axioms minimal_actual_target
#print axioms large_actual_condition
#print axioms excluded_parameter_boundary

end Qatlib.Tests.TrotterRationalHardFamily
