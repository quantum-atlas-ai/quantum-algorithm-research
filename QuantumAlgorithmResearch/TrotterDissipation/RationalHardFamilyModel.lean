module

public import QuantumAlgorithmResearch.TrotterDissipation.StructuredLCHSModel
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-!
# Rational physical instances with large actual condition number

The two rational parameters have physical frequency exactly one. At the fixed
rational time one, their actual exponential target has condition number at
least a quadratic function of the family parameter. The second layer uses the
existing one-qubit Pauli matrices, without a supplied structural certificate.
This specification is a physical-instance statement, not an oracle-query
lower bound or a claim about the cost of implementing the target.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation

/-- Rational damping parameter for the fixed-time physical family. -/
def rationalHardFamilyA (m : ℕ) : ℚ :=
  ((m : ℚ) - (m : ℚ)⁻¹) / 2

/-- Rational Hamiltonian parameter for the fixed-time physical family. -/
def rationalHardFamilyOmega (m : ℕ) : ℚ :=
  ((m : ℚ) + (m : ℚ)⁻¹) / 2

/-- Legal rational parameters and a lower bound on the condition number of the
actual exponential, including an unconditional one-qubit physical consumer. -/
def RationalHardFamilySpecification : Prop :=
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

end QuantumAlgorithmResearch.TrotterDissipation
