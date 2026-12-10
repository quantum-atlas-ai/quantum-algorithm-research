import QuantumAlgorithmResearch.LCHSCommutatorScaling.Circuit
import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! # Coherent output of the actual rescaled LCU program

The initial label branch is the rescaled polynomial applied to the supplied
input, divided by its coefficient mass. Every successful input-dependent
amplification round preserves that normalized data density. This conditional
statement supplies no uniform lower bound on success probability.
-/
set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Matrix.Norms.L2Operator

/-- G6: actual coherent branch and output density for arbitrary input preparation. -/
theorem rescaled_lcu_actual_output
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω c s : ℝ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ)
    (hα : 0 < coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s)) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass coeff
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    (staticLchsDataBranch 0
      (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ 0) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) =
      ((α : ℂ)⁻¹) • (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ∧
    (∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      staticLchsOutputDensity (staticLchsDataBranch 0 y) =
        staticLchsOutputDensity (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) := by
  dsimp only
  have hV := rescaledUnitaries_unitary P Q hP hQ
  have hsum :
      (∑ j : Fin 3,
        (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j /
          (coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) : ℂ)) •
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j) =
      ((coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) : ℂ)⁻¹) •
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s := by
    rw [← rescaled_weighted_sum_eq P Q a ω c s, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hαC : (coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) : ℂ) ≠ 0 := by
    exact_mod_cast hα.ne'
  constructor
  · have hraw := static_lchs_initial_data_branch_raw I 3
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) B 0 i₀ hα hV hB
    simpa only [rescaled_weighted_sum_eq] using hraw
  · intro k hp
    have hd := static_lchs_actual_postselected_density_invariant I 3
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) B 0 i₀ k hα hV hB hp
    rw [hsum, Matrix.smul_mulVec,
      static_lchs_output_density_smul _ _ (inv_ne_zero hαC)] at hd
    exact hd

end QuantumAlgorithmResearch.LCHSCommutatorScaling
