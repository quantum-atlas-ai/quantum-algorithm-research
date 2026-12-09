import QuantumAlgorithmResearch.LCHSCommutatorScaling.Bounds
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Consumers
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Evolution
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.BornMetrics.EventProbability
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Uniform success for the actual rescaled three-term circuit

This exact-matrix result keeps the structural gap explicit. It asserts neither
an elementary-gate synthesis nor a finite-bit implementation of real parameters.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G9: no exponentially small output-norm promise is required. -/
theorem rescaled_lcu_time_uniform_success
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let D := 1 + (|ω| + |a|) / ν
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    1 / D ^ 4 ≤
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ 0)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S := by
  dsimp only
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
  let α := coefficientMass coeff
  let D := 1 + (|ω| + |a|) / ν
  let ψ := B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀
  let v := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ ψ
  have hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hψ : ‖toEuclidean_fromVec ψ‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec ψ).mp
      (normalized_applyGate hB (normalized_ket i₀))
  have hl := (rescaled_norm_and_inverse_bound P Q a ω c s hP hQ hPP hQQ hPQ hcs).2 ψ
  rw [hψ] at hl
  change 1 ≤ α * ‖toEuclidean_fromVec v‖ at hl
  have hα0 : 0 ≤ α := coefficientMass_nonneg coeff
  have hv0 : 0 ≤ ‖toEuclidean_fromVec v‖ := norm_nonneg _
  have hα : 0 < α := by
    by_contra hn
    have hz : α = 0 := le_antisymm (le_of_not_gt hn) hα0
    rw [hz, zero_mul] at hl
    norm_num at hl
  have hD : 0 < D := by dsimp [D]; positivity
  have hαD : α ≤ D := rescaled_time_mass_bound a ω ν t hν
  have hv : 1 / D ≤ ‖toEuclidean_fromVec v‖ := by
    apply (div_le_iff₀ hD).2
    nlinarith
  have hbranch : 1 / D ^ 2 ≤ ‖toEuclidean_fromVec v‖ / α := by
    calc
      1 / D ^ 2 = (1 / D) / D := by rw [div_div, pow_two]
      _ ≤ ‖toEuclidean_fromVec v‖ / D := div_le_div_of_nonneg_right hv hD.le
      _ ≤ ‖toEuclidean_fromVec v‖ / α := div_le_div_of_nonneg_left hv0 hα hαD
  have hmass := (rescaled_lcu_actual_output I P Q B a ω c s i₀ hP hQ hB hα).1
  let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
  let y := Run (preparedMark S)
    (staticLchsCompile coeff (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) B 0 i₀ 0) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
  have hp : Qatlib.Foundations.PureStateMath.MeasureProb y S = (‖toEuclidean_fromVec v‖ / α) ^ 2 := by
    rw [static_lchs_label_probability, hmass, measureProb_smul]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
    have hvnorm : Qatlib.Foundations.PureStateMath.MeasureProb v Finset.univ = ‖toEuclidean_fromVec v‖ ^ 2 := by
      rw [norm_toEuclidean_fromVec_sq]
      rfl
    change α⁻¹ ^ 2 * Qatlib.Foundations.PureStateMath.MeasureProb v Finset.univ = _
    rw [hvnorm]
    ring
  change 1 / D ^ 4 ≤ Qatlib.Foundations.PureStateMath.MeasureProb y S
  rw [hp]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / D ^ 2) hbranch 2
  simpa only [div_pow, one_pow, ← pow_mul] using h

/-- G10: actual successful output equals the normalized physical exponential output. -/
theorem rescaled_lcu_physical_output
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    ∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      staticLchsOutputDensity (staticLchsDataBranch 0 y) =
        staticLchsOutputDensity
          (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀)) := by
  dsimp only
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
  let α := coefficientMass coeff
  let ψ := B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀
  let v := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ ψ
  have hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hψ : ‖toEuclidean_fromVec ψ‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec ψ).mp
      (normalized_applyGate hB (normalized_ket i₀))
  have hl := (rescaled_norm_and_inverse_bound P Q a ω c s hP hQ hPP hQQ hPQ hcs).2 ψ
  rw [hψ] at hl
  change 1 ≤ α * ‖toEuclidean_fromVec v‖ at hl
  have hα0 : 0 ≤ α := coefficientMass_nonneg coeff
  have hv0 : 0 ≤ ‖toEuclidean_fromVec v‖ := norm_nonneg _
  have hα : 0 < α := by
    by_contra hn
    have hz : α = 0 := le_antisymm (le_of_not_gt hn) hα0
    rw [hz, zero_mul] at hl
    norm_num at hl
  intro k hp
  have hd := (rescaled_lcu_actual_output I P Q B a ω c s i₀ hP hQ hB hα).2 k hp
  rw [hd, physical_evolution_closed_form I P Q a ω ν t hPP hQQ hPQ hν.ne' hsq,
    Matrix.smul_mulVec]
  have hexp : (Real.exp (-a * t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (-a * t)).ne'
  rw [static_lchs_output_density_smul _ _ hexp]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
