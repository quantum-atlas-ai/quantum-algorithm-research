import QuantumAlgorithmResearch.LCHSCommutatorScaling.CoefficientError
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Success
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual output under coefficient approximation

The successful corner is compared with the rescaled physical operator. No
continuity of the full phase-absorbing LCU unitary is required, and the actual
approximate circuit supplies its own inverse during amplitude amplification.
Finite-bit parameter generation and elementary-gate synthesis remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G12: approximate coefficients retain the physical output and a positive
actual amplification window, without a supplied solution-norm promise. -/
theorem rescaled_lcu_approximate_physical_output
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I) (d : Fin 3 → ℂ) (δ : ℝ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν)
    (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) (hδ : 0 < δ) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let D := 1 + (|ω| + |a|) / ν
    (∑ j, ‖d j - coeff j‖) ≤ δ → δ ≤ 1 / (2 * D) →
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass d
    let m := staticLchsWindow α (1 / D)
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    0 < α ∧ α ≤ D + δ ∧
    (∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile d V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      Matrix.traceNorm (staticLchsOutputDensity (staticLchsDataBranch 0 y) -
        staticLchsOutputDensity
          (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ 4 * δ * D) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j *
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile d V B 0 i₀ j.val)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S := by
  dsimp only
  intro hcoeff hδD
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
  let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
  let M := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s
  let A := ∑ j, d j • V j
  let ψ := B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀
  let D := 1 + (|ω| + |a|) / ν
  have hD : 0 < D := by dsimp [D]; positivity
  have hτ : 0 < 1 / D := by positivity
  have hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hψ : ‖toEuclidean_fromVec ψ‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec ψ).mp
      (normalized_applyGate hB (normalized_ket i₀))
  have hmass : coefficientMass coeff ≤ D := rescaled_time_mass_bound a ω ν t hν
  have hlow := (rescaled_norm_and_inverse_bound P Q a ω c s
    hP hQ hPP hQQ hPQ hcs).2 ψ
  rw [hψ] at hlow
  change 1 ≤ coefficientMass coeff * ‖toEuclidean_fromVec (M *ᵥ ψ)‖ at hlow
  have hnorm : 1 / D ≤ ‖toEuclidean_fromVec (M *ᵥ ψ)‖ := by
    apply (div_le_iff₀ hD).2
    nlinarith [norm_nonneg (toEuclidean_fromVec (M *ᵥ ψ))]
  have hpert := rescaled_coefficient_perturbation I P Q d coeff hP hQ
  have hop : ‖A - M‖ ≤ δ := by
    dsimp only [A, V, M]
    rw [← rescaled_weighted_sum_eq P Q a ω c s]
    exact hpert.1.trans hcoeff
  have hαupper : coefficientMass d ≤ D + δ := by
    have hdiff := (le_abs_self (coefficientMass d - coefficientMass coeff)).trans
      (hpert.2.trans hcoeff)
    linarith
  have hvec : ‖toEuclidean_fromVec (A *ᵥ ψ - M *ᵥ ψ)‖ ≤ δ := by
    have hh := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (A - M) ψ
    change ‖toEuclidean_fromVec ((A - M) *ᵥ ψ)‖ ≤
      ‖A - M‖ * ‖toEuclidean_fromVec ψ‖ at hh
    rw [Matrix.sub_mulVec, hψ, mul_one] at hh
    exact hh.trans hop
  have hδhalf : δ ≤ (1 / D) / 2 := by
    calc
      δ ≤ 1 / (2 * D) := hδD
      _ = (1 / D) / 2 := by rw [div_div, mul_comm D 2]
  have hnonzero : A *ᵥ ψ ≠ 0 :=
    (static_lchs_output_density_error_of_vector_error
      (M *ᵥ ψ) (A *ᵥ ψ) δ (1 / D) hδ hτ hδhalf hnorm hvec).1
  have hα : 0 < coefficientMass d := by
    by_contra hn
    have hz : coefficientMass d = 0 :=
      le_antisymm (le_of_not_gt hn) (coefficientMass_nonneg d)
    have hd := (coefficientMass_eq_zero_iff d).mp hz
    apply hnonzero
    simp [A, hd]
  have hout := static_lchs_actual_output_and_window_of_operator_error
    I 3 d V B M 0 i₀ δ (1 / D) hα (rescaledUnitaries_unitary P Q hP hQ)
      hB hδ hτ hδhalf hnorm hop
  refine ⟨hα, hαupper, ?_, hout.2⟩
  intro k hp
  have hk := hout.1 k hp
  have hexp : (Real.exp (-a * t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (-a * t)).ne'
  rw [physical_evolution_closed_form I P Q a ω ν t hPP hQQ hPQ hν.ne' hsq,
    Matrix.smul_mulVec, static_lchs_output_density_smul _ _ hexp]
  have hbudget : 4 * δ / (1 / D) = 4 * δ * D := by field_simp
  simpa only [hbudget] using hk

end QuantumAlgorithmResearch.LCHSCommutatorScaling
