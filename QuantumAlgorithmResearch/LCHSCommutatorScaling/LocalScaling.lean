import QuantumAlgorithmResearch.MultivarQsp.EncodingCore.PositiveCoefficientScaling
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Evolution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Circuit
import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore

/-! Fair normalization comparison for the explicit dissipative family.
An actual finite local word is unchanged by a positive common rational factor.
For exact real coefficients the physical exponential's attenuation likewise
cancels in the actual normalized LCU and its full amplification circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical BigOperators

private theorem weight_tail_scale {k : ℕ} (w : Option (Fin k) → ℚ)
    (u : ℚ) (j : Fin k) :
    rationalWeightTail (fun a => u * w a) j = u * rationalWeightTail w j := by
  simp [rationalWeightTail, mul_add, Finset.mul_sum, mul_ite]

private theorem weight_ratio_scale {k : ℕ} (w : Option (Fin k) → ℚ)
    (u : ℚ) (hu : u ≠ 0) (j : Fin k) :
    rationalWeightRatio (fun a => u * w a) j = rationalWeightRatio w j := by
  unfold rationalWeightRatio
  rw [weight_tail_scale, mul_div_mul_left _ _ hu]

private theorem rescaled_weights_scale (c h d u : ℚ) (hu : 0 < u) :
    rationalRescaledWeights (u * c) (u * h) (u * d) =
      fun j => u * rationalRescaledWeights c h d j := by
  funext j
  cases j with
  | none => simp [rationalRescaledWeights, abs_mul, abs_of_pos hu]
  | some j => fin_cases j <;> simp [rationalRescaledWeights, abs_mul, abs_of_pos hu]

private theorem label_gate_data_scale (c h d u : ℚ) (hu : 0 < u) (b : ℕ) (j : Fin 2) :
    rationalThreeLabelGateData (rationalRescaledWeights (u*c) (u*h) (u*d)) b j =
      rationalThreeLabelGateData (rationalRescaledWeights c h d) b j := by
  rw [rescaled_weights_scale c h d u hu]
  simp only [rationalThreeLabelGateData, weight_ratio_scale _ _ hu.ne']

private theorem real_sign_scale (x u : ℚ) (hu : 0 < u) :
    rationalRealSignPhase (u * x) = rationalRealSignPhase x := by
  have hn : u * x < 0 ↔ x < 0 := by
    rw [mul_neg_iff]
    simp [hu, not_lt_of_ge hu.le]
  simp only [rationalRealSignPhase, hn]

private theorem imag_sign_scale (x u : ℚ) (hu : 0 < u) :
    rationalImagSignPhase (u * x) = rationalImagSignPhase x := by
  have hn : u * x < 0 ↔ x < 0 := by
    rw [mul_neg_iff]
    simp [hu, not_lt_of_ge hu.le]
  simp only [rationalImagSignPhase, mul_eq_zero, hu.ne', false_or,
    hn]

private theorem select_phase_table_scale (c h d u : ℚ) (hu : 0 < u) :
    rationalSelectPhaseTable (u*c) (u*h) (u*d) = rationalSelectPhaseTable c h d := by
  funext x y
  simp only [rationalSelectPhaseTable, real_sign_scale _ u hu, imag_sign_scale _ u hu]

private theorem select_phase_matrix_scale (n : ℕ) (c h d u : ℚ) (hu : 0 < u) :
    localSelectMatrix (n := n) (.phase (u*c) (u*h) (u*d)) =
      localSelectMatrix (.phase c h d) := by
  funext x y
  simp only [localSelectMatrix, select_phase_table_scale c h d u hu]

theorem localPhysicalPrepareWord_positive_scale (n : ℕ) (c h d u : ℚ)
    (b : ℕ) (hu : 0 < u) :
    localPhysicalPrepareWord n (u*c) (u*h) (u*d) b = localPhysicalPrepareWord n c h d b := by
  simp only [localPhysicalPrepareWord, label_gate_data_scale c h d u hu]

theorem localPhysicalSelectWord_positive_scale (n : ℕ) (p q : Fin n → Fin 4)
    (c h d u : ℚ) (hu : 0 < u) :
    localPhysicalSelectWord n p q (u*c) (u*h) (u*d) = localPhysicalSelectWord n p q c h d := by
  simp only [localPhysicalSelectWord, localPauliSelectCodes, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, select_phase_matrix_scale n c h d u hu]

theorem localPhysicalLCUWord_positive_scale (n : ℕ) (p q : Fin n → Fin 4)
    (c h d u : ℚ) (b : ℕ) (hu : 0 < u) :
    localPhysicalLCUWord n p q (u*c) (u*h) (u*d) b = localPhysicalLCUWord n p q c h d b := by
  simp only [localPhysicalLCUWord, localPhysicalPrepareWord_positive_scale n c h d u b hu,
    localPhysicalSelectWord_positive_scale n p q c h d u hu]

/-- G48: the same finite tables, inverse words, output and resource counters
are used after any positive common scaling of the rational coefficients. -/
theorem local_physical_word_positive_scale :
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (c h d u : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ),
      0 < u →
      let scaled := localPhysicalAAWord n p q (u * c) (u * h) (u * d) b i₀ r
      let plain := localPhysicalAAWord n p q c h d b i₀ r
      scaled = plain ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount scaled = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount plain ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount scaled = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount plain ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O scaled *ᵥ ψ = Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O plain *ᵥ ψ) := by
  intro n p q c h d u b i₀ r hu
  have hw : localPhysicalAAWord n p q (u*c) (u*h) (u*d) b i₀ r =
      localPhysicalAAWord n p q c h d b i₀ r := by
    simp only [localPhysicalAAWord, localPhysicalLCUWord_positive_scale n p q c h d u b hu]
  dsimp only
  refine ⟨hw, congrArg adjointQueryCount hw, congrArg adjointGateCount hw, ?_⟩
  intro O ψ
  rw [hw]

/-- Exact positive scaling preserves the entire known-input amplification
circuit, including the forward and adjoint calls and source/mark order. -/
theorem staticLchsCompile_positive_scale {I : Type} [Fintype I] [DecidableEq I] {N : ℕ}
    (c : Fin N → ℂ) (V : Fin N → Matrix I I ℂ) (B : Matrix I I ℂ)
    (j₀ : Fin N) (i₀ : I) (r : ℕ) (u : ℝ) (hu : 0 < u) :
    staticLchsCompile (fun j => (u : ℂ) * c j) V B j₀ i₀ r =
      staticLchsCompile c V B j₀ i₀ r := by
  have hs := coefficient_lcu_positive_scale (Fin N) I c V j₀ u hu
  unfold staticLchsCompile
  congr 1
  funext g
  cases g <;> simp only [hs.2.1, hs.2.2.1]

/-- The coefficients of the original physical matrix exponential give exactly
the same normalized LCU and complete amplification circuit as the rescaled
coefficients. This uses the real exponential itself, with no rationality claim. -/
theorem physical_normalized_lcu_baseline
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : ν ≠ 0) (hsq : ν^2 = ω^2 - a^2) :
    let c := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν*t)) (Real.sin (ν*t)/ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let physical := fun j => (Real.exp (-a*t) : ℂ) * c j
    (∑ j : Fin 3, physical j • V j) =
      NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) ∧
    coefficientLCUUnitary physical V 0 = coefficientLCUUnitary c V 0 ∧
    (∀ r : ℕ, staticLchsCompile physical V B 0 i₀ r = staticLchsCompile c V B 0 i₀ r) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [physical_evolution_closed_form I P Q a ω ν t hPP hQQ hPQ hν hsq,
      ← rescaled_weighted_sum_eq P Q a ω (Real.cos (ν*t)) (Real.sin (ν*t)/ν),
      Finset.smul_sum]
    simp only [mul_smul]
  · exact (coefficient_lcu_positive_scale (Fin 3) I _ _ 0 (Real.exp (-a*t))
      (Real.exp_pos _)).2.2.2
  · intro r
    exact staticLchsCompile_positive_scale _ _ B 0 i₀ r (Real.exp (-a*t)) (Real.exp_pos _)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
