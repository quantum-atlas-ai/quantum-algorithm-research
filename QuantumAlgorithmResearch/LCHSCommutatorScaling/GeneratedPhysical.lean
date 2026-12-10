import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedCoefficients
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalConsumers
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The same paid numerical word now starts from the original rational physical
parameters. No accuracy, positive-mass or output-gap certificate is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G27: automatic parameters discharge the actual circuit error budget. -/
theorem rational_generated_physical_consumer :
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω t ε : ℚ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let coeff := rationalGeneratedCoefficients a ω t ε
    let c' := coeff.1
    let h' := coeff.2.1
    let d' := coeff.2.2
    let b := rationalGeneratedPrepareBits a ω ε
    let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
    let δ := rationalRescaledCoefficientError a ω
      (Real.cos (ν * t)) (Real.sin (ν * t) / ν) c' h' d'
    let w := rationalRescaledWeights c' h' d'
    let β : ℝ := (rationalWeightMass w : ℚ)
    let η := δ + 128 * β / (2 : ℝ) ^ b
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c' h' d')
      (rationalRescaledUnitaries P Q))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let word := fun r => rationalRescaledAAWord I c' h' d' b i₀ r
    let y := fun r => ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T (word r))
      (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
    let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
    let m := staticLchsWindow β (1 / D)
    η ≤ 1 / (2 * D) ∧ 4 * η * D ≤ (ε : ℝ) ∧
    0 < β ∧ β ≤ D + δ ∧ 0 < m ∧ (m : ℝ) ≤ 2 * D * (D + δ) + 1 ∧
    1 / (16 * D ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (y 0) S ∧
    (∀ r : ℕ,
      Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedCircuitValid (word r) ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedDataQueries (word r) = 2 * r + 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedInputQueries (word r) = 2 * r + 1 ∧
      Qatlib.Concepts.LchsSimulation.StaticLchs.preparedFixedGates (word r) = 10 * r + 4 ∧
      (0 < Qatlib.Foundations.PureStateMath.MeasureProb (y r) S →
        Matrix.traceNorm
          (staticLchsOutputDensity (fun i => y r (none, i)) -
            staticLchsOutputDensity
              (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix I I ℂ) +
                Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j * Qatlib.Foundations.PureStateMath.MeasureProb (y j.val) S := by
  intro I _ _ P Q B a ω t ε i₀ hP hQ hPP hQQ hPQ hB ha haω hε hε1
  dsimp only
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let R : ℝ := rationalFamilyRadius a ω
  let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
  let c := rationalGeneratedCoefficients a ω t ε
  let b := rationalGeneratedPrepareBits a ω ε
  let δ := rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
    (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν) c.1 c.2.1 c.2.2
  let β : ℝ := rationalWeightMass (rationalRescaledWeights c.1 c.2.1 c.2.2)
  let η := δ + 128 * β / (2 : ℝ) ^ b
  obtain ⟨_, _, _, hν, hνsq, _, _, _⟩ :=
    rational_frequency_actual_bounds_and_precision a ω ha haω
  obtain ⟨hR1, hDR, hδ⟩ := rational_generated_coefficient_error a ω t ε ha haω hε hε1
  change 1 ≤ R at hR1
  change D ≤ R at hDR
  change δ ≤ (ε : ℝ) / (8 * R) at hδ
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hD : 0 < D := by dsimp [D]; positivity
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hδ0 : 0 ≤ δ := by dsimp [δ, rationalRescaledCoefficientError]; positivity
  have hβ0 : 0 ≤ β := by
    rw [show β = coefficientMass (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
      from rational_rescaled_mass_eq _ _ _]
    exact coefficientMass_nonneg _
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hpert := (rational_rescaled_coefficient_perturbation I P Q (a : ℝ) (ω : ℝ)
    (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
    c.1 c.2.1 c.2.2 hP hQ).2
  have hmass := rescaled_time_mass_bound (a : ℝ) (ω : ℝ) ν (t : ℝ) hν
  have hβupper : β ≤ D + δ := by
    have hh := (le_abs_self _).trans hpert
    change β - _ ≤ δ at hh
    change _ ≤ D at hmass
    linarith
  have hδ1 : δ ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * R)).mp hδ
    nlinarith
  have hβR : β ≤ R + 1 := by linarith
  have hbits : 1024 * R * (R + 1) / (ε : ℝ) ≤ (2 : ℝ) ^ b := by
    have hh := (Rat.cast_le (K := ℝ)).mpr
      (rational_precision_bits_bound
        (1024 * rationalFamilyRadius a ω * (rationalFamilyRadius a ω + 1) / ε))
    push_cast at hh
    exact hh
  have hprep : 128 * β / (2 : ℝ) ^ b ≤ (ε : ℝ) / (8 * R) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := (div_le_iff₀ hεR).mp hbits
    have hb := mul_le_mul_of_nonneg_right hβR hR.le
    nlinarith
  have hη : η ≤ (ε : ℝ) / (4 * R) := by
    change δ + 128 * β / (2 : ℝ) ^ b ≤ _
    calc
      _ ≤ (ε : ℝ) / (8 * R) + (ε : ℝ) / (8 * R) := add_le_add hδ hprep
      _ = _ := by ring
  have hout : 4 * η * D ≤ (ε : ℝ) := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * R)).mp hη
    have hd := mul_le_mul_of_nonneg_left hDR (by positivity : 0 ≤ 4 * η)
    nlinarith
  have hbudget : η ≤ 1 / (2 * D) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  have hc := rational_rescaled_physical_consumer I P Q B (a : ℝ) (ω : ℝ) ν (t : ℝ)
    c.1 c.2.1 c.2.2 b i₀ hP hQ hPP hQQ hPQ hB hν hνsq hbudget
  obtain ⟨hβpos, hβbound, hmpos, hmbound, hp0, hr, havg⟩ := hc
  refine ⟨hbudget, hout, hβpos, hβbound, hmpos, hmbound, hp0, ?_, havg⟩
  intro r
  obtain ⟨hv, hd, hi, hf, he⟩ := hr r
  exact ⟨hv, hd, hi, hf, fun hp => (he hp).trans hout⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
