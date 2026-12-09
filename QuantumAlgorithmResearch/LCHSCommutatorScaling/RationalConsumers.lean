import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplification
import QuantumAlgorithmResearch.MultivarQsp.EncodingCore.RationalWeightBitWidth
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Physical consumers of the actual finite rational preparation

The oscillatory inverse supplies the target gap. Positive numerical mass is
derived from this gap and the coefficient budget, rather than promised by the
caller. All later amplification uses the same generated numerical operator.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- A sufficiently accurate rational table cannot have zero mass. -/
theorem rational_rescaled_mass_from_gap
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (c' h' d' : ℚ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν)
    (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (he : rationalRescaledCoefficientError a ω (Real.cos (ν * t))
      (Real.sin (ν * t) / ν) c' h' d' ≤ 1 / (2 * (1 + (|ω| + |a|) / ν))) :
    0 < (rationalWeightMass (rationalRescaledWeights c' h' d') : ℝ) ∧
    (rationalWeightMass (rationalRescaledWeights c' h' d') : ℝ) ≤
      1 + (|ω| + |a|) / ν + rationalRescaledCoefficientError a ω
        (Real.cos (ν * t)) (Real.sin (ν * t) / ν) c' h' d' := by
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let M := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s
  let ψ := B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀
  let coeff := rationalRescaledCoefficients c' h' d'
  let β : ℝ := rationalWeightMass (rationalRescaledWeights c' h' d')
  let δ := rationalRescaledCoefficientError a ω c s c' h' d'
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
  have hm : coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) ≤ D :=
    rescaled_time_mass_bound a ω ν t hν
  have hi := (rescaled_norm_and_inverse_bound P Q a ω c s
    hP hQ hPP hQQ hPQ hcs).2 ψ
  rw [hψ] at hi
  have hlower : 1 / D ≤ ‖toEuclidean_fromVec (M *ᵥ ψ)‖ := by
    apply (div_le_iff₀ hD).2
    change 1 ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) *
      ‖toEuclidean_fromVec (M *ᵥ ψ)‖ at hi
    nlinarith [norm_nonneg (toEuclidean_fromVec (M *ᵥ ψ))]
  have hp := rational_rescaled_coefficient_perturbation I P Q a ω c s c' h' d' hP hQ
  have hβeq : β = coefficientMass coeff := rational_rescaled_mass_eq c' h' d'
  have hβ0 : 0 ≤ β := by rw [hβeq]; exact coefficientMass_nonneg coeff
  have hβupper : β ≤ D + δ := by
    have hd := (le_abs_self _).trans hp.2
    change β - coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) ≤ δ at hd
    linarith
  refine ⟨?_, hβupper⟩
  by_contra hn
  have hβzero : β = 0 := le_antisymm (le_of_not_gt hn) hβ0
  have hz : coefficientMass coeff = 0 := hβeq.symm.trans hβzero
  have hc := (coefficientMass_eq_zero_iff coeff).mp hz
  have hsum : (∑ j, coeff j • rationalRescaledUnitaries P Q j) = 0 := by
    exact Finset.sum_eq_zero fun j _ => by rw [hc j, zero_smul]
  have hop : ‖M‖ ≤ δ := by
    have h := hp.1
    change ‖(∑ j, coeff j • rationalRescaledUnitaries P Q j) - M‖ ≤ δ at h
    simpa only [hsum, zero_sub, norm_neg] using h
  have hv := l2_norm_mulVec_fromVec_le M ψ
  rw [hψ, mul_one] at hv
  have hvδ := hlower.trans (hv.trans hop)
  have hδhalf : δ ≤ (1 / D) / 2 := by
    change δ ≤ 1 / (2 * D) at he
    simpa only [div_div, mul_comm D 2] using he
  linarith

/-- The very numerical PREPARE data consumed here have two pairs, a paid
bisection count, and explicit small integer encodings. -/
theorem rational_rescaled_generated_data_bitwidth (c h d : ℚ) (b : ℕ) :
    let w := rationalRescaledWeights c h d
    (rationalWeightData w b).length = 2 ∧ rationalWeightComparisons w b = 4 * b ∧
    ∀ cs ∈ rationalWeightData w b,
      ∃ C S D : ℕ, 0 < D ∧ D ≤ 5 * 4 ^ b ∧ C ≤ D ∧ S ≤ D ∧
        cs = ((C : ℚ) / D, (S : ℚ) / D) ∧
        Nat.size D ≤ 2 * b + 3 ∧ Nat.size C ≤ 2 * b + 3 ∧ Nat.size S ≤ 2 * b + 3 := by
  dsimp only
  have hw : ∀ j, 0 ≤ rationalRescaledWeights c h d j := by
    intro j
    cases j with
    | none => exact abs_nonneg _
    | some j => fin_cases j <;> exact abs_nonneg _
  have hd := rational_weight_data_ranges_and_actual_comparisons
    2 b (rationalRescaledWeights c h d) hw
  exact ⟨hd.2.1, hd.2.2, fun cs hcs => rational_weight_data_actual_bit_width _ b cs hcs⟩

/-- G21: the generated rational word prepares the physical conditional state,
with its success, error and paid amplification expressed on the same run. -/
theorem rational_rescaled_physical_consumer :
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (c' h' d' : ℚ) (b : ℕ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let D := 1 + (|ω| + |a|) / ν
    let δ := rationalRescaledCoefficientError a ω
      (Real.cos (ν * t)) (Real.sin (ν * t) / ν) c' h' d'
    let w := rationalRescaledWeights c' h' d'
    let β : ℝ := (rationalWeightMass w : ℚ)
    let η := δ + 128 * β / (2 : ℝ) ^ b
    η ≤ 1 / (2 * D) →
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c' h' d')
      (rationalRescaledUnitaries P Q))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let word := fun r => rationalRescaledAAWord I c' h' d' b i₀ r
    let y := fun r => ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T (word r))
      (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
    let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
    let m := staticLchsWindow β (1 / D)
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
              (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
                Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ 4 * η * D)) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j * Qatlib.Foundations.PureStateMath.MeasureProb (y j.val) S := by
  intro I _ _ P Q B a ω ν t c' h' d' b i₀ hP hQ hPP hQQ hPQ hB hν hsq
  dsimp only
  intro hbudget
  let D := 1 + (|ω| + |a|) / ν
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let δ := rationalRescaledCoefficientError a ω c s c' h' d'
  let w := rationalRescaledWeights c' h' d'
  let β : ℝ := rationalWeightMass w
  let η := δ + 128 * β / (2 : ℝ) ^ b
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c' h' d')
    (rationalRescaledUnitaries P Q))
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let A := evaluate O (rationalWeightLCUWord I w b)
  let C := A * T
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  let word := fun r => rationalRescaledAAWord I c' h' d' b i₀ r
  let y := fun r => ApplyGate (evaluatePrepared O T (word r)) (Qatlib.Foundations.PureStateMath.Ket (none, i₀))
  let m := staticLchsWindow β (1 / D)
  have hD1 : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hν.le)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hβ0 : 0 ≤ β := by
    dsimp [β, w]
    rw [rational_rescaled_mass_eq]
    exact coefficientMass_nonneg _
  have hδ0 : 0 ≤ δ := by dsimp [δ, rationalRescaledCoefficientError]; positivity
  have hδle : δ ≤ η := le_add_of_nonneg_right (by positivity)
  have hδbudget : δ ≤ 1 / (2 * D) := hδle.trans hbudget
  obtain ⟨hβ, hβupper⟩ := rational_rescaled_mass_from_gap I P Q B a ω ν t c' h' d' i₀
    hP hQ hPP hQQ hPQ hB hν hsq hδbudget
  change 0 < β at hβ
  change β ≤ D + δ at hβupper
  have hβrat : 0 < rationalWeightMass w := by
    exact_mod_cast (show (0 : ℝ) < (rationalWeightMass w : ℝ) from hβ)
  have hη : 0 < η := add_pos_of_nonneg_of_pos hδ0 (by positivity)
  have henc := (rational_rescaled_actual_block_encoding I P Q a ω c s c' h' d' b
    hP hQ hβ).2.2.2.2.2
  have hout := actual_block_physical_amplification I (Option (Fin 2)) P Q B A
    a ω ν t β η none i₀ hP hQ hPP hQQ hPQ hB hν hsq hη henc hbudget
  obtain ⟨hm, hmb, hprob, houtput, havg⟩ := hout
  have hword := fun r => rational_rescaled_expanded_amplification I P Q B c' h' d' b i₀ r
    hP hQ hB hβrat
  have hy (r : ℕ) : y r =
      Run (preparedMark S) (preparedAACircuit C (none, i₀) r) (Qatlib.Foundations.PureStateMath.Ket (none, i₀)) :=
    (hword r).2.2.2.2.2
  have hmb' : (m : ℝ) ≤ 2 * D * (D + δ) + 1 := by
    have hm' : (m : ℝ) ≤ 2 * β * D + 1 := hmb
    have hh := mul_le_mul_of_nonneg_left hβupper (show 0 ≤ 2 * D by positivity)
    nlinarith
  have hδD : δ ≤ D := by
    apply hδbudget.trans
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    nlinarith
  have hβD : β ≤ 2 * D := by linarith
  have hden : 2 * β * D ≤ 4 * D ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hβD hD.le]
  have hrecip : 1 / (4 * D ^ 2) ≤ 1 / (2 * β * D) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  have hsmall : 1 / (16 * D ^ 4) ≤ (1 / (2 * β * D)) ^ 2 := by
    calc
      1 / (16 * D ^ 4) = (1 / (4 * D ^ 2)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, ← pow_mul]
        norm_num
      _ ≤ (1 / (2 * β * D)) ^ 2 := pow_le_pow_left₀ (by positivity) hrecip 2
  refine ⟨hβ, hβupper, hm, hmb', ?_, ?_, ?_⟩
  · change 1 / (16 * D ^ 4) ≤ Qatlib.Foundations.PureStateMath.MeasureProb (y 0) S
    rw [hy]
    exact hsmall.trans hprob
  · intro r
    obtain ⟨hvalid, hq, hi, hg, _, _⟩ := hword r
    refine ⟨hvalid, hq, hi, hg, ?_⟩
    intro hp
    change 0 < Qatlib.Foundations.PureStateMath.MeasureProb (y r) S at hp
    change Matrix.traceNorm
      (staticLchsOutputDensity (fun i => y r (none, i)) -
        staticLchsOutputDensity
          (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ 4 * η * D
    rw [hy r] at hp ⊢
    exact houtput r hp
  · change (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j * Qatlib.Foundations.PureStateMath.MeasureProb (y j.val) S
    have heq : (∑ j : Fin m, staticLchsIterationWeight m j * Qatlib.Foundations.PureStateMath.MeasureProb (y j.val) S) =
        ∑ j : Fin m, staticLchsIterationWeight m j *
          Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (preparedAACircuit C (none, i₀) j.val)
            (Qatlib.Foundations.PureStateMath.Ket (none, i₀))) S := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hy]
    rw [heq]
    exact havg

end QuantumAlgorithmResearch.LCHSCommutatorScaling
