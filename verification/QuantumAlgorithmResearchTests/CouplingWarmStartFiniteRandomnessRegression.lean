import QuantumAlgorithmResearch.CouplingWarmStart.DyadicCoin
import QuantumAlgorithmResearch.CouplingWarmStart.FiniteSelectionChannel
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder ENNReal Kronecker
set_option autoImplicit false

/-! Independent consumers of actual finite-bit laws. No native word, hardware
reset, Python interpreter or combined resource correspondence is asserted. -/
namespace IndependentFiniteRandomnessAudit

theorem selector_three_two (i : Fin 3) :
    hcSelectorProbability 3 (by decide) 2 i = if i.val=0 then 3/8 else 5/16 := by
  rw [hcSelectorProbability_formula]
  by_cases hi : i.val=0 <;> norm_num [hcSelectorReject, hi]

theorem selector_three_two_tv :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (hcSelectorProbability 3 (by decide) 2) (fun _ => 1/3) = 1/24 := by
  simp only [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV, selector_three_two]
  norm_num [Fin.sum_univ_succ]

theorem selector_four_zero (i : Fin 4) :
    hcSelectorProbability 4 (by decide) 0 i = if i.val=0 then 1 else 0 := by
  rw [hcSelectorProbability_formula]
  by_cases hi : i.val=0 <;> norm_num [hcSelectorReject, hi]

theorem selector_four_one (i : Fin 4) :
    hcSelectorProbability 4 (by decide) 1 i = 1/4 := by
  rw [hcSelectorProbability_formula]
  by_cases hi : i.val=0 <;> norm_num [hcSelectorReject, hi]

theorem selector_four_zero_tv :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (hcSelectorProbability 4 (by decide) 0) (fun _ => 1/4) = 3/4 := by
  simp only [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV, selector_four_zero]
  norm_num [Fin.sum_univ_succ]

theorem selector_four_one_tv :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (hcSelectorProbability 4 (by decide) 1) (fun _ => 1/4) = 0 := by
  simp [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV, selector_four_one]

theorem selector_one_all_trials (L : ℕ) (i : Fin 1) :
    hcSelectorProbability 1 (by decide) L i = 1 := by
  rw [hcSelectorProbability_formula]
  simp [hcSelectorReject]

theorem selector_one_no_bits (L : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy (hcSelectorRun 1 (by decide) L) 0 := by
  simpa using hcSelectorRun_bit_bound 1 (by decide) L

theorem coin_one_five_three :
    hcDyadicCoinMass 1 5 3 true=1/8 ∧ hcDyadicCoinMass 1 5 3 false=7/8 := by
  constructor <;> rw [hcDyadicCoinMass_formula _ _ _ (by decide) (by decide)] <;>
    norm_num [hcDyadicProbability, hcDyadicThreshold]

theorem coin_zero (d h : ℕ) (hd : 0<d) :
    hcDyadicCoinMass 0 d h true=0 ∧ hcDyadicCoinMass 0 d h false=1 := by
  constructor <;> rw [hcDyadicCoinMass_formula _ _ _ hd (by omega)] <;>
    simp [hcDyadicProbability, hcDyadicThreshold]

theorem coin_full (d h : ℕ) (hd : 0<d) :
    hcDyadicCoinMass d d h true=1 ∧ hcDyadicCoinMass d d h false=0 := by
  have hd0 : d≠0 := by omega
  have hh : (2^h:ℝ)≠0 := by positivity
  constructor <;> rw [hcDyadicCoinMass_formula _ _ _ hd le_rfl] <;>
    simp [hcDyadicProbability, hcDyadicThreshold, hd0, hh]

theorem actual_coin_path_cost (a d h : ℕ) :
    ∀ z ∈ (hcDyadicCoinRun a d h).support, z.2=h := hcDyadicCoinRun_cost a d h

/-- The literal event masses drive full-space append/swap/discard and the
comparison target is the original physical channel at lambda=u/v. -/
theorem raw_same_source_one_call {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (u v h : ℕ) (hu : 0<u) (hv : 0<v) (hh : 3≤h)
    (X : Matrix (Reg n) (Reg n) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    let η := factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)
    Matrix.traceNorm
      ((∑ i : Fin n,
        ((Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcSelectorRun n hn h) (fun z => z.1=i)).toReal : ℂ) •
          Matrix.traceRight (hcFullSwap G i * (X ⊗ₖ η) * (hcFullSwap G i)ᴴ)) -
        (hcPhysicalChannel G ((u:ℝ)/v)
          (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn).map X)/2 ≤
      3/(2^h:ℝ) := by
  have he := hcSelectedFactory_error G hn u v h hu hv hh X hX htX
  change Matrix.traceNorm (hcSelectedMap G hn h
    (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h)) X - _) / 2 ≤ _ at he
  simpa only [hcSelectedMap, LinearMap.sum_apply, LinearMap.smul_apply,
    hcSelectorProbability, hcMixedEnvironmentStep_apply] using he

end IndependentFiniteRandomnessAudit
