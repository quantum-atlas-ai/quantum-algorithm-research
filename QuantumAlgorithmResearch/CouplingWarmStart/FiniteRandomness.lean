import QuantumAlgorithmResearch.CouplingWarmStart.IntegerSchedule
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! Actual fair-bit selection, including every capped timeout and its bit cost.
The frozen sampler compares a decoded uniform label with n; no weighted
prefix-table selection or free uniform-vertex oracle is substituted. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option autoImplicit false

private def selectorFallback {n : ℕ} (hn : 0 < n) : Configuration Unit (Fin n) → Fin n
  | .inl i => i
  | .inr _ => ⟨0,hn⟩

/-- Fresh fair-bit rejection trials, then vertex-zero fallback; incurred bit
cost is retained on both accepted and timeout paths. -/
noncomputable def hcSelectorRun (n : ℕ) (hn : 0 < n) (L : ℕ) : CostedLaw (Fin n) :=
  (finiteCoinRun (Nat.clog 2 n) n L).map (fun z => (selectorFallback hn z.1, z.2))

/-- The actual unconditional output mass, with no conditioning on acceptance. -/
noncomputable def hcSelectorProbability (n : ℕ) (hn : 0 < n) (L : ℕ) (i : Fin n) : ℝ :=
  (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcSelectorRun n hn L) (fun z => z.1=i)).toReal

/-- Actual single-trial rejection probability at the controller's bit width. -/
noncomputable def hcSelectorReject (n : ℕ) : ℝ := 1-(n : ℝ)/(2^Nat.clog 2 n : ℝ)

private theorem selector_event_split {n : ℕ} (hn : 0 < n) (i : Fin n)
    (p : CostedLaw (Configuration Unit (Fin n))) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => selectorFallback hn z.1=i) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1=Sum.inl i) +
      (if i.val=0 then 1 else 0)*Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun z => z.1=Sum.inr ()) := by
  classical
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply tsum_congr
  rintro ⟨c,k⟩
  cases c with
  | inl j => simp [selectorFallback, eq_comm]
  | inr u =>
    have hi : (⟨0,hn⟩ : Fin n)=i ↔ i.val=0 := by
      constructor
      · intro h; exact congrArg Fin.val h.symm
      · intro h; exact Fin.ext h.symm
    simp [selectorFallback, hi]

theorem hcSelectorReject_bounds (n : ℕ) (hn : 0 < n) :
    0 ≤ hcSelectorReject n ∧ hcSelectorReject n ≤ 1/2 := by
  have he : (coinRejectMass (Nat.clog 2 n) n).toReal = hcSelectorReject n := by
    simp only [coinRejectMass, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [Nat.cast_sub (Nat.le_pow_clog (by decide) n), Nat.cast_pow, Nat.cast_ofNat]
    dsimp [hcSelectorReject]
    field_simp
  refine ⟨he ▸ ENNReal.toReal_nonneg, ?_⟩
  have hb := ENNReal.toReal_mono (by finiteness : (1/2 : ℝ≥0∞) ≠ ⊤)
    (finite_coin_effective_cutoff n 0 hn).2.1
  simpa only [he, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hb

/-- The derived law includes all retries and the final vertex-zero exit. -/
theorem hcSelectorProbability_formula (n : ℕ) (hn : 0 < n) (L : ℕ) (i : Fin n) :
    hcSelectorProbability n hn L i =
      (1-hcSelectorReject n^L)/(n : ℝ) + hcSelectorReject n^L*(if i.val=0 then 1 else 0) := by
  have hb := finite_coin_effective_cutoff n L hn
  have hf := finite_coin_return_and_pending (Nat.clog 2 n) n L hn hb.1
  have hq : coinRejectMass (Nat.clog 2 n) n^L ≤ 1 :=
    pow_le_one₀ (by positivity) (hb.2.1.trans (by norm_num))
  have hqt : coinRejectMass (Nat.clog 2 n) n^L ≠ ⊤ := ne_top_of_le_ne_top (by simp) hq
  have he : (coinRejectMass (Nat.clog 2 n) n).toReal = hcSelectorReject n := by
    simp only [coinRejectMass, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [Nat.cast_sub hb.1, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [hcSelectorReject]
    field_simp
  unfold hcSelectorProbability hcSelectorRun
  rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map, selector_event_split, hf.1, hf.2]
  split_ifs with hi
  all_goals
    simp only [one_mul, zero_mul, add_zero]
    try rw [ENNReal.toReal_add (by finiteness) hqt]
    rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le hq (by simp),
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_natCast, he]
    ring

theorem hcSelectorProbability_nonneg (n : ℕ) (hn : 0 < n) (L : ℕ) (i : Fin n) :
    0 ≤ hcSelectorProbability n hn L i := ENNReal.toReal_nonneg

theorem hcSelectorProbability_sum (n : ℕ) (hn : 0 < n) (L : ℕ) :
    ∑ i : Fin n, hcSelectorProbability n hn L i = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp_rw [hcSelectorProbability_formula]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hz : (∑ i : Fin n, if i.val=0 then (1 : ℝ) else 0)=1 := by
    have he : ∀ i : Fin n, i.val=0 ↔ i=⟨0,hn⟩ := by
      intro i
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp_rw [he]
    simp
  rw [hz]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The actual early-stopping sampler pays at most L ceilLog2(n) fresh bits.
This does not count host comparisons, transitions or address generation. -/
theorem hcSelectorRun_bit_bound (n : ℕ) (hn : 0 < n) (L : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy (hcSelectorRun n hn L) (L*Nat.clog 2 n) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact (finite_coin_actual_bit_cost (Nat.clog 2 n) n L
    (Nat.le_pow_clog (by decide) n)).1 x hx

/-- The rejection/fallback error decays at the actual bounded trial count. -/
theorem hcSelectorProbability_error (n : ℕ) (hn : 0 < n) (L : ℕ) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (hcSelectorProbability n hn L) (fun _ => 1/(n : ℝ)) ≤ 1/(2^L : ℝ) := by
  have hq := hcSelectorReject_bounds n hn
  have hf : 0 ≤ hcSelectorReject n^L := pow_nonneg hq.1 _
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd (i : Fin n) :
      |hcSelectorProbability n hn L i-1/(n : ℝ)| ≤
        hcSelectorReject n^L*((if i.val=0 then 1 else 0)+1/(n : ℝ)) := by
    rw [hcSelectorProbability_formula]
    have he : (1-hcSelectorReject n^L)/(n : ℝ) +
        hcSelectorReject n^L*(if i.val=0 then 1 else 0)-1/(n : ℝ) =
          hcSelectorReject n^L*((if i.val=0 then 1 else 0)-1/(n : ℝ)) := by ring
    rw [he, abs_mul, abs_of_nonneg hf]
    apply mul_le_mul_of_nonneg_left _ hf
    exact (abs_sub _ _).trans_eq (by
      congr 1 <;> first | (split_ifs <;> norm_num) | (rw [abs_of_nonneg (by positivity)]))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hd i)
  have hz : (∑ i : Fin n, if i.val=0 then (1 : ℝ) else 0)=1 := by
    have he : ∀ i : Fin n, i.val=0 ↔ i=⟨0,hn⟩ := by
      intro i
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp_rw [he]
    simp
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hz] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [mul_one_div_cancel hnR] at hsum
  have hp : hcSelectorReject n^L ≤ (1/2 : ℝ)^L := pow_le_pow_left₀ hq.1 hq.2 _
  rw [_root_.one_div_pow] at hp
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV
  linarith

end QuantumAlgorithmResearch.CouplingWarmStart
