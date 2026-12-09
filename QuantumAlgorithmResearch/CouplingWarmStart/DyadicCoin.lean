import QuantumAlgorithmResearch.CouplingWarmStart.FiniteRandomness
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! One actual block of fresh fair bits compared with the dyadic threshold. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Literal integer division used by the classical preheat coin. -/
def hcDyadicThreshold (a d h : ℕ) : ℕ := 2^h*a/d

noncomputable def hcDyadicProbability (a d h : ℕ) : ℝ :=
  (hcDyadicThreshold a d h : ℝ)/(2^h : ℝ)

/-- Both inequalities are derived from the actual natural division. -/
theorem hcDyadicProbability_rounding (a d h : ℕ) (hd : 0 < d) :
    hcDyadicProbability a d h ≤ (a : ℝ)/d ∧
      (a : ℝ)/d-hcDyadicProbability a d h ≤ 1/(2^h : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hM : (0 : ℝ) < 2^h := by positivity
  have hlo : hcDyadicThreshold a d h*d ≤ 2^h*a := Nat.div_mul_le_self _ _
  have hhi : 2^h*a < (hcDyadicThreshold a d h+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hloR : hcDyadicProbability a d h ≤ (a : ℝ)/d := by
    apply (div_le_div_iff₀ hM hdR).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using hlo : hcDyadicThreshold a d h*d ≤ a*2^h)
  have hhiR : (a : ℝ)/d < ((hcDyadicThreshold a d h : ℝ)+1)/(2^h : ℝ) := by
    apply (div_lt_div_iff₀ hdR hM).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using hhi : a*2^h < (hcDyadicThreshold a d h+1)*d)
  refine ⟨hloR, ?_⟩
  dsimp [hcDyadicProbability]
  rw [add_div] at hhiR
  linarith

theorem hcDyadicThreshold_le (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    hcDyadicThreshold a d h ≤ 2^h := by
  have hb := (hcDyadicProbability_rounding a d h hd).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have haR : (a : ℝ)/d ≤ 1 := (div_le_one hdR).mpr (by exact_mod_cast ha)
  have hc : (hcDyadicThreshold a d h : ℝ) ≤ (2^h : ℝ) := by
    have hh : hcDyadicProbability a d h ≤ 1 := hb.trans haR
    exact (div_le_one (by positivity)).mp hh
  exact_mod_cast hc

/-- A single h-fresh-bit program, returning the actual comparison result and
retaining the h-bit cost; there is no rejection/resampling for this coin. -/
noncomputable def hcDyadicCoinRun (a d h : ℕ) : CostedLaw Bool :=
  (fairBitsCosted h).map (fun z =>
    (decide ((bitVecEquiv h z.1).val < hcDyadicThreshold a d h), z.2))

noncomputable def hcDyadicCoinMass (a d h : ℕ) (b : Bool) : ℝ :=
  (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcDyadicCoinRun a d h) (fun z => z.1=b)).toReal

private theorem event_point {A : Type} (p : PMF A) (a : A) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event p (fun x => x=a) = p a := by
  classical
  simp [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation]

private theorem coin_false_mass (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcDyadicCoinRun a d h) (fun z => z.1=false) =
      coinRejectMass h (hcDyadicThreshold a d h) := by
  have hk := hcDyadicThreshold_le a d h hd ha
  have he := event_point (finiteCoinNext h (hcDyadicThreshold a d h) ()) (Sum.inr ())
  rw [finiteCoinNext, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map] at he
  rw [hcDyadicCoinRun, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
  rw [← (finite_coin_step_distribution h _ hk).2]
  change _ = (PMF.map (coinStep h (hcDyadicThreshold a d h)) (PMF.map Prod.fst (fairBitsCosted h))) (Sum.inr ())
  rw [← he]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr
  intro z
  simp [coinStep_inr, decodeBoundedBits]

private theorem coin_mass_sum (a d h : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcDyadicCoinRun a d h) (fun z => z.1=false) +
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcDyadicCoinRun a d h) (fun z => z.1=true) = 1 := by
  classical
  simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation, ← ENNReal.tsum_add]
  calc
    _ = ∑' z, hcDyadicCoinRun a d h z := by
      apply tsum_congr
      rintro ⟨b,k⟩
      cases b <;> simp
    _ = 1 := (hcDyadicCoinRun a d h).tsum_coe

/-- The distribution is read from the one-block fair-bit execution, including
K=0 and K=2^h. -/
theorem hcDyadicCoinMass_formula (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) (b : Bool) :
    hcDyadicCoinMass a d h b = if b then hcDyadicProbability a d h else 1-hcDyadicProbability a d h := by
  have hk := hcDyadicThreshold_le a d h hd ha
  have hf : hcDyadicCoinMass a d h false = 1-hcDyadicProbability a d h := by
    rw [hcDyadicCoinMass, coin_false_mass a d h hd ha]
    simp only [coinRejectMass, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [hcDyadicProbability]
    field_simp
  have hs := coin_mass_sum a d h
  have ht := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (by simp) (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _))
    (ne_top_of_le_ne_top (by simp) (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _)), ENNReal.toReal_one] at ht
  change hcDyadicCoinMass a d h false+hcDyadicCoinMass a d h true=1 at ht
  cases b
  · exact hf
  · simp only [↓reduceIte]
    linarith

/-- The actual probability error, rather than a Bernoulli certificate. -/
theorem hcDyadicCoinMass_error (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    (∑ b : Bool, |hcDyadicCoinMass a d h b-(if b then (a : ℝ)/d else 1-(a : ℝ)/d)|)/2 ≤
      1/(2^h : ℝ) := by
  have hr := hcDyadicProbability_rounding a d h hd
  simp only [Fintype.sum_bool, hcDyadicCoinMass_formula a d h hd ha,
    Bool.false_eq_true, ↓reduceIte]
  rw [abs_of_nonpos (by linarith : hcDyadicProbability a d h-(a : ℝ)/d ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 1-hcDyadicProbability a d h-(1-(a : ℝ)/d))]
  linarith

/-- Every path pays exactly h fresh bits; host comparisons are separate. -/
theorem hcDyadicCoinRun_cost (a d h : ℕ) :
    ∀ z ∈ (hcDyadicCoinRun a d h).support, z.2=h := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have hp : fairBitsCosted h (x.1,x.2) ≠ 0 := (PMF.mem_support_iff _ _).mp hx
  rw [fair_bit_program_joint_distribution] at hp
  split_ifs at hp with he
  · exact he
  · exact (hp rfl).elim

end QuantumAlgorithmResearch.CouplingWarmStart
