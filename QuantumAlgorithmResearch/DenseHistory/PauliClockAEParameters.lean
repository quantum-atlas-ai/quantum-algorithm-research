import QuantumAlgorithmResearch.DenseHistory.PaidAEPhysicalStatistics
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-!
Finite counter/decoder precision for the actual paid single-clock AE word.
The producer reads only the rational nonnegative weight and positive error
request. It does not read the amplitude, signal, matrix, or decoder output.
The physical success theorem below consumes the existing same-A actual-word
statistics; it introduces no sampler law or additional density matrix.

The three-route theorem bounds a deterministic sum of weighted radii. It
does not assert a joint three-route success probability, fresh repetition,
median amplification, or a complete threshold estimator implementation.
Zero weight keeps one real counter bit and the same declared physical word.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockAEParameters

open Matrix TaylorFiniteInstructions
open FilteredEvolution
open scoped Classical BigOperators Matrix.Norms.L2Operator

def counterBits (w ε : ℚ) : ℕ := max 1 (Clock.dyadicBits (1024*w/ε))
def decoderBits (w ε : ℚ) : ℕ := Clock.dyadicBits (64*w/ε)

theorem counterBits_positive (w ε : ℚ) : 1 ≤ counterBits w ε := le_max_left _ _

theorem two_le_grid (w ε : ℚ) : 2 ≤ 2^(counterBits w ε) :=
  PaidAEPhysicalStatistics.two_le_counter _ (counterBits_positive w ε)

theorem sqrt_amplitude_le_half (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.sqrt (a*(1-a)) ≤ 1/2 := by
  have hn : 0 ≤ a*(1-a):=mul_nonneg ha0 (sub_nonneg.mpr ha1)
  have hs:=Real.sq_sqrt hn
  nlinarith [Real.sqrt_nonneg (a*(1-a)),sq_nonneg (a-1/2)]

/-- A fixed elementary bound, uniform over every physical amplitude. -/
theorem doubled_bhmtRadius_le (M : ℕ) (hM : 2 ≤ M) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 2*PauliClockAEStatistics.bhmtRadius M a ≤ 32/(M:ℝ) := by
  have hm : (2:ℝ) ≤ M:=by exact_mod_cast hM
  have hmpos : (0:ℝ)<M:=by linarith
  have hs:=sqrt_amplitude_le_half a ha0 ha1
  have hs0:=Real.sqrt_nonneg (a*(1-a))
  have hpi : Real.pi ≤ 4:=Real.pi_lt_four.le
  have hpisq : Real.pi^2 ≤ 16:=by
    nlinarith [mul_self_le_mul_self Real.pi_pos.le hpi]
  have hprod : Real.pi*Real.sqrt (a*(1-a)) ≤ 2 := by
    have hh:=mul_le_mul hpi hs hs0 (by norm_num : (0:ℝ) ≤ 4)
    norm_num at hh
    exact hh
  have hfirst : 4*Real.pi*Real.sqrt (a*(1-a))/(M:ℝ) ≤ 16/(M:ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hmpos.le
  have hsecond : 2*Real.pi^2/(M:ℝ)^2 ≤ 16/(M:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hmpos)).mpr
    have he : (16/(M:ℝ))*(M:ℝ)^2=16*(M:ℝ) := by
      field_simp [ne_of_gt hmpos]
    rw [he]
    nlinarith
  calc
    _ = 4*Real.pi*Real.sqrt (a*(1-a))/(M:ℝ)+2*Real.pi^2/(M:ℝ)^2 := by
      unfold PauliClockAEStatistics.bhmtRadius
      ring
    _ ≤ 16/(M:ℝ)+16/(M:ℝ) := add_le_add hfirst hsecond
    _ = _ := by ring

theorem counter_request (w ε : ℚ) :
    1024*w/ε ≤ (2:ℚ)^(counterBits w ε) :=
  (Clock.dyadicBits_bound _).trans
    (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))

theorem counter_budget_rat (w ε : ℚ) (hε : 0<ε) :
    32*w/(2:ℚ)^(counterBits w ε) ≤ ε/32 := by
  have hh:=(div_le_iff₀ hε).mp (counter_request w ε)
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(counterBits w ε))).mpr
  nlinarith

theorem decoder_budget_rat (w ε : ℚ) (hε : 0<ε) :
    2*w/(2:ℚ)^(decoderBits w ε) ≤ ε/32 := by
  have hb:=Clock.dyadicBits_bound (64*w/ε)
  change _ ≤ (2:ℚ)^(decoderBits w ε) at hb
  have hh:=(div_le_iff₀ hε).mp hb
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(decoderBits w ε))).mpr
  nlinarith

theorem counter_budget (w ε : ℚ) (hε : 0<ε) :
    32*(w:ℝ)/(2:ℝ)^(counterBits w ε) ≤ (ε:ℝ)/32 := by
  have hh:=(Rat.cast_le (K:=ℝ)).mpr (counter_budget_rat w ε hε)
  push_cast at hh
  exact hh

theorem decoder_budget (w ε : ℚ) (hε : 0<ε) :
    2*(w:ℝ)/(2:ℝ)^(decoderBits w ε) ≤ (ε:ℝ)/32 := by
  have hh:=(Rat.cast_le (K:=ℝ)).mpr (decoder_budget_rat w ε hε)
  push_cast at hh
  exact hh

theorem weighted_statistical_budget (w ε : ℚ) (hw : 0 ≤ w) (hε : 0<ε)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (w:ℝ)*(2*PauliClockAEStatistics.bhmtRadius (2^(counterBits w ε)) a+
      2*((2:ℝ)⁻¹)^(decoderBits w ε)) ≤ (ε:ℝ)/16 := by
  have hwR : (0:ℝ) ≤ w:=by exact_mod_cast hw
  have hb:=mul_le_mul_of_nonneg_left
    (doubled_bhmtRadius_le _ (two_le_grid w ε) a ha0 ha1) hwR
  have hb' : (w:ℝ)*(2*PauliClockAEStatistics.bhmtRadius (2^(counterBits w ε)) a) ≤
      (ε:ℝ)/32 := by
    have hc : (w:ℝ)*(32/((2^(counterBits w ε):ℕ):ℝ))=
        32*(w:ℝ)/(2:ℝ)^(counterBits w ε) := by push_cast; ring
    rw [hc] at hb
    exact hb.trans (counter_budget w ε hε)
  have hd : (w:ℝ)*(2*((2:ℝ)⁻¹)^(decoderBits w ε)) ≤ (ε:ℝ)/32 := by
    have he : (w:ℝ)*(2*((2:ℝ)⁻¹)^(decoderBits w ε))=
        2*(w:ℝ)/(2:ℝ)^(decoderBits w ε) := by rw [inv_pow]; ring
    rw [he]
    exact decoder_budget w ε hε
  rw [mul_add]
  linarith

/-- This interval follows from the same actual finite Aword and normalization. -/
theorem amplitude_bounds (x : PauliClockAEStatistics.Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    0 ≤ PauliClockAEStatistics.amplitude x ∧ PauliClockAEStatistics.amplitude x ≤ 1 := by
  have hn : Normalized (preparedAAState (PauliClockAEStatistics.matrixA x)
      (ZeroStr (PauliClockAEStatistics.width x))) :=
    normalized_applyGate (PauliClockAEStatistics.matrixA_unitary x hP) (normalized_ket _)
  exact ⟨measureProb_nonneg _ _,measureProb_le_one hn _⟩

noncomputable def weightedRadius (x : PauliClockAEStatistics.Input) (w ε : ℚ) : ℝ :=
  (w:ℝ)*PauliClockAEStatistics.radius x (2^(counterBits w ε)) (decoderBits w ε)

theorem weighted_radius_le (x : PauliClockAEStatistics.Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (w ε : ℚ) (hw : 0 ≤ w) (hε : 0<ε) :
    weightedRadius x w ε ≤ (ε:ℝ)/16+(w:ℝ)*PauliClockAEStatistics.signalBias x := by
  have ha:=amplitude_bounds x hP
  have hh:=weighted_statistical_budget w ε hw hε (PauliClockAEStatistics.amplitude x) ha.1 ha.2
  unfold weightedRadius PauliClockAEStatistics.radius
  nlinarith

/-- Actual same-clock native AE, after the finite parameter choices. -/
theorem scheduled_success (x : PauliClockAEStatistics.Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (w ε : ℚ) :
    MeasureProb (PaidAEPhysicalStatistics.clockOutput x (counterBits w ε))
      (Finset.univ.filter (fun z =>
        |(PaidAEPhysicalStatistics.signedEstimate x (counterBits w ε) (decoderBits w ε) z:ℝ)-
          PauliClockAEStatistics.clockSignal x| ≤
          PauliClockAEStatistics.radius x (2^(counterBits w ε)) (decoderBits w ε))) ≥ 3/4 :=
  PaidAEPhysicalStatistics.signed_clockSignal_three_quarters x hP _ _ (counterBits_positive w ε)

/-- The radius budget is realized by the actual weighted rational estimate,
with the same physical run and no postselection on its implementation work. -/
theorem weighted_success (x : PauliClockAEStatistics.Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (w ε : ℚ) (hw : 0 ≤ w) (hε : 0<ε) :
    MeasureProb (PaidAEPhysicalStatistics.clockOutput x (counterBits w ε))
      (Finset.univ.filter (fun z =>
        |(w:ℝ)*(PaidAEPhysicalStatistics.signedEstimate x (counterBits w ε) (decoderBits w ε) z:ℝ)-
          (w:ℝ)*PauliClockAEStatistics.clockSignal x| ≤
          (ε:ℝ)/16+(w:ℝ)*PauliClockAEStatistics.signalBias x)) ≥ 3/4 := by
  have hwR : (0:ℝ) ≤ w:=by exact_mod_cast hw
  apply (scheduled_success x hP w ε).trans
  apply measureProb_mono
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z,?_⟩
  have hg:=(Finset.mem_filter.mp hz).2
  calc
    _ = (w:ℝ)*|(PaidAEPhysicalStatistics.signedEstimate x (counterBits w ε) (decoderBits w ε) z:ℝ)-
        PauliClockAEStatistics.clockSignal x| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg hwR]
    _ ≤ (w:ℝ)*PauliClockAEStatistics.radius x (2^(counterBits w ε)) (decoderBits w ε) :=
      mul_le_mul_of_nonneg_left hg hwR
    _ ≤ _ := weighted_radius_le x hP w ε hw hε

noncomputable def threeWeightedRadius (xD xP xQ : PauliClockAEStatistics.Input)
    (g T S ε : ℚ) : ℝ :=
  weightedRadius xD (g*T) ε+weightedRadius xQ (g*S) ε+weightedRadius xP (g*S) ε

/-- A sum of actual per-route statistical radii; no independent or joint
sampling-success law is assumed, and each physical signal bias appears once. -/
theorem three_weighted_radius_le (xD xP xQ : PauliClockAEStatistics.Input)
    (hPD : reflectionLegal (xD.Pprep.map interpret))
    (hPP : reflectionLegal (xP.Pprep.map interpret))
    (hPQ : reflectionLegal (xQ.Pprep.map interpret))
    (g T S ε : ℚ) (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hε : 0<ε) :
    threeWeightedRadius xD xP xQ g T S ε ≤ 3*(ε:ℝ)/16+
      (g:ℝ)*((T:ℝ)*PauliClockAEStatistics.signalBias xD+
        (S:ℝ)*(PauliClockAEStatistics.signalBias xQ+PauliClockAEStatistics.signalBias xP)) := by
  have hd:=weighted_radius_le xD hPD (g*T) ε (mul_nonneg hg hT) hε
  have hq:=weighted_radius_le xQ hPQ (g*S) ε (mul_nonneg hg hS) hε
  have hp:=weighted_radius_le xP hPP (g*S) ε (mul_nonneg hg hS) hε
  unfold threeWeightedRadius
  calc
    _ ≤ ((ε:ℝ)/16+((g*T:ℚ):ℝ)*PauliClockAEStatistics.signalBias xD)+
        ((ε:ℝ)/16+((g*S:ℚ):ℝ)*PauliClockAEStatistics.signalBias xQ)+
        ((ε:ℝ)/16+((g*S:ℚ):ℝ)*PauliClockAEStatistics.signalBias xP) :=
      add_le_add (add_le_add hd hq) hp
    _ = _ := by push_cast; ring

theorem counterBits_zero (ε : ℚ) : counterBits 0 ε=1 := by
  simp [counterBits,Clock.dyadicBits]

theorem decoderBits_zero (ε : ℚ) : decoderBits 0 ε=0 := by
  simp [decoderBits,Clock.dyadicBits]

end QuantumAlgorithmResearch.DenseHistory.PauliClockAEParameters
