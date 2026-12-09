import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLogExpNativeSimulation
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal consumers of the log/exp variant, using analytic certificates
instead of evaluating its very large rational series. The native target keeps
all physical pairs; its selected word retains the two nearest pairs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeLogExpNativeTests
open Matrix TrotterLongRangeResearch
open Qatlib.Foundations.IntervalArith.IntervalOps
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)

private abbrev beta (m : ℕ) : ℚ := logExpDecayUpper m 3 2 4

private theorem strong_excess (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (logExpDecayUpper base a b w : ℝ)-rationalDecay base a b ≤
      (((5/8 : ℚ)*unit w : ℚ) : ℝ) := by
  have h := logExpDecayInterval_spec base a b w hbase hb
  have hw : ((logExpDecayInterval base a b w).hi : ℝ)-
      ((logExpDecayInterval base a b w).lo : ℝ) ≤ (((5/8 : ℚ)*unit w : ℚ) : ℝ) := by
    exact_mod_cast h.2.2.2.2
  exact (sub_le_sub_left h.2.2.2.1.1 _).trans hw

theorem literal_logexp_weights :
    (5/16 : ℚ) ≤ logExpDecayUpper 2 3 2 4 ∧
      logExpDecayUpper 2 3 2 4 ≤ 101/256 ∧
      (3/16 : ℚ) ≤ logExpDecayUpper 3 3 2 4 ∧
      logExpDecayUpper 3 3 2 4 ≤ 60/256 := by
  have hl2 := dyadic_decay_lower 2 3 2 4 5 (by decide) (by decide) (by decide)
  have hl3 := dyadic_decay_lower 3 3 2 4 3 (by decide) (by decide) (by decide)
  have hu2 := dyadic_decay_upper 2 3 2 8 91 (by decide) (by decide) (by decide)
  have hu3 := dyadic_decay_upper 3 3 2 8 50 (by decide) (by decide) (by decide)
  have hs2 := logExpDecayUpper_sound 2 3 2 4 (by decide) (by decide)
  have hs3 := logExpDecayUpper_sound 3 3 2 4 (by decide) (by decide)
  have he2 := strong_excess 2 3 2 4 (by decide) (by decide)
  have he3 := strong_excess 3 3 2 4 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_pow, unit] at hl2 hl3 hu2 hu3 he2 he3
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat] using! hl2.trans hs2
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat] using!
      (by linarith : (logExpDecayUpper 2 3 2 4 : ℝ) ≤ 101/256)
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat] using! hl3.trans hs3
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_ofNat] using!
      (by linarith : (logExpDecayUpper 3 3 2 4 : ℝ) ≤ 60/256)

private theorem tail_zero : envelopeTailProfileRat 1 3 0 beta = 2*beta 2+2*beta 3 := by
  have hi : Finset.Icc (1 : ℕ) 2 = {1,2} := by decide
  norm_num [envelopeTailProfileRat, hi, latticeShellCapacity]

private theorem tail_one : envelopeTailProfileRat 1 3 1 beta = 2*beta 3 := by
  norm_num [envelopeTailProfileRat, latticeShellCapacity]

private theorem retained_one : envelopeRetainedProfileRat 1 1 beta = 2*beta 2 := by
  norm_num [envelopeRetainedProfileRat, latticeShellCapacity]

private theorem literal_cutoff :
    envelopeLatticeCutoff 1 3 beta 1 (1/25) (1/10) = 1 := by
  have hb := literal_logexp_weights
  have hs : |(1/25 : ℚ)| * ((3^1 : ℕ)*1*envelopeTailProfileRat 1 3 1 beta/2) ≤
      (1/10 : ℚ)/3 := by
    rw [tail_one]
    norm_num
    linarith [hb.2.2.2]
  have hc := envelopeLatticeCutoff_minimal 1 3 1 beta 1 (1/25) (1/10) (by decide) hs
  have hp : 0 < envelopeLatticeCutoff 1 3 beta 1 (1/25) (1/10) := by
    by_contra hn
    have hz : envelopeLatticeCutoff 1 3 beta 1 (1/25) (1/10) = 0 := by omega
    have hsafe := envelopeLatticeCutoff_safe 1 3 beta 1 (1/25) (1/10) (by norm_num)
    rw [hz, tail_zero] at hsafe
    norm_num at hsafe
    linarith [hb.1, hb.2.2.1]
  omega

private theorem literal_segments :
    envelopeLatticeSegments 1 3 1 0 beta 1 (1/25) (1/10) = 1 := by
  have hS : envelopeRetainedProfileRat 1 1 beta ≤ 1 := by
    rw [retained_one]
    have h := literal_logexp_weights.2.1
    linarith
  have hS0 : 0 ≤ envelopeRetainedProfileRat 1 1 beta := by
    rw [retained_one]
    exact mul_nonneg (by norm_num) (logExpDecayUpper_nonneg 2 3 2 4 (by decide) (by decide))
  have hthreshold : 3*envelopeFormulaNumeratorRat 1 3 1 0 beta 1 (1/25)/(1/10) ≤ (1 : ℚ)^2 := by
    have hsquare : (1+envelopeRetainedProfileRat 1 1 beta)^2 ≤ (2 : ℚ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmul : (1+envelopeRetainedProfileRat 1 1 beta/2)*
        (1+envelopeRetainedProfileRat 1 1 beta)^2 ≤ (3/2 : ℚ)*4 := by
      exact mul_le_mul (by linarith) hsquare (by positivity) (by norm_num)
    norm_num [envelopeFormulaNumeratorRat]
    nlinarith only [hmul]
  have hmin := leastPositivePowerThreshold_minimal
    (3*envelopeFormulaNumeratorRat 1 3 1 0 beta 1 (1/25)/(1/10)) 2 1
    (by decide) (by decide) hthreshold
  have hp := leastPositivePowerThreshold_pos
    (3*envelopeFormulaNumeratorRat 1 3 1 0 beta 1 (1/25)/(1/10)) 2
  change leastPositivePowerThreshold _ 2 = 1
  omega

private theorem literal_precision : automaticDecayBits 1 3 1 (1/25) (1/10) = 4 := by
  have hc : ⌈(72/5 : ℚ)⌉₊ = 15 := by
    apply (Nat.ceil_eq_iff (by decide)).2
    norm_num
  norm_num [automaticDecayBits,ceilLog2AtLeastOne]
  rw [hc]
  decide

private theorem literal_labels_length : (latticeSourceSeq 1 3 1).length = 5 := by
  have h := pairSeq_length_closed 1 3 1 (by decide)
  norm_num at h
  rw [latticeSourceSeq_length]
  omega

theorem literal_logexp_plan :
    automaticDecayBits 1 3 1 (1/25) (1/10) = 4 ∧
      envelopeLatticeCutoff 1 3 (fun m => logExpDecayUpper m 3 2 4) 1 (1/25) (1/10) = 1 ∧
      envelopeLatticeSegments 1 3 1 0 (fun m => logExpDecayUpper m 3 2 4) 1 (1/25) (1/10) = 1 ∧
      (originalVisits (latticeSourceSeq 1 3 1).length 0 1).length = 10 ∧
      (((1/10 : ℚ)/(3*(1*(2*(latticeSourceSeq 1 3 1).length*5^0) : ℕ)) : ℚ) : ℝ)/2 = 1/600 := by
  refine ⟨literal_precision, literal_cutoff, literal_segments, ?_, ?_⟩
  · norm_num [originalVisits_length, literal_labels_length]
  · norm_num [literal_labels_length]

theorem literal_logexp_native_execution
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite 1 3 × LatticeSite 1 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2)
    (one : LatticeSite 1 3 → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite 1 3 × LatticeSite 1 3 → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hp : ∀ lab ∈ latticeSourceSeq 1 3 1, PhysicalProviderContract A B one pair lab (1/600)) :
    let circuit := logExpNativeWord 1 3 3 2 0 1 (1/25) (1/10) one pair
    operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
      (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
        nativeAdjacent g) ∧
      ‖operation nativeMatrix circuit-NormedSpace.exp ((1/25 : ℝ) •
        ((actualLatticeSources 1 3 2 A B).map Prod.snd).sum)‖ ≤ 3/32 ∧
      circuit.length=(envelopeFinitePhysicalWord 1 3 0
        (fun m => logExpDecayUpper m 3 2 4) 1 (1/25) (1/10) one pair).length := by
  have h := logexp_selected_native_simulation 1 3 3 2 0 (by decide) 1 (1/25) (1/10)
    (by norm_num) (by norm_num) A B hA hB (by simpa using! hAnorm)
    (by simpa using! hBnorm) one pair
  have hroute : pairRoutingSum 1 3 1 = 0 := by
    rw [pairRoutingSum_formula 1 3 1 (by decide)]
    norm_num [routingAxisMoment]
  norm_num [literal_precision, literal_cutoff, literal_segments, literal_labels_length] at h
  have hs := h (fun a ha => hp (.inl a) ha) (fun a b hab => hp (.inr (a,b)) hab)
  norm_num [hroute] at hs
  exact hs

theorem huge_exponent_underflow :
    logExpDecayInterval 2 (2^128) 1 4 = ⟨0, 1/64⟩ ∧
      Contains (logExpDecayInterval 2 (2^128) 1 4) (rationalDecay 2 (2^128) 1) ∧
      width (logExpDecayInterval 2 (2^128) 1 4) = 1/64 ∧
      rationalDecay 2 (2^128) 1 ≤ (1/64 : ℝ) := by
  have he : logExpDecayInterval 2 (2^128) 1 4 = ⟨0, 1/64⟩ := by
    norm_num [logExpDecayInterval, unit]
  have hs := logExpDecayInterval_spec 2 (2^128) 1 4 (by decide) (by decide)
  refine ⟨he, hs.2.2.2.1, ?_, ?_⟩
  · rw [he]
    norm_num [width]
  · have h := hs.2.2.2.1.2
    rw [he] at h
    norm_num at h
    exact h

#print axioms literal_logexp_weights
#print axioms literal_logexp_plan
#print axioms literal_logexp_native_execution
#print axioms huge_exponent_underflow
end TrotterLongRangeLogExpNativeTests
