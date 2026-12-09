import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageExecution
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseFresh
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Actual fresh one-query leakage experiments

The mass is the complete tensor-register Born experiment. Product laws and
rare-event concentration are derived afterward. All Boolean outcomes are
retained; each register prepares a known probe and pays one ordinary U query.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def leakageKraus (P : Operator d) (b : Bool) : Operator d :=
  if b then P else 1-P

/-- Both branches of each known orthogonal projection form a complete instrument. -/
theorem leakage_kraus_complete (P : Operator d) (hP : IsOrthogonalProjector P) :
    ∑ b : Bool, (leakageKraus P b).conjTranspose * leakageKraus P b = 1 := by
  have hQ := hP.one_sub
  have hPstar : P.conjTranspose = P := hP.2
  have hQstar : (1-P).conjTranspose = 1-P := hQ.2
  simp only [Fintype.sum_bool, leakageKraus, Bool.false_eq_true, if_false, if_true,
    hPstar, hQstar]
  rw [show P*P = P from hP.1, show (1-P)*(1-P) = 1-P from hQ.1]
  abel

noncomputable def polarLeakageFreshTrials {n : ℕ} (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin n → Fin 4) :=
  fun i => fiveFreshPrepared (polarLeakageCircuit U0 E zero (k i))

noncomputable def polarLeakageFreshProgram {n : ℕ} (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin n → Fin 4) :=
  compileFreshFamily n (polarLeakageFreshTrials U0 E zero k)

/-- The full Kraus/Born execution defines the mass before any independence theorem. -/
noncomputable def polarLeakageFreshMass {n : ℕ} (P : Fin n → Operator d)
    (U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d)
    (k : Fin n → Fin 4) (omega : Fin n → Bool) : ℝ :=
  freshFamilyMass U 1 (polarLeakageFreshTrials U0 E zero k) zero
    (fun i => leakageKraus (P i)) (encodeFreshOutcomes n omega)

/-- Tensor execution, including preparations, gives the actual single-query marginals. -/
theorem polar_leakage_fresh_mass_product {n : ℕ} (P : Fin n → Operator d)
    (U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d)
    (k : Fin n → Fin 4) (omega : Fin n → Bool) :
    polarLeakageFreshMass P U U0 E zero k omega =
      ∏ i, polarLeakageProbability (P i) U U0 E zero (k i) (omega i) := by
  simp only [polarLeakageFreshMass, freshFamilyMass_eq_prod, polarLeakageFreshTrials,
    freshOutcomeAt_encode, five_fresh_prepared_run,
    polarLeakageProbability, ProjectiveBranchMass, ProjectiveBranch, leakageKraus]

/-- Every record, including zero-weight records, has nonnegative physical mass. -/
theorem polar_leakage_fresh_mass_nonneg {n : ℕ} (P : Fin n → Operator d)
    (U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d)
    (k : Fin n → Fin 4) (omega : Fin n → Bool) :
    0 ≤ polarLeakageFreshMass P U U0 E zero k omega :=
  freshFamilyMass_nonneg U 1 _ zero _ _

/-- All actual branch weights sum to one; no postselection is performed. -/
theorem polar_leakage_fresh_mass_sum {n : ℕ} (P : Fin n → Operator d)
    (U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d)
    (k : Fin n → Fin 4) (hP : ∀ i, IsOrthogonalProjector (P i))
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1) :
    (∑ omega, polarLeakageFreshMass P U U0 E zero k omega) = 1 := by
  simp_rw [polar_leakage_fresh_mass_product]
  exact (independentSampleLaw (fun i => polarLeakageLaw (P i) U U0 E zero (k i)
    (hP i) hU hU0 hE)).sum_one

/-- Counts are exact on all paths, including when the observed leakage never occurs. -/
theorem polar_leakage_fresh_program_counts {n : ℕ} (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin n → Fin 4) :
    freshDataQueries (polarLeakageFreshProgram U0 E zero k) = n ∧
    freshInputQueries (polarLeakageFreshProgram U0 E zero k) = 0 ∧
    freshFixedGates (polarLeakageFreshProgram U0 E zero k) = 2*n := by
  have h := compileFreshFamily_counts n (polarLeakageFreshTrials U0 E zero k)
  simp only [polarLeakageFreshTrials, (five_fresh_prepared_counts _).1,
    (five_fresh_prepared_counts _).2.1, (five_fresh_prepared_counts _).2.2,
    (polar_leakage_circuit_queries _ _ _ _).1,
    (polar_leakage_circuit_queries _ _ _ _).2] at h
  simpa [polarLeakageFreshProgram, Nat.mul_comm] using h

/-- The located preparation contains only known gates and ordinary forward calls. -/
theorem polar_leakage_fresh_program_forward {n : ℕ} (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin n → Fin 4) :
    ∀ s ∈ polarLeakageFreshProgram U0 E zero k,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V := by
  intro s hs
  obtain ⟨i, hi⟩ := compileFreshFamily_source n _ s hs
  exact five_fresh_prepared_forward _ s.source hi

/-- The literal complete preparation is unitary under the original physical promises. -/
theorem polar_leakage_fresh_program_unitary {n : ℕ} (U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin n → Fin 4)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1) :
    evaluateFresh U 1 (polarLeakageFreshProgram U0 E zero k) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) n) ℂ := by
  apply evaluateFreshFamily_unitary hU (Matrix.unitaryGroup _ _).one_mem
  intro i
  exact five_fresh_prepared_valid _ (polar_leakage_circuit_unitary U0 E zero (k i) hU0 hE)

/-- Whole-register readout completeness follows from each actual binary projection. -/
theorem polar_leakage_fresh_readout_complete {n : ℕ} (P : Fin n → Operator d)
    (hP : ∀ i, IsOrthogonalProjector (P i)) :
    ∑ os, (freshFamilyKraus n (fun i => leakageKraus (P i)) os).conjTranspose *
      freshFamilyKraus n (fun i => leakageKraus (P i)) os = 1 :=
  freshFamilyKraus_complete n _ (fun i => leakage_kraus_complete (P i) (hP i))

/-- The rare-probability variance is paid for by actual, fixed-length fresh trials. -/
theorem polar_leakage_fresh_rare_tail (P U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4)
    (hP : IsOrthogonalProjector P) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1)
    (hPE : P*E = 0) (delta kappa : ℝ) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) (n : ℕ) (hn : 0 < n) :
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool =>
      kappa < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega - polarLeakageProbability P U U0 E zero k true|),
      polarLeakageFreshMass (fun _ => P) U U0 E zero (fun _ => k) omega) ≤
        delta^2 / ((n : ℝ)*kappa^2) := by
  let law := polarLeakageLaw P U U0 E zero k hP hU hU0 hE
  have ht := chebyshev_avg_boolIndicator_rare law hn kappa (delta^2) hk
    (polar_leakage_probability_rare P U U0 E zero k hP hU0 hE hPE delta hc)
  simp_rw [polar_leakage_fresh_mass_product]
  exact ht

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
