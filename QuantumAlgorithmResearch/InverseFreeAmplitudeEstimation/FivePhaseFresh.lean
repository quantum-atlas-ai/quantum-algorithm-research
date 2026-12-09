import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseVisibility
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyPhysicalLaw
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual fresh batches of five-phase experiments

Each classical random record selects a counted ordinary-U circuit. These
circuits are placed on separate registers by the existing fresh compiler.
The full Kraus Born mass is defined before any independence theorem; only
then are all random records marginalized. Complementary mass is retained.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {d : ℕ}

/-- Chronological circuits become product-order prepared words, with no new oracle. -/
noncomputable def fiveFreshPrepared : Circuit (Fin d) → List (PreparedStep (Fin d))
  | [] => []
  | .gate V :: cs => fiveFreshPrepared cs ++ [.gate V]
  | .query :: cs => fiveFreshPrepared cs ++ [.dataForward]

/-- Reversal of list order preserves the actual state evolution. -/
theorem five_fresh_prepared_run (U : Operator d) (cs : Circuit (Fin d))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    ApplyGate (evaluatePrepared U 1 (fiveFreshPrepared cs)) psi = Run U cs psi := by
  induction cs generalizing psi with
  | nil => simp [fiveFreshPrepared, evaluatePrepared, Run, ApplyGate]
  | cons s cs ih =>
    cases s with
    | gate V =>
      simpa only [fiveFreshPrepared, evaluatePrepared_append, evaluatePrepared,
        preparedInstruction, Matrix.mul_one, ApplyGate, ← Matrix.mulVec_mulVec, Run]
        using ih (ApplyGate V psi)
    | query =>
      simpa only [fiveFreshPrepared, evaluatePrepared_append, evaluatePrepared,
        preparedInstruction, Matrix.mul_one, ApplyGate, ← Matrix.mulVec_mulVec, Run]
        using ih (ApplyGate U psi)

/-- The adapter preserves ordinary-query and known-gate charges. -/
theorem five_fresh_prepared_counts (cs : Circuit (Fin d)) :
    preparedDataQueries (fiveFreshPrepared cs) = QueryCount cs ∧
    preparedInputQueries (fiveFreshPrepared cs) = 0 ∧
    preparedFixedGates (fiveFreshPrepared cs) = GateCount cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s cs ih =>
    cases s <;> simp [fiveFreshPrepared, (preparedCounts_append _ _).1,
      (preparedCounts_append _ _).2.1, (preparedCounts_append _ _).2.2,
      preparedDataQueries, preparedInputQueries, preparedFixedGates,
      QueryCount, GateCount, ih.1, ih.2.1, ih.2.2, Nat.add_comm]

/-- No inverse data call or input oracle occurs in an adapted word. -/
theorem five_fresh_prepared_forward (cs : Circuit (Fin d)) :
    ∀ s ∈ fiveFreshPrepared cs, s = .dataForward ∨ ∃ V, s = .gate V := by
  induction cs with
  | nil => simp [fiveFreshPrepared]
  | cons t cs ih =>
    cases t <;> intro s hs <;>
      rcases List.mem_append.mp hs with hs | hs
    · exact ih s hs
    · exact Or.inr ⟨_, List.mem_singleton.mp hs⟩
    · exact ih s hs
    · exact Or.inl (List.mem_singleton.mp hs)

/-- Fixed-gate legality survives the representation change. -/
theorem five_fresh_prepared_valid (cs : Circuit (Fin d)) (hc : IsUnitaryCircuit cs) :
    PreparedCircuitValid (fiveFreshPrepared cs) := by
  induction cs with
  | nil => intro s hs; simp [fiveFreshPrepared] at hs
  | cons t cs ih =>
    cases t with
    | gate V =>
      obtain ⟨hV, hcs⟩ := (isUnitaryCircuit_gate _ _).mp hc
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih hcs s hs
      · have he := List.mem_singleton.mp hs; subst s; exact hV
    | query =>
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih ((isUnitaryCircuit_query _).mp hc) s hs
      · have he := List.mem_singleton.mp hs; subst s; trivial

/-- Independent known coins may have different finite depths at different trials. -/
abbrev FiveFreshCoins {n : ℕ} (q : Fin n → ℕ) := (i : Fin n) → FivePhaseRecord (q i)

/-- The local words contain the expanded original-U circuits, including preparation. -/
noncomputable def fiveFreshTrials {n : ℕ} (B : Fin n → Operator d) (U0 : Operator d)
    (p m zero : Fin d) (q : Fin n → ℕ) (r : FiveFreshCoins q) :=
  fun i => fiveFreshPrepared (fiveBasisCompile (B i)
    (fivePhasePreparedCircuit ((B i).conjTranspose * U0 * B i) p m zero
      (fivePhaseInput p m) (q i) (r i)))

/-- The literal located instructions on all fresh registers. -/
noncomputable def fiveFreshProgram {n : ℕ} (B : Fin n → Operator d) (U0 : Operator d)
    (p m zero : Fin d) (q : Fin n → ℕ) (r : FiveFreshCoins q) :=
  compileFreshFamily n (fiveFreshTrials B U0 p m zero q r)

noncomputable def fiveFreshKraus (p m : Fin d) (hpm : p ≠ m) (axis b : Bool) :=
  ramseyReadoutKraus (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m) (normalized_ket p) (normalized_ket m)
    (by simp [inner_ket_ket, hpm]) axis b

/-- A joint random-coin/readout mass from the actual full-register Born experiment. -/
noncomputable def fiveFreshJointMass {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (r : FiveFreshCoins q) (omega : Fin n → Bool) : ℝ :=
  (∏ i, ((5 : ℝ)⁻¹)^(q i)) *
    freshFamilyMass U 1 (fiveFreshTrials B U0 p m zero q r) zero
      (fun i => fiveFreshKraus p m hpm (axis i)) (encodeFreshOutcomes n omega)

/-- Forget all random coins without discarding any outcomes. -/
noncomputable def fiveFreshMass {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (omega : Fin n → Bool) : ℝ :=
  ∑ r : FiveFreshCoins q, fiveFreshJointMass B U U0 p m zero hpm q axis r omega

private theorem five_fresh_kraus_mass (p m : Fin d) (hpm : p ≠ m)
    (axis b : Bool) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (fiveFreshKraus p m hpm axis b) psi) Finset.univ =
      instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m)
        (normalized_ket p) (normalized_ket m) (by simp [inner_ket_ket, hpm]) axis))
        (outerProduct psi) b := by
  change _ = (Matrix.trace (conjBranch (fiveFreshKraus p m hpm axis b)
    (outerProduct psi))).re
  rw [conjBranch_outerProduct, trace_outerProduct]
  rfl

/-- Independence conditional on coins is derived from actual tensor execution. -/
theorem five_fresh_joint_product {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (r : FiveFreshCoins q) (omega : Fin n → Bool) :
    fiveFreshJointMass B U U0 p m zero hpm q axis r omega =
      ∏ i, fiveBasisJointMass (B i) U U0 p m zero hpm (fivePhaseInput p m)
        (q i) (axis i) (r i) (omega i) := by
  simp only [fiveFreshJointMass, freshFamilyMass_eq_prod, fiveFreshTrials,
    freshOutcomeAt_encode, five_fresh_prepared_run, five_fresh_kraus_mass,
    fiveBasisJointMass, Finset.prod_mul_distrib]

/-- Averaging independent local coins gives the product of real one-trial marginals. -/
theorem five_fresh_mass_product {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (omega : Fin n → Bool) :
    fiveFreshMass B U U0 p m zero hpm q axis omega =
      ∏ i, ∑ r : FivePhaseRecord (q i),
        fiveBasisJointMass (B i) U U0 p m zero hpm (fivePhaseInput p m)
          (q i) (axis i) r (omega i) := by
  simp only [fiveFreshMass, five_fresh_joint_product]
  exact (Fintype.prod_sum (fun (i : Fin n) (r : FivePhaseRecord (q i)) =>
    fiveBasisJointMass (B i) U U0 p m zero hpm (fivePhaseInput p m)
      (q i) (axis i) r (omega i))).symm

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {d : ℕ}

/-- One-trial marginal formed from actual compiled Born records. -/
noncomputable def fiveBasisOutcomeLaw (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (q : ℕ) (axis : Bool) : FinDist Bool where
  prob b := ∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q axis r b
  nonneg b := Finset.sum_nonneg fun r _ => by
    rw [five_basis_joint_transport]
    exact five_phase_joint_nonneg _ _ p m zero hpm _ q axis b r
  sum_one := by
    rw [Finset.sum_comm]
    exact five_basis_joint_sum B U U0 hB hU hU0 p m zero hpm _
      (five_phase_input_normalized p m hpm) q axis

/-- Full-register independence is a theorem, not an input field. -/
theorem five_fresh_mass_law {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (omega : Fin n → Bool) :
    fiveFreshMass B U U0 p m zero hpm q axis omega =
      (independentSampleLaw (fun i => fiveBasisOutcomeLaw (B i) U U0 (hB i)
        hU hU0 p m zero hpm (q i) (axis i))).prob omega :=
  five_fresh_mass_product B U U0 p m zero hpm q axis omega

theorem five_fresh_mass_nonneg {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (omega : Fin n → Bool) : 0 ≤ fiveFreshMass B U U0 p m zero hpm q axis omega := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (freshFamilyMass_nonneg U 1 _ zero _ _)

/-- Both readout values and every random record contribute to total mass one. -/
theorem five_fresh_mass_sum {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool) :
    (∑ omega, fiveFreshMass B U U0 p m zero hpm q axis omega) = 1 := by
  simp_rw [five_fresh_mass_law B U U0 hB hU hU0 p m zero hpm q axis]
  exact (independentSampleLaw _).sum_one

/-- This finite law is defined by the actual marginalized whole-register mass. -/
noncomputable def fiveFreshLaw {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool) :
    FinDist (Fin n → Bool) where
  prob := fiveFreshMass B U U0 p m zero hpm q axis
  nonneg := five_fresh_mass_nonneg B U U0 p m zero hpm q axis
  sum_one := five_fresh_mass_sum B U U0 hB hU hU0 p m zero hpm q axis

/-- Every coin path pays for its own fresh preparations and ordinary-U calls. -/
theorem five_fresh_program_counts {n : ℕ} (B : Fin n → Operator d) (U0 : Operator d)
    (p m zero : Fin d) (q : Fin n → ℕ) (r : FiveFreshCoins q) :
    freshDataQueries (fiveFreshProgram B U0 p m zero q r) = ∑ i, q i ∧
    freshInputQueries (fiveFreshProgram B U0 p m zero q r) = 0 := by
  have h := compileFreshFamily_counts n (fiveFreshTrials B U0 p m zero q r)
  refine ⟨h.1.trans ?_, h.2.1.trans ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [fiveFreshTrials, (five_fresh_prepared_counts _).1, five_basis_prepared_queries]
  · apply Finset.sum_eq_zero
    intro i _
    exact (five_fresh_prepared_counts _).2.1

/-- No backward or input oracle is hidden by placement on fresh registers. -/
theorem five_fresh_program_forward {n : ℕ} (B : Fin n → Operator d) (U0 : Operator d)
    (p m zero : Fin d) (q : Fin n → ℕ) (r : FiveFreshCoins q) :
    ∀ s ∈ fiveFreshProgram B U0 p m zero q r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V := by
  intro s hs
  obtain ⟨i, hi⟩ := compileFreshFamily_source n _ s hs
  exact five_fresh_prepared_forward _ s.source hi

/-- The same complete tensor Kraus family is valid on the full workspace. -/
theorem five_fresh_readout_complete (p m : Fin d) (hpm : p ≠ m)
    (n : ℕ) (axis : Fin n → Bool) :
    ∑ os, (freshFamilyKraus n (fun i => fiveFreshKraus p m hpm (axis i)) os).conjTranspose *
      freshFamilyKraus n (fun i => fiveFreshKraus p m hpm (axis i)) os = 1 :=
  freshFamilyKraus_complete n _ (fun i => ramseyReadoutKraus_complete _ _ _ _ _ (axis i))

/-- The actual located program is unitary for every random record. -/
theorem five_fresh_program_unitary {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (r : FiveFreshCoins q) :
    evaluateFresh U 1 (fiveFreshProgram B U0 p m zero q r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) n) ℂ := by
  apply evaluateFreshFamily_unitary hU (Matrix.unitaryGroup _ _).one_mem
  intro i
  exact five_fresh_prepared_valid _ (five_basis_prepared_unitary (B i) U0 (hB i) hU0
    p m zero _ (five_phase_input_normalized p m hpm) (q i) (r i))

/-- Summing the joint law retains all random paths, including zero-probability branches. -/
theorem five_fresh_joint_sum {n : ℕ} (B : Fin n → Operator d) (U U0 : Operator d)
    (hB : ∀ i, B i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : Fin n → ℕ) (axis : Fin n → Bool) :
    (∑ r : FiveFreshCoins q, ∑ omega,
      fiveFreshJointMass B U U0 p m zero hpm q axis r omega) = 1 := by
  rw [Finset.sum_comm]
  exact five_fresh_mass_sum B U U0 hB hU hU0 p m zero hpm q axis

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
