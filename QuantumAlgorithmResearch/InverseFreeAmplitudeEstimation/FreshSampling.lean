import Qatlib.Concepts.HhlAlgorithms.Postselection.FreshTrials
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.InvFreeAESemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-!
# Fresh forward-query sampling and its complete projective-history law

Each register starts in the known anchor basis state and receives its own located
`dataForward` instruction. The existing `FreshTrials` semantics evaluates these
instructions on the full tensor workspace and then evaluates actual projective
histories. Only afterwards does the Born mass factor into the existing Bool law.

The preparation ledger counts exactly `L` data queries, with no preparation-oracle
calls or fixed matrices in that instruction list. This does not assert that the
projective readout, classical processing, or routing has zero implementation cost.
The two inverse record identities retain every history, including zero-mass ones.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation



/-- Re-associate a complete Bool tuple into the actual fresh-register record. -/
def encodeFreshOutcomes : (L : ℕ) → (Fin L → Bool) → FreshOutcomes L
  | 0, _ => PUnit.unit
  | L + 1, ω => (ω 0, encodeFreshOutcomes L (fun i => ω i.succ))

/-- An oracle-independent instruction list: one forward call per fresh register. -/
noncomputable def freshSamplingProgram (I : Type) (L : ℕ) : List (FreshStep I L) :=
  compileFresh ([Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward] : List (PreparedStep I)) L

/-- Encoding preserves every tuple coordinate, including the empty tuple. -/
theorem freshOutcomeAt_encode (L : ℕ) (ω : Fin L → Bool) :
    freshOutcomeAt (encodeFreshOutcomes L ω) = ω := by
  induction L with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ L ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change freshOutcomeAt (encodeFreshOutcomes L (fun k => ω k.succ)) j = ω j.succ
      exact congrFun (ih (fun k => ω k.succ)) j

/-- Every actual fresh record is encoded; no measurement histories are omitted. -/
theorem encode_freshOutcomeAt (L : ℕ) (os : FreshOutcomes L) :
    encodeFreshOutcomes L (freshOutcomeAt os) = os := by
  induction L with
  | zero =>
    cases os
    rfl
  | succ L ih =>
    rcases os with ⟨o, os⟩
    change (o, encodeFreshOutcomes L (freshOutcomeAt os)) = (o, os)
    rw [ih os]

/-- The proved full-record equivalence, available for finite-event sum transport. -/
def freshOutcomesEquiv (L : ℕ) : (Fin L → Bool) ≃ FreshOutcomes L where
  toFun := encodeFreshOutcomes L
  invFun := freshOutcomeAt
  left_inv := freshOutcomeAt_encode L
  right_inv := encode_freshOutcomeAt L

@[simp] theorem freshOutcomesEquiv_apply (L : ℕ) (ω : Fin L → Bool) :
    freshOutcomesEquiv L ω = encodeFreshOutcomes L ω := rfl

@[simp] theorem freshOutcomesEquiv_symm_apply (L : ℕ) (os : FreshOutcomes L) :
    (freshOutcomesEquiv L).symm os = freshOutcomeAt os := rfl

/-- Exact ledgers of the actual preparation instruction list, not a sample-count alias. -/
theorem fresh_sampling_counts (I : Type) (L : ℕ) :
    freshDataQueries (freshSamplingProgram I L) = L ∧
    freshInputQueries (freshSamplingProgram I L) = 0 ∧
    freshFixedGates (freshSamplingProgram I L) = 0 := by
  have h := compileFresh_counts ([Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward] : List (PreparedStep I)) L
  simpa [freshSamplingProgram, preparedDataQueries, preparedInputQueries,
    preparedFixedGates] using h

/-- Every located source is forward: no adjoint query, input oracle or fixed gate. -/
theorem fresh_sampling_forward_only (I : Type) (L : ℕ) :
    ∀ s ∈ freshSamplingProgram I L, s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward := by
  change ∀ s ∈ compileFresh ([Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward] : List (PreparedStep I)) L,
    s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward
  induction L with
  | zero => simp [compileFresh]
  | succ L ih =>
    intro s hs
    simp only [compileFresh, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact ih t ht

/-- The actual compiled preparation and full projective-history Born mass equal
 the existing iid Bool mass. Independence is a theorem of quantum execution. -/
theorem fresh_sampling_history_prob
    {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (j₀ : I)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (L : ℕ) (os : FreshOutcomes L) :
    ProjectiveHistoryMass (freshProjectiveHistory P L os)
      (ApplyGate (evaluateFresh U (1 : Matrix I I ℂ) (freshSamplingProgram I L))
        (Qatlib.Foundations.PureStateMath.Ket (freshZero j₀ L))) =
      (invFreeBranchDist P j₀ hP U hU).probOf (freshOutcomeAt os) := by
  unfold freshSamplingProgram
  rw [preparedFresh_history_mass, freshHistoryMass_eq_prod]
  simp only [evaluatePrepared, preparedInstruction, Matrix.mul_one]
  rfl

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
