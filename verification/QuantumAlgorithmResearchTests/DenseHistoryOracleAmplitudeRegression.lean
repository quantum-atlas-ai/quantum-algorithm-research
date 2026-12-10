import QuantumAlgorithmResearch.DenseHistory.PaidOracleSmallProbabilityAE
import QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlag
import QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlagBorn
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPattern
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryZipper
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A genuinely unknown single-query preparation feeds the same finite
rational-output AE word. The target is the original U|seed> Born mass, and
the M=1 resource boundary retains both Fourier macros. Actual native flag
coherence retains dirty flags and every clean predicate node. -/
set_option autoImplicit false

noncomputable section
namespace QuantumAlgorithmResearchTests.DenseHistoryOracleAmplitudeRegression

open Matrix Qatlib
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

example {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (seed : H) (S : Finset H)
    (T eps : ℚ) (hT : 0 < T) (heps : 0 < eps) :
    MeasureProb (PaidOracleSmallProbabilityAE.output T T eps U [.forward] seed S)
      (Finset.univ.filter (fun z =>
        |(Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T T eps z.1 : ℝ) -
          (T : ℝ)*MeasureProb (U *ᵥ Ket seed) S| ≤ 5*(eps : ℝ)/8)) ≥ 8/Real.pi^2 := by
  have hw : WellFormedAdjointCircuit ([.forward] : List (AdjointStep H)) := by
    simp [WellFormedAdjointCircuit.forward_cons_iff]
  have hb := (PaidOracleSmallProbabilityAE.amplitude_bounds U [.forward] seed S hU hw).2
  have hpB : (T : ℝ)*PaidOracleSmallProbabilityAE.amplitude U [.forward] seed S ≤
      (T : ℝ) := by
    have ht : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
    exact (mul_le_mul_of_nonneg_left hb ht).trans_eq (mul_one _)
  simpa only [PaidOracleSmallProbabilityAE.amplitude, evaluate, instructionMatrix,
    Matrix.mul_one] using
    PaidOracleSmallProbabilityAE.success_actual_mass T T eps hT heps U [.forward]
      seed S hU hw hpB

example {H : Type} [Fintype H] [DecidableEq H]
    (Aword : List (AdjointStep H)) (seed : H) (S : Finset H)
    (hw : WellFormedAdjointCircuit Aword) :
    adjointQueryCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions 1 Aword seed S) =
        adjointQueryCount Aword ∧
      adjointGateCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions 1 Aword seed S) =
        adjointGateCount Aword + 2 := by
  simpa using
    (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.resources 1 (by decide) Aword seed S hw).2

example {S : Type} [Fintype S] [DecidableEq S] (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (ψ : QState (S × (Reg m × Bool))) :
    evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m) *ᵥ
      (NativeProjectorFlag.frame m *ᵥ ψ) = NativeProjectorFlag.targetFrame m *ᵥ ψ :=
  NativeProjectorFlag.coherent m O ψ

example {S : Type} [Fintype S] [DecidableEq S] (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (ψ : QState (S × Reg m)) :
    MeasureProb
      (evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m) *ᵥ
        (NativeProjectorFlagBorn.inputFrame m *ᵥ ψ))
      (Finset.univ.filter (fun z => z.2 (NativeProjectorFlag.flagWire m) = false)) =
        MeasureProb ψ (Finset.univ.filter (fun y => y.2 = ZeroStr m)) :=
  NativeProjectorFlagBorn.whole_born m O ψ

example (α T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    TaylorQueryPattern.pattern (TaylorFiniteEvolution.instructions α α T s r a n seed) =
      TaylorQueryPattern.pattern (TaylorFiniteEvolution.instructions α α 0 s r a n seed) :=
  TaylorQueryPattern.finiteEvolution_time_independent α α T α α 0 s r a n seed seed

/-- Two different known runs share the actual forward/backward source tokens.
This checks finite emission and its ledger; coherent branch semantics is a
separate unproved obligation. -/
example (b : ℕ) :
    let t : List (TaylorQueryInstructions.Instruction 1) := [.known (.x 0), .forward, .backward]
    let f : List (TaylorQueryInstructions.Instruction 1) := [.forward, .known (.h 0), .backward]
    ∃ word, TaylorQueryZipper.produce t f b = some word ∧
      TaylorQueryInstructions.Legal word ∧ TaylorQueryInstructions.queryCount word = 2 ∧
      TaylorQueryInstructions.gateCount word ≤ 68 := by
  dsimp only
  let t : List (TaylorQueryInstructions.Instruction 1) := [.known (.x 0), .forward, .backward]
  let f : List (TaylorQueryInstructions.Instruction 1) := [.forward, .known (.h 0), .backward]
  have hp : TaylorQueryPattern.pattern t = TaylorQueryPattern.pattern f := rfl
  obtain ⟨word, he, hl, _, hq, hg⟩ := TaylorQueryZipper.produce_spec t f b hp
  refine ⟨word, he, hl, ?_, ?_⟩
  · simpa [t, TaylorQueryInstructions.queryCount, TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount] using hq
  · simpa [t, f, TaylorQueryInstructions.queryCount, TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount, TaylorQueryInstructions.gateCount] using hg

end QuantumAlgorithmResearchTests.DenseHistoryOracleAmplitudeRegression
