import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementPort
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredResultCell
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual measurement leaf's report bit in the existing native endpoints.
The report is computed by the quantum program, not supplied as an independent
Boolean. This typed refinement does not implement the missing joint control
transition between the quantum report and native entry or decode a raw wire.
Both leaf indices, including zero-weight leaves, are retained. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementFeedForward
set_option autoImplicit false
open Turing
open RegisteredScanController

/-- One fixed native continuation receives the same actual leaf's report.
The preceding write table is also fixed. Its entry is explicitly the report
latched from that leaf; the physical control handoff is not a `Runs` here. -/
theorem raw_feedback :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let tail := .erase rest::ts
      let response := RegisteredScanConfiguredMeasurement.response W ws V w tail
      let report := (RegisteredScanMeasurementPort.leaf w o).accepted
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      report=decide (o≠0) ∧
      run RegisteredScanResultCellWrite.program 1
        ⟨RegisteredScanResultCellWrite.latched report,Tape.mk₁ ((false::response).map some)⟩ =
        some ⟨2,Tape.mk₁ ((report::response).map some)⟩ ∧
      offset RegisteredScanResultCellWrite.program
        ⟨RegisteredScanResultCellWrite.latched report,Tape.mk₁ ((false::response).map some)⟩ 1=0 ∧
      TM0.step RegisteredScanResultCellWrite.program
        ⟨2,Tape.mk₁ ((report::response).map some)⟩=none ∧
      Runs M (report::response) (RegisteredScanConfiguredGate.request W ws V after)
        (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after = FixedAngle.labelResetMeasured w o (denote W ws V tail) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanMeasurementContinuation.raw_configured_continuation
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V w rest ts o
  dsimp only
  have hbit := RegisteredScanMeasurementPort.leaf_accepted w o
  obtain ⟨hr,hoff,hstop⟩ := RegisteredScanResultCellWrite.run_write
    (RegisteredScanConfiguredMeasurement.response W ws V w (.erase rest::ts))
    (RegisteredScanMeasurementPort.leaf w o).accepted
  obtain ⟨hRun,hAdvance,hDenote⟩ := hM W ws V w rest ts o
  refine ⟨hbit,hr,hoff,hstop,?_,hAdvance,hDenote⟩
  simpa only [hbit] using hRun

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementFeedForward
