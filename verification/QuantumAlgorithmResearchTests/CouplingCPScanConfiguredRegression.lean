import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfigurationGap
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The missing-configuration obstruction and actual paid configuration
transport. The raw machines do not parse or execute repeat from the suffix. -/
namespace Tests.CouplingCPScanConfigured
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController
open scoped Classical

-- The negative uses two legal width-one words and the same actual input.
example : finiteWordLegal 1 [.h 0]=true ∧ finiteWordLegal 1 [.x 0]=true := by decide

example :
    advance [.h 0] ([] : List (Fin 1)) [] (initial 1) none =
      .ok (.silent,.running [.word [.h 0],.erase [],.word [],.repeat 0]) ∧
    advance [.x 0] ([] : List (Fin 1)) [] (initial 1) none =
      .ok (.silent,.running [.word [.x 0],.erase [],.word [],.repeat 0]) := by
  exact ⟨rfl,rfl⟩

example : ¬ ∃ F : Bits → Bits, ∀ W : List FiniteGateCode,
    F (RegisteredScanControlBits.state (initial 1 : State 1)) =
      RegisteredScanControlBits.state
        (.running [.word W,.erase [],.word [],.repeat 0] : State 1) :=
  RegisteredScanConfigurationGap.no_state_only_repeat_function

-- Explicit configuration distinguishes the two words; wire five is data.
example :
    RegisteredScanConfiguredGate.configBits [.h 0] ([] : List (Fin 1)) [] ≠
      RegisteredScanConfiguredGate.configBits [.x 0] ([] : List (Fin 1)) [] := by decide

example :
    RegisteredScanConfiguredGate.configBits [] ([⟨5,by decide⟩] : List (Fin 6)) [] ≠
      RegisteredScanConfiguredGate.configBits [] ([] : List (Fin 6)) [] := by decide

-- Both real machines are fixed before all source parameters. The complete
-- actual configuration remains in every request/response, with all bits paid.
example :
    ∃ (qa : ℕ) (A : TM0.Machine Symbol (Fin (qa+1))) (Ca : ℕ)
      (qr : ℕ) (Rsm : TM0.Machine Symbol (Fin (qr+1))) (Cr : ℕ),
      0<Ca ∧ 0<Cr ∧
      ∀ {m B R J p κ : ℕ}
        (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
        (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
        (k : ℕ) (hB : 0<B) (hcap : R+J=p+1) (b : ℕ) (hb : 0<b)
        (j : ℕ) (head : FiniteGateCode) (rest : List FiniteGateCode),
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let ts : List (Task L) := [.erase ws,.word V,.repeat j]
      W=head::rest →
      let before : State L := .running (.word (head::rest)::ts)
      let after := RegisteredScanControlBits.gateNext rest ts
      let cfg := RegisteredScanConfiguredGate.configBits W ws V
      let Da := 1+(RegisteredScanGateRecord.bits head).length+
        (RegisteredScanControlBits.gateTail rest ts).length+cfg.length
      let Dr := 1+(RegisteredScanGateRecord.bits head).length+
        (RegisteredScanControlBits.state after).length+cfg.length
      (Runs A (RegisteredScanConfiguredGate.request W ws V before)
          (RegisteredScanConfiguredGate.response W ws V head after) (Ca*Da^2) (Ca*Da^2) ∧
        advance W ws V before none=.ok (.gate head,after) ∧
        RegisteredScanGateRecord.read (RegisteredScanConfiguredGate.response W ws V head after)=
          some (head,RegisteredScanConfiguredGate.envelope W ws V after) ∧
        (RegisteredScanConfiguredGate.envelope W ws V after).length <
          (RegisteredScanConfiguredGate.envelope W ws V before).length) ∧
      Runs Rsm (RegisteredScanConfiguredGate.response W ws V head after)
        (RegisteredScanConfiguredGate.request W ws V after) (Cr*Dr^2) (Cr*Dr^2) ∧
      finiteCodeLegal L head=true := by
  obtain ⟨qa,A,Ca,hCa,hA⟩ := RegisteredScanConfiguredGate.raw_configured_gate
  obtain ⟨qr,Rsm,Cr,hCr,hR⟩ := RegisteredScanConfiguredGate.raw_resume
  refine ⟨qa,A,Ca,qr,Rsm,Cr,hCa,hCr,?_⟩
  intro m B R J p κ image pre prob ratio k hB hcap b hb j head rest
  dsimp only
  intro hword
  have hl := (RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1
  unfold finiteWordLegal at hl
  have hg := (List.all_eq_true.mp hl) head (by rw [hword]; simp)
  exact ⟨hA _ _ _ head rest _,hR _ _ _ head _,hg⟩

end Tests.CouplingCPScanConfigured
