import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanInitialEmit
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A fixed raw emitter consumes the runtime field Plan, then a paid raw
reversal creates the original controller request. A second composition reaches
the first gate response. The finite controls precede every W/ws/V and counter.
The caller supplies the encoded Plan, not a source-to-Plan time certificate;
source construction and quantum action remain separate obligations. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialEmit
set_option autoImplicit false
open Turing

/-- The runtime Plan is read and executed, and the whole envelope is physically
reversed into the exact original request. Zero repetitions use the same machine. -/
theorem raw_request :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ),
        Runs M (input W ws V j)
          (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial j))
          (C*(budget W ws V j)^12) (C*(budget W ws V j)^12) := by
  obtain ⟨qE,ME,CE,hCE,hEmitter⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler.uniform_emitter_machine
  obtain ⟨qR,MR,CR,hCR,hReverse⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.reverse_machine
  refine ⟨(qE+1)+qR,composeMachine ME MR,CE+CR+1,by omega,?_⟩
  intro N W ws V j
  let E := RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)
  let B := budget W ws V j
  have hB : 1≤B := budget_pos W ws V j
  have hsize : 1+E.length≤B := envelope_le_budget W ws V j
  have hEmit : Runs ME (input W ws V j) E (CE*B^12) (CE*B^12) := by
    simpa only [input,budget,emit_plan,E,B] using (hEmitter (plan W ws V j) [] 0).1
  have hRev := hReverse E
  have hpow : B^2≤B^12 := Nat.pow_le_pow_right hB (by decide)
  have hsize2 := Nat.pow_le_pow_left hsize 2
  have hfee : CR*(1+E.length)^2≤CR*B^12 :=
    Nat.mul_le_mul_left CR (hsize2.trans hpow)
  have hone : 1≤B^12 := Nat.one_le_pow 12 B hB
  have hclock : CE*B^12+CR*(1+E.length)^2+1≤(CE+CR+1)*B^12 := by
    calc
      _ ≤ CE*B^12+CR*B^12+B^12 :=
        Nat.add_le_add (Nat.add_le_add_left hfee _) hone
      _ = _ := by ring
  have hsE : CE*B^12≤(CE+CR+1)*B^12 := Nat.mul_le_mul_right _ (by omega)
  have hsR : CR*(1+E.length)^2≤(CE+CR+1)*B^12 :=
    hfee.trans (Nat.mul_le_mul_right _ (by omega))
  exact compose_runs ME MR (input W ws V j) E E.reverse
    (CE*B^12) (CE*B^12) (CR*(1+E.length)^2) (CR*(1+E.length)^2)
    ((CE+CR+1)*B^12) ((CE+CR+1)*B^12) hEmit hRev hclock hsE hsR

/-- No gate or event is an extra input. For a nonempty word and positive
counter, the actual silent repeat expansion and gate transition follow the
generated request. The response still requires an external quantum action. -/
theorem raw_first_gate :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ),
      let after : RegisteredScanController.State N :=
        .running [.word gs,.erase ws,.word V,.repeat j]
      let B := budget (g::gs) ws V (j+1)
      Runs M (input (g::gs) ws V (j+1))
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)
        (C*B^12) (C*B^12) ∧
      RegisteredScanController.advance (g::gs) ws V (RegisteredScanController.initial (j+1)) none =
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) ∧
      RegisteredScanController.advance (g::gs) ws V
        (RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) none =
        .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after) =
        some (g,RegisteredScanConfiguredGate.envelope (g::gs) ws V after) := by
  obtain ⟨qE,ME,CE,hCE,hEmit⟩ := raw_request
  obtain ⟨qF,MF,CF,hCF,hFirst⟩ := RegisteredScanConfiguredInitialRepeatMachine.raw_initial_first_gate
  refine ⟨(qE+1)+qF,composeMachine ME MF,CE+CF+1,by omega,?_⟩
  intro N g gs ws V j
  dsimp only
  let B := budget (g::gs) ws V (j+1)
  let D := 1+(RegisteredScanConfiguredGate.configBits (g::gs) ws V).length+(natBits (j+1)).length
  have hB : 1≤B := budget_pos (g::gs) ws V (j+1)
  have hD : D≤B := counter_config_le_budget (g::gs) ws V (j+1)
  have hpow : B^3≤B^12 := Nat.pow_le_pow_right hB (by decide)
  have hfee : CF*D^3≤CF*B^12 :=
    Nat.mul_le_mul_left CF ((Nat.pow_le_pow_left hD 3).trans hpow)
  have hone : 1≤B^12 := Nat.one_le_pow 12 B hB
  have hclock : CE*B^12+CF*D^3+1≤(CE+CF+1)*B^12 := by
    calc
      _ ≤ CE*B^12+CF*B^12+B^12 :=
        Nat.add_le_add (Nat.add_le_add_left hfee _) hone
      _ = _ := by ring
  have hsE : CE*B^12≤(CE+CF+1)*B^12 := Nat.mul_le_mul_right _ (by omega)
  have hsF : CF*D^3≤(CE+CF+1)*B^12 :=
    hfee.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hf,hsilent,hgate,hread⟩ := hFirst g gs ws V j
  refine ⟨?_,hsilent,hgate,hread⟩
  exact compose_runs ME MF _ _ _ (CE*B^12) (CE*B^12) (CF*D^3) (CF*D^3)
    ((CE+CF+1)*B^12) ((CE+CF+1)*B^12) (hEmit (g::gs) ws V (j+1)) hf hclock hsE hsF

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialEmit
