import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeat
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControllerStorage
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One fixed raw machine expands an initial positive-repeat request by reading
the actual canonical configuration. The output is another request, before
any quantum action. This does not implement the remaining controller. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeatMachine
set_option autoImplicit false
open Turing
namespace Expand
export RegisteredScanConfiguredInitialRepeat (Slot Local Label program store)
end Expand

theorem init_eq (payload : Bits) :
    (TM2.init (.bank .reader : Expand.Slot) payload :
      TM2.Cfg (fun _ : Expand.Slot => Bool) Expand.Label Expand.Local) =
      ⟨some .start,default,Expand.store payload [] [] [] []⟩ := by
  have he : Function.update (fun _ : Expand.Slot => ([] : Bits)) (.bank .reader) payload =
      Expand.store payload [] [] [] [] := by
    funext k
    cases k with
    | bank k => cases k <;> rfl
    | counter => rfl
  exact congrArg (fun S => (⟨some .start,default,S⟩ :
    TM2.Cfg (fun _ : Expand.Slot => Bool) Expand.Label Expand.Local)) he

theorem output_eq (out : Bits) : Expand.store [] [] [] out [] =
    Function.update (fun _ : Expand.Slot => []) (.bank .output) out := by
  funext k
  cases k with
  | bank k => cases k <;> rfl
  | counter => rfl

/-- The coefficient and finite control precede every input configuration.
Both tape reversals, field parsing/copying, scratch clearing and output
serialization are paid by this actual execution. Only canonical requests
are specified; no rejection theorem for malformed strings is asserted. -/
theorem raw_initial_repeat :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (j : ℕ),
      let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial (j+1)))
        (RegisteredScanConfiguredGate.request W ws V (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j))
        (C*D^3) (C*D^3) ∧
      RegisteredScanController.advance W ws V (RegisteredScanController.initial (j+1)) none =
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler Expand.program
    (.bank .reader : Expand.Slot) (.bank .output : Expand.Slot)
  refine ⟨q,M,1000000337*C,Nat.mul_pos (by decide) hC,?_⟩
  intro N W ws V j
  dsimp only
  refine ⟨?_,RegisteredScanConfiguredInitialRepeatBits.advance_positive W ws V j⟩
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ :=
    RegisteredScanConfiguredInitialRepeat.complete_poly N W ws V j default
  let input := RegisteredScanConfiguredGate.request W ws V (RegisteredScanController.initial (j+1))
  let output := RegisteredScanConfiguredGate.request W ws V
    (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j)
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Expand.program ticks
      (TM2.init (.bank .reader : Expand.Slot) input.reverse) =
      some ⟨none,last,Function.update (fun _ => []) (.bank .output : Expand.Slot) output.reverse⟩ := by
    dsimp only [input,output]
    rw [RegisteredScanConfiguredInitialRepeatBits.request_initial,RegisteredScanConfiguredInitialRepeatBits.request_expanded,
      List.reverse_reverse,List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM input output ticks last hrun
  let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length
  have hD : 1≤D := by omega
  have hi : 1+input.length≤9*D := by
    dsimp only [input,D]
    rw [RegisteredScanConfiguredInitialRepeatBits.request_initial]
    simp only [List.length_reverse,List.length_append,List.length_cons,List.length_nil]
    omega
  have ho : 1+output.length≤16*D := by
    have h := RegisteredScanConfiguredInitialRepeatBits.request_expanded_length_le W ws V j
    dsimp only [output,D]
    omega
  have hc' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Expand.program ticks
      (TM2.init (.bank .reader : Expand.Slot) input.reverse)≤1000000000*D^3 := by
    dsimp only [input]
    rw [RegisteredScanConfiguredInitialRepeatBits.request_initial,List.reverse_reverse,init_eq]
    exact hc
  have hpow : D^2≤D^3 := by
    calc
      D^2 = D^2*1 := by ring
      _ ≤ D^2*D := Nat.mul_le_mul_left _ hD
      _ = D^3 := by ring
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Expand.program ticks
        (TM2.init (.bank .reader : Expand.Slot) input.reverse)+
      (1+output.length)^2 ≤1000000337*D^3 := by
    nlinarith
  have hb : C*((1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Expand.program ticks
        (TM2.init (.bank .reader : Expand.Slot) input.reverse)+
      (1+output.length)^2) ≤(1000000337*C)*D^3 := by
    calc
      _ ≤ C*(1000000337*D^3) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

/-- A paid composition reaches the first gate response after the silent
expansion. These are two controller transitions; the quantum gate remains
an external event for the caller to execute. -/
theorem raw_initial_first_gate :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (g : FiniteGateCode) (gs : List FiniteGateCode)
        (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ),
      let after : RegisteredScanController.State N :=
        .running [.word gs,.erase ws,.word V,.repeat j]
      let D := 1+(RegisteredScanConfiguredGate.configBits (g::gs) ws V).length+(natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request (g::gs) ws V
          (RegisteredScanController.initial (j+1)))
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after)
        (C*D^3) (C*D^3) ∧
      RegisteredScanController.advance (g::gs) ws V
        (RegisteredScanController.initial (j+1)) none =
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) ∧
      RegisteredScanController.advance (g::gs) ws V
        (RegisteredScanConfiguredInitialRepeatBits.expanded (g::gs) ws V j) none =
        .ok (.gate g,after) ∧
      RegisteredScanGateRecord.read
        (RegisteredScanConfiguredGate.response (g::gs) ws V g after) =
        some (g,RegisteredScanConfiguredGate.envelope (g::gs) ws V after) := by
  obtain ⟨qR,MR,CR,hCR,hR⟩ := raw_initial_repeat
  obtain ⟨qP,MP,CP,hCP,hP⟩ := RegisteredScanConfiguredGate.raw_configured_gate
  refine ⟨(qR+1)+qP,composeMachine MR MP,CR+256*CP+1,by omega,?_⟩
  intro N g gs ws V j
  dsimp only
  let ts : List (RegisteredScanController.Task N) := [.erase ws,.word V,.repeat j]
  let D := 1+(RegisteredScanConfiguredGate.configBits (g::gs) ws V).length+(natBits (j+1)).length
  let E := 1+(RegisteredScanGateRecord.bits g).length+
    (RegisteredScanControlBits.gateTail gs ts).length+
    (RegisteredScanConfiguredGate.configBits (g::gs) ws V).length
  have hD : 1≤D := by omega
  have hE : E≤16*D := by
    have h := RegisteredScanConfiguredInitialRepeatBits.request_expanded_length_le (g::gs) ws V j
    rw [RegisteredScanConfiguredInitialRepeatBits.request_expanded] at h
    simp only [List.length_reverse,List.length_append,
      ← RegisteredScanConfiguredInitialRepeatBits.expanded_state,
      RegisteredScanConfiguredInitialRepeatBits.expanded] at h
    rw [RegisteredScanControlBits.gate_factorization] at h
    simp only [List.length_append] at h
    dsimp only [E,D,ts]
    omega
  have hpow : D^2≤D^3 := by
    calc
      D^2 = D^2*1 := by ring
      _ ≤ D^2*D := Nat.mul_le_mul_left _ hD
      _ = D^3 := by ring
  have hsq : 1≤D^3 := by nlinarith
  obtain ⟨hr,hsilent⟩ := hR (g::gs) ws V j
  obtain ⟨hp,hgate,hread,_⟩ := hP (g::gs) ws V g gs ts
  refine ⟨?_,hsilent,hgate,hread⟩
  have hpf : CP*E^2≤256*CP*D^3 := by
    have h := Nat.pow_le_pow_left hE 2
    have h' : E^2≤256*D^3 := by nlinarith
    calc
      _ ≤ CP*(256*D^3) := Nat.mul_le_mul_left CP h'
      _ = _ := by ring
  have hclock : CR*D^3+CP*E^2+1≤(CR+256*CP+1)*D^3 := by
    calc
      _ ≤ CR*D^3+256*CP*D^3+D^3 :=
        Nat.add_le_add (Nat.add_le_add_left hpf _) hsq
      _ = _ := by ring
  have hsR : CR*D^3≤(CR+256*CP+1)*D^3 :=
    Nat.mul_le_mul_right (D^3) (by omega)
  have hsP : CP*E^2≤(CR+256*CP+1)*D^3 :=
    hpf.trans (Nat.mul_le_mul_right (D^3) (by omega))
  exact compose_runs MR MP _ _ _
    (CR*D^3) (CR*D^3) (CP*E^2) (CP*E^2)
    ((CR+256*CP+1)*D^3) ((CR+256*CP+1)*D^3)
    hr hp hclock hsR hsP

/-- Existing actual protocol reachability makes every repeat-headed task
list a singleton. No arbitrary task-tail scanner is assumed. -/
theorem reachable_repeat_tail {N n steps r : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode)
    {tail : List (RegisteredScanController.Task N)}
    (h : RegisteredScanController.Execution W ws V steps
      (RegisteredScanController.initial n) (.running (.repeat r::tail))) :
    tail=[] ∧ r≤n := by
  have hs := RegisteredScanControllerStorage.initial_execution_shape W ws V n h
  cases hs with
  | loop r hr => exact ⟨rfl,hr⟩

/-- The same fixed machine therefore covers every reachable positive repeat
branch under the same configuration, not just the first cycle. The trace
premise is the actual advance protocol, including its accepted feedback. -/
theorem raw_reachable_positive_repeat :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (n steps j : ℕ)
        (tail : List (RegisteredScanController.Task N)),
      RegisteredScanController.Execution W ws V steps
        (RegisteredScanController.initial n) (.running (.repeat (j+1)::tail)) →
      let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running (.repeat (j+1)::tail)))
        (RegisteredScanConfiguredGate.request W ws V
          (RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j)) (C*D^3) (C*D^3) ∧
      RegisteredScanController.advance W ws V (.running (.repeat (j+1)::tail)) none =
        .ok (.silent,RegisteredScanConfiguredInitialRepeatBits.expanded W ws V j) := by
  obtain ⟨q,M,C,hC,hM⟩ := raw_initial_repeat
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V n steps j tail h
  have ht := (reachable_repeat_tail W ws V h).1
  subst tail
  exact hM W ws V j

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeatMachine
