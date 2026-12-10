import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateExchange
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoop
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-!
# Paid action-mode `10` stripping and gate-reply resumption

When the classical dispatcher or silent driver loop halts on a `.gate g` event,
it emits `RegisteredScanDispatcher.reply W ws V (.gate g) s`, which equals
`[true, false] ++ RegisteredScanConfiguredGate.response W ws V g s`.

Unlike `RegisteredScanResultCellPreparation` (which strips `[true, false]` and
prepends `false :: ...` for a measurement result cell), the gate branch does not
reserve a measurement outcome cell: to resume the classical dispatcher or driver
loop after the gate record `g` is consumed, the raw machine must strip both the
2-bit action-mode header `[true, false]` and the variable-length gate record
`RegisteredScanGateRecord.bits g`, then reverse the remaining state-and-config
envelope to form `RegisteredScanConfiguredGate.request W ws V s`.

This file constructs:
1. `strip_raw_machine`: a single fixed finite-control raw Turing machine that
   consumes `[true, false] ++ payload` and emits `payload` with quadratic
   resource bounds in `1 + payload.length`, paying for both reversals, both
   mode-bit pops, and full raw I/O.
2. `raw_mode_gate_response` and `raw_configured_mode_resume`: composition of
   `strip_raw_machine` with `RegisteredScanGateResponseMachine.raw_machine`,
   turning `RegisteredScanDispatcher.reply W ws V (.gate g) s` directly into
   `RegisteredScanConfiguredGate.request W ws V s`.
3. `raw_mode_resume_step`, `raw_mode_resume_loop`, and `raw_mode_resume_first_event`:
   compositions with `RegisteredScanDispatcher.raw_step` and
   `RegisteredScanDriverLoop.raw_loop` that advance from a gate reply to the next
   dispatcher reply or next visible external event reply.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume
set_option autoImplicit false
open Turing
open RegisteredScanController
open RegisteredScanDriverLoopTrace (FirstEvent)

abbrev Slot := Fin 2
abbrev Local := Option Bool
inductive Label where | first (l : Fin 1) | prepare | second (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.first 0⟩

def store (result work : Bits) : Slot → Bits | 0 => result | _ => work
def getIO (v : Local) : Option Bool := v
def putIO (_ : Local) (v : Option Bool) : Local := v
theorem putIO_get (v : Local) : putIO v (getIO v) = v := rfl

def secondCode : Fin 2 → Slot | 0 => 1 | _ => 0

/-- Paid two-stack program that transfers input to the work stack, pops the
two canonical action-mode bits `[true, false]`, and transfers the remaining
payload back to the output stack without pushing a result cell. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .first l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.first .prepare getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .prepare => .pop 1 (fun v _ => v) (.pop 1 (fun v _ => v) (.goto (fun _ => .second 0)))
  | .second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt secondCode Label.second .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem store_zero (a b : Bits) : store a b 0 = a := rfl
theorem store_one (a b : Bits) : store a b 1 = b := rfl
theorem store_update_zero (a b bits : Bits) :
    Function.update (store a b) 0 bits = store bits b := by funext k; fin_cases k <;> rfl
theorem store_update_one (a b bits : Bits) :
    Function.update (store a b) 1 bits = store a bits := by funext k; fin_cases k <;> rfl
theorem store_pair (a b : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b = store a b := by
  funext k; fin_cases k <;> rfl

/-- The first actual transfer restores the input's forward reading order. -/
theorem first_call (input : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.first 0), v, store input []⟩
      ⟨some .prepare, none, store [] input.reverse⟩
      (input.length * (2 * input.length + 5) + 3) := by
  obtain ⟨hN, hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.first .prepare getIO putIO
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (input.length + 1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input [] v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    id_eq, putIO, store_pair, List.append_nil] at hN hNC
  refine ⟨_, hN, ?_⟩
  rw [hNC, ← store_pair, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

/-- Two real pops remove the canonical action-mode bits `[true, false]` from
the work stack, exposing the exact remaining payload. -/
theorem prepare_call (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prepare, v, store [] ([true, false] ++ payload)⟩
      ⟨some (.second 0), v, store [] payload⟩ (4 * payload.length + 16) := by
  refine ⟨1, ?_, ?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun, TM2.step, program, TM2.stepAux,
      store_zero, store_one, store_update_zero, store_update_one]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, TM2.step, program, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_zero, store_one, store_update_zero, store_update_one]
    omega

def secondFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 1) (S 0)
theorem secondFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    secondFrame S (secondCode k) = S k := by fin_cases k <;> rfl
theorem secondFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    secondFrame (Function.update S k bits) = Function.update (secondFrame S) (secondCode k) bits := by
  funext j; fin_cases k <;> fin_cases j <;> rfl
theorem secondFrame_pair (a b : Bits) : secondFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b) = store b a := by
  funext k; fin_cases k <;> rfl

/-- The second actual transfer puts the payload reverse into the output bank
and empties the work bank completely. -/
theorem second_call (payload result : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.second 0), v, store result payload⟩
      ⟨some .done, none, store (payload.reverse ++ result) []⟩
      (payload.length * (2 * (payload.length + result.length) + 5) + 3) := by
  obtain ⟨hN, hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution secondCode Label.second .done getIO putIO
    secondFrame secondFrame_at secondFrame_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (payload.length + 1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run payload result v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    putIO, secondFrame_pair] at hN hNC
  exact ⟨_, hN, by rw [hNC, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (out : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, none, store out []⟩
      ⟨none, none, store out []⟩ 1 := ⟨1, rfl, Nat.le_refl _⟩

/-- The initial finite local may be arbitrary. The final store contains only
`payload.reverse`, ready for the ordinary clean raw compiler. -/
theorem complete_poly (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.first 0), v, store ([true, false] ++ payload).reverse []⟩
      ⟨none, none, store payload.reverse []⟩ (1000 * (1 + payload.length) ^ 2) := by
  have hF := first_call ([true, false] ++ payload).reverse v
  simp only [List.reverse_reverse, List.length_reverse] at hF
  have hP := prepare_call payload none
  have hS := second_call payload [] none
  have hD := done_call (payload.reverse ++ [])
  have he := ((hF.trans hP).trans hS).trans hD
  have hfee : ([true, false] ++ payload).length * (2 * ([true, false] ++ payload).length + 5) + 3 +
      (4 * payload.length + 16) + (payload.length * (2 * (payload.length + ([] : Bits).length) + 5) + 3) + 1 ≤
      1000 * (1 + payload.length) ^ 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    nlinarith
  simpa only [List.append_nil] using he.mono hfee

theorem init_eq (payload : Bits) :
    (TM2.init (0 : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local) =
      ⟨some (.first 0), none, store payload []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) 0 payload = store payload [] := by
    funext k; fin_cases k <;> rfl
  exact congrArg (fun S => (⟨some (.first 0), none, S⟩ :
    TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (out : Bits) : store out [] = Function.update (fun _ : Slot => []) 0 out := by
  funext k; fin_cases k <;> rfl

/-- One fixed finite raw machine strips the two action-mode bits `[true, false]`
and emits `payload` for every payload, with whole raw I/O charged. -/
theorem strip_raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ payload : Bits, Runs M ([true, false] ++ payload) payload
        (C * (1 + payload.length) ^ 2) (C * (1 + payload.length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (0 : Slot) (0 : Slot)
  refine ⟨q, M, 2000 * C, Nat.mul_pos (by decide) hC, ?_⟩
  intro payload
  obtain ⟨ticks, hr, hc⟩ := complete_poly payload none
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (0 : Slot) ([true, false] ++ payload).reverse) =
      some ⟨none, none, Function.update (fun _ => []) (0 : Slot) payload.reverse⟩ := by
    rw [init_eq, ← output_eq]
    exact hr
  have hraw := hM ([true, false] ++ payload) payload ticks none hrun
  let D := 1 + payload.length
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (0 : Slot) ([true, false] ++ payload).reverse) ≤ 1000 * D ^ 2 := by
    rw [init_eq]
    exact hc
  have hi : 1 + ([true, false] ++ payload).length ≤ 3 * D := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    dsimp only [D]
    omega
  have ho : 1 + payload.length ≤ 2 * D := by
    dsimp only [D]
    omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1 + ([true, false] ++ payload).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init (0 : Slot) ([true, false] ++ payload).reverse) +
      (1 + payload.length) ^ 2 ≤ 2000 * D ^ 2 := by
    calc
      _ ≤ (3 * D) ^ 2 + 1000 * D ^ 2 + (2 * D) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hi2 hclock) ho2
      _ = 1013 * D ^ 2 := by ring
      _ ≤ 2000 * D ^ 2 := Nat.mul_le_mul_right (D ^ 2) (by decide)
  have hb : C * ((1 + ([true, false] ++ payload).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init (0 : Slot) ([true, false] ++ payload).reverse) +
      (1 + payload.length) ^ 2) ≤ (2000 * C) * (1 + payload.length) ^ 2 := by
    calc
      _ ≤ C * (2000 * (1 + payload.length) ^ 2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

/-- Exact factorization of a dispatcher gate reply into the two action-mode
bits `[true, false]` followed by `RegisteredScanConfiguredGate.response`. -/
theorem reply_gate_factor {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N) :
    RegisteredScanDispatcher.reply W ws V (.gate g) s =
      [true, false] ++ RegisteredScanConfiguredGate.response W ws V g s := rfl

/-- One fixed finite raw machine strips the `[true, false]` action-mode header
and the variable-length gate record `RegisteredScanGateRecord.bits g`, then
emits `tail.reverse` for the next-step request contract. -/
theorem raw_mode_gate_response :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ (g : FiniteGateCode) (tail : Bits),
        let D := 1 + (RegisteredScanGateRecord.bits g).length + tail.length
        Runs M ([true, false] ++ RegisteredScanGateRecord.bits g ++ tail)
          tail.reverse
          (C * D ^ 2) (C * D ^ 2) := by
  obtain ⟨qS, MS, CS, hCS, hMS⟩ := strip_raw_machine
  obtain ⟨qR, MR, CR, hCR, hMR⟩ := RegisteredScanGateResponseMachine.raw_machine
  refine ⟨(qS + 1) + qR, composeMachine MS MR, CS + CR + 1, by omega, ?_⟩
  intro g tail
  dsimp only
  let D := 1 + (RegisteredScanGateRecord.bits g).length + tail.length
  let payload := RegisteredScanGateRecord.bits g ++ tail
  have h1 := hMS payload
  have h2 := hMR g tail
  have hin : [true, false] ++ payload =
      [true, false] ++ RegisteredScanGateRecord.bits g ++ tail := by
    simp [payload]
  have hlen : 1 + payload.length = D := by
    simp only [payload, D, List.length_append]
    omega
  rw [hin, hlen] at h1
  change Runs MR payload tail.reverse (CR * D ^ 2) (CR * D ^ 2) at h2
  have hD : 1 ≤ D ^ 2 := by
    have : 1 ≤ D := by dsimp only [D]; omega
    nlinarith
  have hclock : CS * D ^ 2 + CR * D ^ 2 + 1 ≤ (CS + CR + 1) * D ^ 2 := by
    calc
      CS * D ^ 2 + CR * D ^ 2 + 1 ≤ CS * D ^ 2 + CR * D ^ 2 + D ^ 2 :=
        Nat.add_le_add_left hD _
      _ = (CS + CR + 1) * D ^ 2 := by ring
  have hsS : CS * D ^ 2 ≤ (CS + CR + 1) * D ^ 2 :=
    Nat.mul_le_mul_right (D ^ 2) (by omega)
  have hsR : CR * D ^ 2 ≤ (CS + CR + 1) * D ^ 2 :=
    Nat.mul_le_mul_right (D ^ 2) (by omega)
  exact compose_runs MS MR
    ([true, false] ++ RegisteredScanGateRecord.bits g ++ tail)
    payload
    tail.reverse
    (CS * D ^ 2) (CS * D ^ 2) (CR * D ^ 2) (CR * D ^ 2)
    ((CS + CR + 1) * D ^ 2) ((CS + CR + 1) * D ^ 2)
    h1 h2 hclock hsS hsR

/-- One fixed finite raw machine consumes a full configured dispatcher gate
reply `RegisteredScanDispatcher.reply W ws V (.gate g) s` and emits the
next-step configured request `RegisteredScanConfiguredGate.request W ws V s`. -/
theorem raw_configured_mode_resume :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (g : FiniteGateCode) (s : State N),
        let D := 1 + (RegisteredScanGateRecord.bits g).length +
          (RegisteredScanControlBits.state s).length +
          (RegisteredScanConfiguredGate.configBits W ws V).length
        Runs M (RegisteredScanDispatcher.reply W ws V (.gate g) s)
          (RegisteredScanConfiguredGate.request W ws V s)
          (C * D ^ 2) (C * D ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_mode_gate_response
  refine ⟨q, M, C, hC, ?_⟩
  intro N W ws V g s
  dsimp only
  have h := hM g (RegisteredScanConfiguredGate.envelope W ws V s)
  simpa only [RegisteredScanDispatcher.reply, RegisteredScanEventRecord.bits,
    RegisteredScanConfiguredGate.request, RegisteredScanConfiguredGate.envelope,
    List.append_assoc, List.length_append, Nat.add_assoc] using h

/-- One fixed finite raw machine consumes a gate reply
`RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts)` and
directly executes the next classical dispatcher step to emit
`RegisteredScanDispatcher.reply W ws V pair.1 pair.2` where
`pair = tickResult (tick W ws V ts)`. -/
theorem raw_mode_resume_step :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps : ℕ}
        (previous : FiniteGateCode) {ts : List (Task N)},
        Execution W ws V steps (initial n) (.running ts) →
        let pair := tickResult (tick W ws V ts)
        let D := 1 + (RegisteredScanGateRecord.bits previous).length +
          (RegisteredScanControlBits.state (.running ts)).length +
          (RegisteredScanConfiguredGate.configBits W ws V).length
        Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
          (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
          (C * D ^ 3) (C * D ^ 3) ∧
        advance W ws V (.running ts) none = .ok pair := by
  obtain ⟨qR, MR, CR, hCR, hMR⟩ := raw_configured_mode_resume
  obtain ⟨qD, MD, CD, hCD, hMD⟩ := RegisteredScanDispatcher.raw_step
  refine ⟨(qR + 1) + qD, composeMachine MR MD, CR + CD + 1, by omega, ?_⟩
  intro N W ws V n steps previous ts hex
  dsimp only
  let pair := tickResult (tick W ws V ts)
  let D := 1 + (RegisteredScanGateRecord.bits previous).length +
    (RegisteredScanControlBits.state (.running ts)).length +
    (RegisteredScanConfiguredGate.configBits W ws V).length
  let E := 1 + (RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
  have h1 := hMR W ws V previous (.running ts)
  change Runs MR
    (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (CR * D ^ 2) (CR * D ^ 2) at h1
  obtain ⟨h2, hadv⟩ := hMD W ws V hex
  change Runs MD
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
    (CD * E ^ 3) (CD * E ^ 3) at h2
  refine ⟨?_, hadv⟩
  have hED : E ≤ D := by
    dsimp only [E, D, RegisteredScanConfiguredGate.envelope]
    simp only [List.length_append]
    omega
  have hE3 : E ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hED 3
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hD23 : D ^ 2 ≤ D ^ 3 := by
    calc
      D ^ 2 = D ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ D ^ 2 * D := Nat.mul_le_mul_left (D ^ 2) hD1
      _ = D ^ 3 := by ring
  have h1D3 : 1 ≤ D ^ 3 := by nlinarith
  have hclock : CR * D ^ 2 + CD * E ^ 3 + 1 ≤ (CR + CD + 1) * D ^ 3 := by
    calc
      CR * D ^ 2 + CD * E ^ 3 + 1 ≤
          CR * D ^ 3 + CD * D ^ 3 + D ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CR hD23)
          (Nat.mul_le_mul_left CD hE3)) h1D3
      _ = (CR + CD + 1) * D ^ 3 := by ring
  have hsR : CR * D ^ 2 ≤ (CR + CD + 1) * D ^ 3 := by
    calc
      CR * D ^ 2 ≤ CR * D ^ 3 := Nat.mul_le_mul_left CR hD23
      _ ≤ (CR + CD + 1) * D ^ 3 := Nat.mul_le_mul_right (D ^ 3) (by omega)
  have hsD : CD * E ^ 3 ≤ (CR + CD + 1) * D ^ 3 := by
    calc
      CD * E ^ 3 ≤ CD * D ^ 3 := Nat.mul_le_mul_left CD hE3
      _ ≤ (CR + CD + 1) * D ^ 3 := Nat.mul_le_mul_right (D ^ 3) (by omega)
  exact compose_runs MR MD
    (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (RegisteredScanDispatcher.reply W ws V pair.1 pair.2)
    (CR * D ^ 2) (CR * D ^ 2) (CD * E ^ 3) (CD * E ^ 3)
    ((CR + CD + 1) * D ^ 3) ((CR + CD + 1) * D ^ 3)
    h1 h2 hclock hsR hsD

/-- Whenever `advance W ws V before none = .ok (.gate previous, nextState)`,
the length of the emitted gate record `previous` plus the serialized next-state
length equals the serialized pre-gate state length. -/
theorem advance_gate_state_length {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) (before nextState : State N)
    (previous : FiniteGateCode)
    (hprev : advance W ws V before none = .ok (.gate previous, nextState)) :
    (RegisteredScanGateRecord.bits previous).length +
      (RegisteredScanControlBits.state nextState).length =
      (RegisteredScanControlBits.state before).length := by
  cases before with
  | pending w tail =>
    simp [advance] at hprev
  | finished =>
    simp [advance] at hprev
  | running tasks =>
    rcases tasks with _ | ⟨t, tail⟩
    · simp [advance, tick, tickResult] at hprev
    · cases t with
      | word gs =>
        rcases gs with _ | ⟨g, rest⟩
        · simp [advance, tick, tickResult] at hprev
        · simp only [advance, tick, tickResult, Except.ok.injEq, Prod.mk.injEq,
            Event.gate.injEq] at hprev
          rcases hprev with ⟨rfl, rfl⟩
          rw [RegisteredScanControlBits.gate_factorization g rest tail]
          have hnext : State.running (Task.word rest :: tail) =
              RegisteredScanControlBits.gateNext rest tail := rfl
          rw [hnext, RegisteredScanControlBits.next_factorization rest tail]
          simp only [List.length_append]
          omega
      | erase wires =>
        rcases wires with _ | ⟨w, rest⟩ <;>
          simp [advance, tick, tickResult] at hprev
      | «repeat» j =>
        rcases j with _ | j <;>
          simp [advance, tick, tickResult] at hprev

/-- Consequently, after any gate transition `advance W ws V before none = .ok (.gate previous, nextState)`,
the combined length of the gate record `previous` and the configured envelope of `nextState`
equals the configured envelope length of `before`. -/
theorem advance_gate_envelope_eq {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) (before nextState : State N)
    (previous : FiniteGateCode)
    (hprev : advance W ws V before none = .ok (.gate previous, nextState)) :
    1 + (RegisteredScanGateRecord.bits previous).length +
      (RegisteredScanControlBits.state nextState).length +
      (RegisteredScanConfiguredGate.configBits W ws V).length =
      1 + (RegisteredScanConfiguredGate.envelope W ws V before).length := by
  have hlen := advance_gate_state_length W ws V before nextState previous hprev
  simp only [RegisteredScanConfiguredGate.envelope, List.length_append]
  omega

/-- Deterministic uniqueness of `FirstEvent`. -/
theorem firstEvent_unique {N : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {ts : List (Task N)}
    {k₁ k₂ : ℕ} {e₁ e₂ : Event N} {s₁ s₂ : State N}
    (h₁ : FirstEvent W ws V ts k₁ e₁ s₁)
    (h₂ : FirstEvent W ws V ts k₂ e₂ s₂) :
    k₁ = k₂ ∧ e₁ = e₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing k₂ e₂ s₂ with
  | stop hs₁ hne₁ =>
    cases h₂ with
    | stop hs₂ _ =>
      rw [hs₁] at hs₂
      injection hs₂ with hpair
      injection hpair with he hs
      subst he hs
      exact ⟨rfl, rfl, rfl⟩
    | silent hs₂ _ =>
      rw [hs₁] at hs₂
      injection hs₂ with hpair
      injection hpair with he _
      exact False.elim (hne₁ he)
  | silent hs₁ _ ih =>
    cases h₂ with
    | stop hs₂ hne₂ =>
      rw [hs₁] at hs₂
      injection hs₂ with hpair
      injection hpair with he _
      exact False.elim (hne₂ he.symm)
    | silent hs₂ rest₂ =>
      rw [hs₁] at hs₂
      injection hs₂ with hpair
      injection hpair with _ hs
      injection hs with htail
      subst htail
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂
      exact ⟨rfl, rfl, rfl⟩

/-- One fixed finite raw machine consumes a gate reply produced by an actual
reachable gate transition `advance W ws V before none = .ok (.gate previous, .running ts)`
and reaches the first external event `(event, next)` of `.running ts` within
`C * k * (budgetBits W ws V n) ^ 3` time and space. -/
theorem raw_mode_resume_loop :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps : ℕ}
        {before : State N} (previous : FiniteGateCode) {ts : List (Task N)},
        Execution W ws V steps (initial n) before →
        advance W ws V before none = .ok (.gate previous, .running ts) →
        ∃ (k : ℕ) (event : Event N) (next : State N),
          FirstEvent W ws V ts k event next ∧ 1 ≤ k ∧
          k ≤ stateBudget W ws V (.running ts) ∧ event ≠ .silent ∧
          Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
            (RegisteredScanDispatcher.reply W ws V event next)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
            (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨qR, MR, CR, hCR, hMR⟩ := raw_configured_mode_resume
  obtain ⟨qL, ML, CL, hCL, hML⟩ := RegisteredScanDriverLoop.raw_loop
  refine ⟨(qR + 1) + qL, composeMachine MR ML, 10000 * CR + CL + 1, by omega, ?_⟩
  intro N W ws V n steps before previous ts hexBefore hprev
  let D := 1 + (RegisteredScanGateRecord.bits previous).length +
    (RegisteredScanControlBits.state (.running ts)).length +
    (RegisteredScanConfiguredGate.configBits W ws V).length
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
  have hexAfter : Execution W ws V (steps + 1) (initial n) (.running ts) :=
    RegisteredScanDriverLoopTrace.execution_snoc hexBefore hprev
  have h1 := hMR W ws V previous (.running ts)
  change Runs MR
    (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (CR * D ^ 2) (CR * D ^ 2) at h1
  obtain ⟨k, event, next, hfirst, hk1, hkle, hne, h2⟩ := hML W ws V hexAfter
  change Runs ML
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (RegisteredScanDispatcher.reply W ws V event next)
    (CL * k * B ^ 3) (CL * k * B ^ 3) at h2
  refine ⟨k, event, next, hfirst, hk1, hkle, hne, ?_⟩
  have hDeq : D = 1 + (RegisteredScanConfiguredGate.envelope W ws V before).length :=
    advance_gate_envelope_eq W ws V before (.running ts) previous hprev
  have hDle : D ≤ 100 * B := by
    rw [hDeq]
    exact RegisteredScanDriverLoopStorage.reachable_bound W ws V n hexBefore
  have hD2 : D ^ 2 ≤ 10000 * B ^ 2 := by
    have hpow := Nat.pow_le_pow_left hDle 2
    calc
      D ^ 2 ≤ (100 * B) ^ 2 := hpow
      _ = 10000 * B ^ 2 := by ring
  have hB1 : 1 ≤ B := RegisteredScanDriverLoopStorage.base_pos W ws V n
  have hB23 : B ^ 2 ≤ B ^ 3 := by
    calc
      B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left (B ^ 2) hB1
      _ = B ^ 3 := by ring
  have hB3_kB3 : B ^ 3 ≤ k * B ^ 3 := by
    calc
      B ^ 3 = 1 * B ^ 3 := (Nat.one_mul _).symm
      _ ≤ k * B ^ 3 := Nat.mul_le_mul_right (B ^ 3) hk1
  have hD2_kB3 : D ^ 2 ≤ 10000 * (k * B ^ 3) := by
    calc
      D ^ 2 ≤ 10000 * B ^ 2 := hD2
      _ ≤ 10000 * B ^ 3 := Nat.mul_le_mul_left 10000 hB23
      _ ≤ 10000 * (k * B ^ 3) := Nat.mul_le_mul_left 10000 hB3_kB3
  have h1_kB3 : 1 ≤ k * B ^ 3 := by
    have : 1 ≤ B ^ 3 := by nlinarith
    exact Nat.le_trans this hB3_kB3
  have hCRD : CR * D ^ 2 ≤ (10000 * CR) * (k * B ^ 3) := by
    calc
      CR * D ^ 2 ≤ CR * (10000 * (k * B ^ 3)) := Nat.mul_le_mul_left CR hD2_kB3
      _ = (10000 * CR) * (k * B ^ 3) := by ring
  have hclock : CR * D ^ 2 + CL * k * B ^ 3 + 1 ≤
      (10000 * CR + CL + 1) * k * B ^ 3 := by
    calc
      CR * D ^ 2 + CL * k * B ^ 3 + 1 ≤
          (10000 * CR) * (k * B ^ 3) + CL * (k * B ^ 3) + (k * B ^ 3) := by
        have hCL_eq : CL * k * B ^ 3 = CL * (k * B ^ 3) := by ring
        rw [hCL_eq]
        exact Nat.add_le_add (Nat.add_le_add hCRD (Nat.le_refl _)) h1_kB3
      _ = (10000 * CR + CL + 1) * k * B ^ 3 := by ring
  have hsR : CR * D ^ 2 ≤ (10000 * CR + CL + 1) * k * B ^ 3 := by
    calc
      CR * D ^ 2 ≤ (10000 * CR) * (k * B ^ 3) := hCRD
      _ ≤ (10000 * CR + CL + 1) * (k * B ^ 3) :=
        Nat.mul_le_mul_right (k * B ^ 3) (by omega)
      _ = (10000 * CR + CL + 1) * k * B ^ 3 := by ring
  have hsL : CL * k * B ^ 3 ≤ (10000 * CR + CL + 1) * k * B ^ 3 := by
    calc
      CL * k * B ^ 3 = CL * (k * B ^ 3) := by ring
      _ ≤ (10000 * CR + CL + 1) * (k * B ^ 3) :=
        Nat.mul_le_mul_right (k * B ^ 3) (by omega)
      _ = (10000 * CR + CL + 1) * k * B ^ 3 := by ring
  exact compose_runs MR ML
    (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
    (RegisteredScanConfiguredGate.request W ws V (.running ts))
    (RegisteredScanDispatcher.reply W ws V event next)
    (CR * D ^ 2) (CR * D ^ 2) (CL * k * B ^ 3) (CL * k * B ^ 3)
    ((10000 * CR + CL + 1) * k * B ^ 3) ((10000 * CR + CL + 1) * k * B ^ 3)
    h1 h2 hclock hsR hsL

/-- Direct instantiation of `raw_mode_resume_loop` for any explicit `FirstEvent`
certificate. -/
theorem raw_mode_resume_first_event :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) {n steps k : ℕ}
        {before : State N} (previous : FiniteGateCode) {ts : List (Task N)}
        {event : Event N} {next : State N},
        Execution W ws V steps (initial n) before →
        advance W ws V before none = .ok (.gate previous, .running ts) →
        FirstEvent W ws V ts k event next →
        Runs M (RegisteredScanDispatcher.reply W ws V (.gate previous) (.running ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3)
          (C * k * (RegisteredScanDriverLoopStorage.budgetBits W ws V n) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := raw_mode_resume_loop
  refine ⟨q, M, C, hC, ?_⟩
  intro N W ws V n steps k before previous ts event next hexBefore hprev hfirst
  obtain ⟨k', event', next', hfirst', _, _, _, hrun⟩ :=
    hM W ws V previous hexBefore hprev
  obtain ⟨rfl, rfl, rfl⟩ := firstEvent_unique hfirst hfirst'
  exact hrun

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanActionModeResume
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanActionModeResume
  (Slot Local Label store getIO putIO putIO_get secondCode program
   first_call prepare_call second_call done_call complete_poly
   strip_raw_machine reply_gate_factor raw_mode_gate_response
   raw_configured_mode_resume raw_mode_resume_step
   advance_gate_state_length advance_gate_envelope_eq
   firstEvent_unique raw_mode_resume_loop raw_mode_resume_first_event)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanActionModeResume
