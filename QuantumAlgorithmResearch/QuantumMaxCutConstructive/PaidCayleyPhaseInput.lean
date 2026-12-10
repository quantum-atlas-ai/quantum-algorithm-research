import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCountPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual preparation of the counted phase-loop input from two physical tapes.
The natural adder computes d+3 and FrameCopy counts the original word to emit
its framing header.  A transfer and the paid handoff restore raw input order.
The original word and the unused computed-count copy remain as honest residue. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseInput
inductive Slot where
  | count (k : PaidMachinCountPreparation.Slot) | frame (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Slot)
  | frameReverse | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | count (l : PaidMachinCountPreparation.Label) | frame (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.Label)
  | transfer (l : Fin 1) | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.count default⟩
abbrev Local := PaidMachinCountPreparation.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev countSlot : Slot := .count PaidMachinCountPreparation.rawSlot
abbrev wordSlot : Slot := .frame .source
abbrev outputSlot : Slot := .hand .input
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def transferCode : Fin 2 → Slot | 0 => .frame .output | _ => .frameReverse
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .count PaidMachinCountPreparation.firstSlot
  | .second => .frameReverse | k => .hand k
theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
theorem handCode_inj : Function.Injective handCode := by
  intro a b h; cases a <;> cases b <;> simp_all [handCode]
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .count l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.count Label.count (.frame default) Prod.fst
      (fun v w => (w, v.2)) (PaidMachinCountPreparation.program l)
  | .frame l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.frame Label.frame (.transfer 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.hand default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
  | .done => .load (fun _ => default) .halt
def packed (d : ℕ) (bits : Bits) : Bits := natBits (d + 3) ++ framed bits
def state (raw first second word forward reverse output : Bits) : Slot → Bits
  | .count (.work .raw) => raw | .count (.work .output) => first | .count .second => second
  | .frame .source => word | .frame .output => forward | .frameReverse => reverse
  | .hand .input => output | _ => []
def initial (d : ℕ) (bits : Bits) : Slot → Bits :=
  Function.update (Function.update (fun _ => []) countSlot (natBits d).reverse) wordSlot bits.reverse
def initialConfig (d : ℕ) (bits : Bits) : Config := ⟨some default, default, initial d bits⟩
def finalState (d : ℕ) (bits : Bits) : Slot → Bits :=
  state [] [] (natBits (d + 3)).reverse bits.reverse [] [] (packed d bits).reverse
def budget (d : ℕ) (bits : Bits) : ℕ :=
  PaidMachinCountPreparation.budget d + 10000 * (1 + bits.length) ^ 3 +
    20 * (1 + (framed bits).length) ^ 2 +
    PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (d + 3)).reverse (framed bits).reverse + 1
def sizeBudget (W : ℕ) : ℕ :=
  400000 * (1 + W) ^ 2 + 10000 * (1 + W) ^ 3 +
    20 * (3 * W + 2) ^ 2 + 100 * (4 * W + 8) ^ 2 + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc


theorem initial_state (d : ℕ) (bits : Bits) : initial d bits =
    Function.update (Function.update (fun _ => []) countSlot (natBits d).reverse) wordSlot bits.reverse := rfl

private theorem initial_eq_state (d : ℕ) (bits : Bits) :
    initial d bits = state (natBits d).reverse [] [] bits.reverse [] [] [] := by
  funext k
  cases k with
  | count k =>
    cases k with
    | work k => cases k <;> simp [initial, state, countSlot, wordSlot]
    | _ => simp [initial, state, countSlot, wordSlot]
  | frame k => cases k <;> simp [initial, state, countSlot, wordSlot]
  | frameReverse => simp [initial, state, countSlot, wordSlot]
  | hand k => cases k <;> simp [initial, state, countSlot, wordSlot]

theorem count_call (d : ℕ) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.count default), default, initial d bits⟩
      ⟨some (.frame default), default, state [] (natBits (d + 3)).reverse
        (natBits (d + 3)).reverse bits.reverse [] [] []⟩
      (PaidMachinCountPreparation.budget d) := by
  rw [initial_eq_state]
  refine lift Slot.count (fun _ _ h => Slot.count.inj h) Label.count (.frame default)
    Prod.fst (fun v w => (w, v.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinCountPreparation.program (fun _ => rfl) default _ _ _ _ _ _ _
    (PaidMachinCountPreparation.source_exec d) ?_ ?_ ?_
  · intro k
    cases k with
    | work k => cases k <;> simp [state, PaidMachinCountPreparation.input, PaidMachinCountPreparation.rawSlot]
    | _ => simp [state, PaidMachinCountPreparation.rawSlot]
  · intro k
    cases k with
    | work k => cases k <;> simp [state, PaidMachinCountPreparation.finalState,
        PaidMachinCountPreparation.firstSlot, PaidMachinCountPreparation.secondSlot]
    | _ => simp [state, PaidMachinCountPreparation.finalState,
        PaidMachinCountPreparation.firstSlot, PaidMachinCountPreparation.secondSlot]
  · intro j hj
    cases j with
    | count k => exact (hj k rfl).elim
    | frame k => cases k <;> rfl
    | frameReverse => rfl
    | hand k => cases k <;> rfl

theorem frame_call (count bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.frame default), default, state [] count count bits.reverse [] [] []⟩
      ⟨some (.transfer 0), default, state [] count count bits.reverse (framed bits) [] []⟩
      (10000 * (1 + bits.length) ^ 3) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.complete bits [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift Slot.frame (fun _ _ h => Slot.frame.inj h) Label.frame (.transfer 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FrameCopy.program (fun _ => rfl) default _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | count k => cases k with | work k => cases k <;> rfl | _ => rfl
    | frame k => exact (hj k rfl).elim
    | frameReverse => rfl
    | hand k => cases k <;> rfl

theorem transfer_call (count word frame : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0), default, state [] count count word frame [] []⟩
      ⟨some (.hand default), default, state [] count count word [] frame.reverse []⟩
      (20 * (1 + frame.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run frame [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock frame [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_inj Label.transfer (.hand default) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨frame.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | count k => cases k with | work k => cases k <;> rfl | _ => rfl
    | frame k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | frameReverse => exact (hj 1 rfl).elim
    | hand k => cases k <;> rfl

theorem hand_call (count word frame : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.hand default), default, state [] count.reverse count.reverse word [] frame.reverse []⟩
      ⟨some .done, default, state [] [] count.reverse word [] [] (count ++ frame).reverse⟩
      (PaidFractionMultiplicationAdditionHandoff.handoffBudget count.reverse frame.reverse) := by
  have e := PaidFractionMultiplicationAdditionHandoff.source_exec count.reverse frame.reverse
  simp only [← List.reverse_append] at e
  refine lift handCode handCode_inj Label.hand .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | count k =>
      cases k with
      | work k => cases k <;> first | rfl | exact (hj .first rfl).elim
      | _ => rfl
    | frame k => cases k <;> rfl
    | frameReverse => exact (hj .second rfl).elim
    | hand k => cases k <;> first | rfl | exact (hj .input rfl).elim

theorem source_exec (d : ℕ) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some default, default, initial d bits⟩
      ⟨none, default, finalState d bits⟩ (budget d bits) := by
  have e0 := count_call d bits
  have e1 := frame_call (natBits (d + 3)).reverse bits
  have e2 := transfer_call (natBits (d + 3)).reverse bits.reverse (framed bits)
  have e3 := hand_call (natBits (d + 3)) bits.reverse (framed bits)
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState d bits⟩
      ⟨none, default, finalState d bits⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .count default := rfl
  simpa only [finalState, packed, budget, hlabel] using (((e0.trans e1).trans e2).trans e3).trans e4

theorem output (d : ℕ) (bits : Bits) : finalState d bits outputSlot =
    (natBits (d + 3) ++ framed bits).reverse := rfl
theorem word_preserved (d : ℕ) (bits : Bits) : finalState d bits wordSlot = bits.reverse := rfl
theorem spare_count (d : ℕ) (bits : Bits) :
    finalState d bits (.count PaidMachinCountPreparation.secondSlot) = (natBits (d + 3)).reverse := rfl

theorem finalState_eq_updates (d : ℕ) (bits : Bits) : finalState d bits =
    Function.update (Function.update (Function.update (fun _ => []) wordSlot bits.reverse)
      (.count PaidMachinCountPreparation.secondSlot) (natBits (d + 3)).reverse)
      outputSlot (packed d bits).reverse := by
  funext k
  cases k with
  | count k =>
    cases k with
    | work k => cases k <;> simp [finalState, state, wordSlot, outputSlot]
    | _ => simp [finalState, state, wordSlot, outputSlot]
  | frame k => cases k <;> simp [finalState, state, wordSlot, outputSlot]
  | frameReverse => simp [finalState, state, wordSlot, outputSlot]
  | hand k => cases k <;> simp [finalState, state, wordSlot, outputSlot]

theorem framed_length_bound (bits : Bits) : (framed bits).length ≤ 3 * bits.length + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
  simp only [framed, List.length_append, natBits_length]
  omega

theorem output_length_bound {d : ℕ} {bits : Bits} {W : ℕ}
    (hc : (natBits d).length ≤ W) (hw : bits.length ≤ W) :
    (packed d bits).length ≤ 4 * W + 7 := by
  have hcount := PaidMachinCountPreparation.count_length_bound d
  have hframe := framed_length_bound bits
  simp only [packed, List.length_append]
  omega

theorem budget_bound {d : ℕ} {bits : Bits} {W : ℕ}
    (hc : (natBits d).length ≤ W) (hw : bits.length ≤ W) : budget d bits ≤ sizeBudget W := by
  have hcount : (natBits (d + 3)).length ≤ W + 6 :=
    (PaidMachinCountPreparation.count_length_bound d).trans (by omega)
  have hframe : (framed bits).length ≤ 3 * W + 1 := (framed_length_bound bits).trans (by omega)
  have hp := (PaidMachinCountPreparation.budget_bound d).trans
    (Nat.mul_le_mul_left 400000 (Nat.pow_le_pow_left (Nat.add_le_add_left hc 1) 2))
  have hf := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (Nat.add_le_add_left hw 1) 3)
  have ht := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hframe 1) 2)
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L := 4 * W + 7)
    (natBits (d + 3)).reverse (framed bits).reverse
    (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
  rw [show 1 + (3 * W + 1) = 3 * W + 2 by omega] at ht
  rw [show 1 + (4 * W + 7) = 4 * W + 8 by omega] at hh
  unfold budget sizeBudget
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseInput
