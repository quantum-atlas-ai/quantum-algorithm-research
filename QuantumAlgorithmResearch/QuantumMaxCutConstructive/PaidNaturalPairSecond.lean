import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A paid projection of the second original natural field. The first field is
actually parsed, both retained byproducts are drained, the local reader state
is reset, and the remaining physical reader tape is transferred to output. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPairSecond
set_option backward.isDefEq.respectTransparency false in
inductive Slot where
  | raw | reader | markers | payload | value | temporary | discard | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drain (discard : Bool) (l : Fin 1)
  | reset | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output

def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
  | .temporary => .temporary | .output => .discard
def drainSlot (discard : Bool) : Slot := if discard then .discard else .value
def afterDrain (discard : Bool) : Label := if discard then .reset else .drain true 0
def transferCode : Fin 2 → Slot | 0 => .reader | _ => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.drain false 0) id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain discard l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => drainSlot discard)
      (Label.drain discard) (afterDrain discard) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .transfer 0))
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

def state (raw reader value discard output : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .value => value | .discard => discard | .output => output | _ => []
def input (a b : ℕ) : Bits := natBits a ++ natBits b
def initial (a b : ℕ) : Config := TM2.init rawSlot (input a b).reverse
def finalState (b : ℕ) : Slot → Bits := Function.update (fun _ => []) outputSlot (natBits b).reverse
def readLast (a : ℕ) : Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField a.bits none), none)
def drainFee (bits : Bits) : ℕ := bits.length ^ 2 + 3 * bits.length + 3
def budget (a b : ℕ) : ℕ := 520 * (1 + (input a b).length) ^ 2 + drainFee a.bits +
  drainFee (natBits a).reverse + 20 * (1 + (natBits b).length) ^ 2 + 2

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem start_call (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b)
    ⟨some (.read (.read .unary)), default, state [] (input a b) [] [] []⟩
    (20 * (1 + (input a b).length) ^ 2) := by
  have hi : initial a b = ⟨some (.start 0), default, state (input a b).reverse [] [] [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) rawSlot (input a b).reverse⟩ : Config) = _
    congr 1
    funext k; cases k <;> simp [rawSlot, state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (input a b).reverse [] (default : Symbol)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (input a b).reverse [] (default : Symbol)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode])
    Label.start (.read (.read .unary)) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨(input a b).length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

private theorem read_call (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.read (.read .unary)), default, state [] (input a b) [] [] []⟩
    ⟨some (.drain false 0), readLast a, state [] (natBits b) a.bits (natBits a).reverse []⟩
    (500 * (1 + (input a b).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete a (natBits b) [] (default : Local)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift readCode (by intro a b h; cases a <;> cases b <;> simp_all [readCode])
    Label.read (.drain false 0) id (fun _ w => w) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) default _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim

private theorem drain_call (discard : Bool) (reader value junk : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain discard 0), v, state [] reader value junk []⟩
      ⟨some (afterDrain discard), putIO v none,
        state [] reader (if discard then value else []) (if discard then [] else junk) []⟩
      (drainFee (if discard then junk else value)) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (if discard then junk else value) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (if discard then junk else value) (getIO v)
  refine lift (fun _ : Fin 1 => drainSlot discard) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain discard) (afterDrain discard) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨(if discard then junk else value).length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; cases discard <;> rfl
  · intro k; fin_cases k; cases discard <;> rfl
  · intro j hj; cases discard <;> cases j <;> first | rfl | exact (hj 0 rfl).elim

private theorem transfer_call (b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.transfer 0), default, state [] (natBits b) [] [] []⟩
    ⟨some .done, default, finalState b⟩ (20 * (1 + (natBits b).length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (natBits b) [] (default : Symbol)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (natBits b) [] (default : Symbol)
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift transferCode (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode])
    Label.transfer .done getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨(natBits b).length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> simp [finalState, outputSlot, transferCode]
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem source_exec (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b)
    ⟨none, default, finalState b⟩ (budget a b) := by
  have e0 := start_call a b
  have e1 := read_call a b
  have e2 := drain_call false (natBits b) a.bits (natBits a).reverse (readLast a)
  have e3 := drain_call true (natBits b) [] (natBits a).reverse (readLast a)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset, readLast a, state [] (natBits b) [] [] []⟩
      ⟨some (.transfer 0), default, state [] (natBits b) [] [] []⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState b⟩
      ⟨none, default, finalState b⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ee := (((((e0.trans e1).trans e2).trans e3).trans er).trans (transfer_call b)).trans ed
  apply ee.mono
  unfold budget
  simp only [Bool.false_eq_true, ite_false, ite_true]
  omega

theorem output (b : ℕ) : finalState b outputSlot = (natBits b).reverse := by simp [finalState]

theorem budget_bound (a b : ℕ) : budget a b ≤ 1000 * (1 + (input a b).length) ^ 2 := by
  let N := (input a b).length
  have ha : a.bits.length ≤ N := by simp only [N, input, List.length_append, natBits_length]; omega
  have hc : (natBits a).reverse.length ≤ N := by simp only [N, input, List.length_append, List.length_reverse]; omega
  have hb : (natBits b).length ≤ N := by simp only [N, input, List.length_append]; omega
  have ha2 := Nat.pow_le_pow_left ha 2
  have hc2 := Nat.pow_le_pow_left hc 2
  have hb2 := Nat.pow_le_pow_left (Nat.add_le_add_left hb 1) 2
  unfold budget drainFee
  change 520 * (1 + N) ^ 2 + (a.bits.length ^ 2 + 3 * a.bits.length + 3) +
    ((natBits a).reverse.length ^ 2 + 3 * (natBits a).reverse.length + 3) +
    20 * (1 + (natBits b).length) ^ 2 + 2 ≤ 1000 * (1 + N) ^ 2
  nlinarith only [ha, hc, ha2, hc2, hb2, Nat.zero_le N]

/-- One fixed clean machine actually reads the first natural field and keeps
only the physical second field, with quadratic input-length fees. -/
theorem raw_second_quadratic :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b : ℕ,
      Runs M (natBits a ++ natBits b) (natBits b)
        (coef * (1 + (natBits a ++ natBits b).length) ^ 2)
        (coef * (1 + (natBits a ++ natBits b).length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q, 1002 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro a b
  obtain ⟨ticks, hr, hc⟩ := source_exec a b
  have hh := hM (input a b) (natBits b) ticks default hr
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input a b).reverse) ≤ budget a b at hc
  have hs := budget_bound a b
  have hb : 1 + (natBits b).length ≤ 1 + (input a b).length := by
    simp only [input, List.length_append]; omega
  have hb2 := Nat.pow_le_pow_left hb 2
  have hfee : (1 + (input a b).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input a b).reverse) +
      (1 + (natBits b).length) ^ 2 ≤ 1002 * (1 + (input a b).length) ^ 2 := by omega
  have hf := Nat.mul_le_mul_left C hfee
  have he : C * (1002 * (1 + (input a b).length) ^ 2) =
      1002 * C * (1 + (input a b).length) ^ 2 := by ring
  rw [he] at hf
  exact runs_mono hh hf hf

/-- The same input-only projection under the parent's uniform quartic budget. -/
theorem raw_second :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b : ℕ,
      Runs M (natBits a ++ natBits b) (natBits b)
        (coef * (1 + (natBits a ++ natBits b).length) ^ 4)
        (coef * (1 + (natBits a ++ natBits b).length) ^ 4) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_second_quadratic
  refine ⟨q, coef, M, hc, ?_⟩
  intro a b
  have hb := Nat.mul_le_mul_left coef (Nat.pow_le_pow_right
    (by omega : 0 < 1 + (natBits a ++ natBits b).length) (by decide : 2 ≤ 4))
  exact runs_mono (hM a b) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPairSecond
