import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Prepare the original Cayley parameters by paid copies and parsing.
The original four-field word is preserved for the angle machine.  A second
physical copy is parsed, its q/index banks are drained, and the original
precision suffix is copied to give two reverse precision tapes. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInput

inductive Slot where
  | front (k : PaidAngleInput.Slot) | temp | copied | angle | denominator
  deriving DecidableEq, Fintype
inductive Label where
  | copy (i : Fin 2) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | transfer (i : Fin 2) (l : Fin 1)
  | front (l : PaidAngleInput.Label) | drainQ (l : Fin 1) | drainIndex (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.copy 0 .emit⟩
abbrev Local := PaidAngleInput.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .front .raw
abbrev angleSlot : Slot := .angle
abbrev denominatorSlot : Slot := .denominator
abbrev countSlot : Slot := .front .precision
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, w)
def copyCode (i : Fin 2) : Fin 3 → Slot
  | 0 => if i = 0 then rawSlot else countSlot | 1 => .temp | _ => .copied
def transferCode (i : Fin 2) : Fin 2 → Slot
  | 0 => .copied | _ => if i = 0 then angleSlot else denominatorSlot
def afterTransfer (i : Fin 2) : Label := if i = 0 then .front default else .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (.transfer i 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .transfer i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode i) (Label.transfer i) (afterTransfer i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.drainQ 0)
      Prod.fst (fun v w => (w, v.2)) (PaidAngleInput.program l)
  | .drainQ l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .front .q) Label.drainQ (.drainIndex 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .drainIndex l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .front .index) Label.drainIndex (.copy 1 .emit)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .load (fun _ => default) .halt
def state (raw qb ib count copied angle denominator : Bits) : Slot → Bits
  | .front .raw => raw | .front .q => qb | .front .index => ib | .front .precision => count
  | .copied => copied | .angle => angle | .denominator => denominator | _ => []
def input (q r t d : ℕ) : Bits := PaidAngleInput.input q r t d
def initial (q r t d : ℕ) : Config := TM2.init rawSlot (input q r t d).reverse
def finalState (q r t d : ℕ) : Slot → Bits :=
  state [] [] [] (natBits d).reverse [] (input q r t d).reverse (natBits d).reverse
def drainBudget (bits : Bits) : ℕ := bits.length ^ 2 + 3 * bits.length + 3
def budget (q r t d : ℕ) : ℕ :=
  45 * (1 + (input q r t d).length) ^ 2 + PaidAngleInput.budget q r t d +
    drainBudget (natBits q).reverse + drainBudget (natBits r ++ natBits t).reverse +
    45 * (1 + (natBits d).length) ^ 2 + 1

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

private theorem copyCode_inj (i : Fin 2) : Function.Injective (copyCode i) := by
  intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [copyCode, rawSlot, countSlot]
private theorem transferCode_inj (i : Fin 2) : Function.Injective (transferCode i) := by
  intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [transferCode, angleSlot, denominatorSlot]

def copyState (i : Fin 2) (bits copied angle denominator : Bits) : Slot → Bits :=
  state (if i = 0 then bits.reverse else []) [] [] (if i = 0 then [] else bits.reverse)
    copied angle denominator

theorem copy_call (i : Fin 2) (bits angle : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy i .emit), default, copyState i bits [] (if i = 0 then [] else angle) []⟩
      ⟨some (.transfer i 0), default, copyState i bits bits (if i = 0 then [] else angle) []⟩
      (25 * (1 + bits.length) ^ 2) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, getIO default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] bits⟩ (25 * (1 + bits.length) ^ 2) := by
    refine ⟨2 * bits.reverse.length + 3, ?_, ?_⟩
    · simpa only [List.reverse_reverse, List.append_nil] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits.reverse [] (getIO default)).1
    · simpa only [List.length_reverse, List.length_nil, Nat.add_zero] using
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound bits.reverse [] (getIO default)
  refine lift (copyCode i) (copyCode_inj i) (Label.copy i) (.transfer i 0) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
    default _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; fin_cases i <;> fin_cases k <;> rfl
  · intro k; fin_cases i <;> fin_cases k <;> rfl
  · intro j hj
    fin_cases i <;> cases j with
    | front k => cases k <;> rfl
    | copied => exact (hj 2 rfl).elim
    | _ => rfl

theorem transfer_call (i : Fin 2) (bits angle : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer i 0), default, copyState i bits bits (if i = 0 then [] else angle) []⟩
      ⟨some (afterTransfer i), default,
        copyState i bits [] (if i = 0 then bits.reverse else angle) (if i = 0 then [] else bits.reverse)⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift (transferCode i) (transferCode_inj i) (Label.transfer i) (afterTransfer i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases i <;> fin_cases k <;> rfl
  · intro k; fin_cases i <;> fin_cases k <;> rfl
  · intro j hj
    fin_cases i <;> cases j with
    | front k => cases k <;> rfl
    | copied => exact (hj 0 rfl).elim
    | angle => first | exact (hj 1 rfl).elim | rfl
    | denominator => first | exact (hj 1 rfl).elim | rfl
    | temp => rfl

theorem front_call (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.front default), default, state (input q r t d).reverse [] [] [] [] (input q r t d).reverse []⟩
      ⟨some (.drainQ 0), default, state [] (natBits q).reverse (natBits r ++ natBits t).reverse
        (natBits d).reverse [] (input q r t d).reverse []⟩
      (PaidAngleInput.budget q r t d) := by
  refine lift Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.drainQ 0)
    Prod.fst (fun v w => (w, v.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidAngleInput.program (fun _ => rfl) default _ _ _ _ _ _ _
    (PaidAngleInput.source_exec q r t d) ?_ ?_ ?_
  · intro k; cases k <;> simp [state, input]
  · intro k; cases k <;> rfl
  · intro j hj
    cases j with
    | front k => exact (hj k rfl).elim
    | _ => rfl

theorem drainQ_call (qb ib count angle : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drainQ 0), default, state [] qb ib count [] angle []⟩
      ⟨some (.drainIndex 0), default, state [] [] ib count [] angle []⟩ (drainBudget qb) := by
  refine lift (fun _ : Fin 1 => .front .q) (fun _ _ _ => Subsingleton.elim _ _)
    Label.drainQ (.drainIndex 0) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨qb.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run qb (getIO default), (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock qb (getIO default)).le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j with
    | front k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | _ => rfl

theorem drainIndex_call (ib count angle : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drainIndex 0), default, state [] [] ib count [] angle []⟩
      ⟨some (.copy 1 .emit), default, state [] [] [] count [] angle []⟩ (drainBudget ib) := by
  refine lift (fun _ : Fin 1 => .front .index) (fun _ _ _ => Subsingleton.elim _ _)
    Label.drainIndex (.copy 1 .emit) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨ib.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run ib (getIO default), (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock ib (getIO default)).le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j with
    | front k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | _ => rfl

theorem source_exec (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q r t d) ⟨none, default, finalState q r t d⟩ (budget q r t d) := by
  have hi : initial q r t d =
      ⟨some (.copy 0 .emit), default, copyState 0 (input q r t d) [] [] []⟩ := by
    change (⟨some (.copy 0 .emit), default, Function.update (fun _ => []) rawSlot (input q r t d).reverse⟩ : Config) = _
    congr 1
    funext k
    cases k with
    | front k => cases k <;> simp [copyState, state, rawSlot]
    | _ => simp [copyState, state, rawSlot]
  rw [hi]
  have e0 := copy_call 0 (input q r t d) []
  have e1 := transfer_call 0 (input q r t d) []
  have e2 := front_call q r t d
  have e3 := drainQ_call (natBits q).reverse (natBits r ++ natBits t).reverse (natBits d).reverse (input q r t d).reverse
  have e4 := drainIndex_call (natBits r ++ natBits t).reverse (natBits d).reverse (input q r t d).reverse
  have e5 := copy_call 1 (natBits d) (input q r t d).reverse
  have e6 := transfer_call 1 (natBits d) (input q r t d).reverse
  have e7 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState q r t d⟩
      ⟨none, default, finalState q r t d⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ee := ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7
  exact ee.mono (by simp only [budget]; omega)

theorem finalState_eq_updates (q r t d : ℕ) : finalState q r t d =
    Function.update (Function.update (Function.update (fun _ => []) angleSlot (input q r t d).reverse)
      denominatorSlot (natBits d).reverse) countSlot (natBits d).reverse := by
  funext k
  cases k with
  | front k => cases k <;> simp [finalState, state, angleSlot, denominatorSlot, countSlot]
  | _ => simp [finalState, state, angleSlot, denominatorSlot, countSlot]

def budgetCoefficient : ℕ := 10000
theorem budget_bound (q r t d : ℕ) :
    budget q r t d ≤ budgetCoefficient * (1 + (input q r t d).length) ^ 2 := by
  let N := (input q r t d).length
  have hf := PaidAngleInput.budget_bound q r t d
  have hq : (natBits q).length ≤ N := by simp only [N, input, PaidAngleInput.input, List.length_append]; omega
  have hi : (natBits r ++ natBits t).length ≤ N := by simp only [N, input, PaidAngleInput.input, List.length_append]; omega
  have hd : 1 + (natBits d).length ≤ 1 + N := by simp only [N, input, PaidAngleInput.input, List.length_append]; omega
  have hq2 := Nat.pow_le_pow_left hq 2
  have hi2 := Nat.pow_le_pow_left hi 2
  have hd2 := Nat.pow_le_pow_left hd 2
  simp only [PaidAngleInput.budgetCoefficient] at hf
  change PaidAngleInput.budget q r t d ≤ 2000 * (1 + N) ^ 2 at hf
  simp only [budget, drainBudget, List.length_reverse]
  change 45 * (1 + N) ^ 2 + PaidAngleInput.budget q r t d +
    ((natBits q).length ^ 2 + 3 * (natBits q).length + 3) +
    ((natBits r ++ natBits t).length ^ 2 + 3 * (natBits r ++ natBits t).length + 3) +
    45 * (1 + (natBits d).length) ^ 2 + 1 ≤ 10000 * (1 + N) ^ 2
  nlinarith only [hf, hq, hi, hq2, hi2, hd2, Nat.zero_le N]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInput
