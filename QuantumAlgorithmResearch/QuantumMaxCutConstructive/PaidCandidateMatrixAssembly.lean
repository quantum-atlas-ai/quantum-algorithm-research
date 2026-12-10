import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Assemble all original matrix fields by two physical negations and eight
readonly copies. Repeated entries are copied again, with their full fees.
The original four parts and both negated codecs remain as honest residue. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Parts := CandidateMatrixData.Parts
inductive Slot where
  | part (i : Fin 4) | negAi (k : PaidFractionNegation.Slot)
  | negBr (k : PaidFractionNegation.Slot) | temporary | buffer | output
  deriving DecidableEq, Fintype
inductive Label where
  | negAi (l : PaidFractionNegation.Label) | negBr (l : PaidFractionNegation.Label)
  | copy (i : Fin 8) (l : NatEmit.Label) | transfer (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.negAi default⟩
abbrev Local := PaidFractionNegation.Local × PaidFractionNegation.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev inputSlot : Fin 4 → Slot := Slot.part
abbrev outputSlot : Slot := .output

def aiCode (k : PaidFractionNegation.Slot) : Slot := if k = .source then .part 1 else .negAi k
def brCode (k : PaidFractionNegation.Slot) : Slot := if k = .source then .part 2 else .negBr k
def sourceSlot (i : Fin 8) : Slot :=
  if i = 0 then .negAi .output else if i = 1 then .part 0 else if i = 2 then .part 3
  else if i = 3 then .negBr .output else if i = 4 then .part 3 else if i = 5 then .part 2
  else if i = 6 then .part 1 else .part 0
def piece (f : Parts) (n : ℕ) : Bits :=
  if n = 0 then RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 1)) else if n = 1 then RedundantGridTable.encode (f 0)
  else if n = 2 then RedundantGridTable.encode (f 3) else if n = 3 then RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 2))
  else if n = 4 then RedundantGridTable.encode (f 3) else if n = 5 then RedundantGridTable.encode (f 2)
  else if n = 6 then RedundantGridTable.encode (f 1) else RedundantGridTable.encode (f 0)
def copyCode (i : Fin 8) : Fin 3 → Slot | 0 => sourceSlot i | 1 => .temporary | _ => .buffer
def transferCode : Fin 2 → Slot | 0 => .buffer | _ => .output
def nextCopy (i : Fin 8) : Label := if h : i.val + 1 < 8 then .copy ⟨i.val + 1, h⟩ .emit else .transfer 0

theorem aiCode_inj : Function.Injective aiCode := by
  intro a b h; simp only [aiCode] at h; split_ifs at h <;> simp_all
theorem brCode_inj : Function.Injective brCode := by
  intro a b h; simp only [brCode] at h; split_ifs at h <;> simp_all
theorem copyCode_inj (i : Fin 8) : Function.Injective (copyCode i) := by
  intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [copyCode, sourceSlot]
theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
def getAi (v : Local) := v.1
def putAi (v : Local) (w : PaidFractionNegation.Local) : Local := (w, v.2)
def getBr (v : Local) := v.2.1
def putBr (v : Local) (w : PaidFractionNegation.Local) : Local := (v.1, w, v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, v.2.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .negAi l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt aiCode Label.negAi (.negBr default) getAi putAi (PaidFractionNegation.program l)
  | .negBr l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt brCode Label.negBr (.copy 0 .emit) getBr putBr (PaidFractionNegation.program l)
  | .copy i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (nextCopy i) getIO putIO (NatEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

def state (f : Parts) (ai br buffer output : Bits) : Slot → Bits
  | .part i => (RedundantGridTable.encode (f i)).reverse
  | .negAi .output => ai | .negBr .output => br | .buffer => buffer | .output => output | _ => []
def initialStack (f : Parts) : Slot → Bits := state f [] [] [] []
def initial (f : Parts) : Config := ⟨some default, default, initialStack f⟩
def afterAi (f : Parts) := state f (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 1))).reverse [] [] []
def ready (f : Parts) (buffer output : Bits) := state f
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 1))).reverse (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 2))).reverse buffer output
def buffer (f : Parts) : ℕ → Bits | 0 => [] | n + 1 => piece f n ++ buffer f n
def finalState (f : Parts) : Slot → Bits := ready f [] (buffer f 8).reverse

def copyFee (word out : Bits) : ℕ := 25 * (1 + word.length + out.length) ^ 2
def copyBudget (f : Parts) : ℕ :=
  copyFee (piece f 0) (buffer f 0) + copyFee (piece f 1) (buffer f 1) +
  copyFee (piece f 2) (buffer f 2) + copyFee (piece f 3) (buffer f 3) +
  copyFee (piece f 4) (buffer f 4) + copyFee (piece f 5) (buffer f 5) +
  copyFee (piece f 6) (buffer f 6) + copyFee (piece f 7) (buffer f 7)
def budget (f : Parts) : ℕ := PaidFractionNegation.budget (f 1) + PaidFractionNegation.budget (f 2) +
  copyBudget f + 20 * (1 + (buffer f 8).length) ^ 2 + 1
def sizeBudget (b : ℕ) : ℕ := 20000 * (8 * b + 13) ^ 2 +
  200 * (1 + 9 * (8 * b + 12)) ^ 2 + 20 * (1 + 8 * (8 * b + 12)) ^ 2 + 1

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
private theorem lift {K Λ σ : Type} [DecidableEq K] [Inhabited σ]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j)
    (hd : put default default = default) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf, hd] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem ai_call (f : Parts) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial f)
    ⟨some (.negBr default), default, afterAi f⟩ (PaidFractionNegation.budget (f 1)) := by
  refine lift aiCode aiCode_inj Label.negAi (.negBr default) getAi putAi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionNegation.program (fun _ => rfl)
    (initialStack f) (afterAi f) _ _ default _ (PaidFractionNegation.source_exec (f 1)) ?_ ?_ ?_ rfl
  · intro k; cases k <;> simp [aiCode, initialStack, state, PaidFractionNegation.state]
  · intro k; cases k <;> simp [aiCode, afterAi, state, PaidFractionNegation.finalState, PaidFractionNegation.state]
  · intro j hj; cases j with
    | negAi k => cases k <;> first | rfl | exact (hj .output rfl).elim
    | negBr k => cases k <;> rfl
    | _ => rfl
private theorem br_call (f : Parts) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.negBr default), default, afterAi f⟩ ⟨some (.copy 0 .emit), default, ready f [] []⟩
    (PaidFractionNegation.budget (f 2)) := by
  refine lift brCode brCode_inj Label.negBr (.copy 0 .emit) getBr putBr
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionNegation.program (fun _ => rfl)
    (afterAi f) (ready f [] []) _ _ default _ (PaidFractionNegation.source_exec (f 2)) ?_ ?_ ?_ rfl
  · intro k; cases k <;> simp [brCode, afterAi, state, PaidFractionNegation.state]
  · intro k; cases k <;> simp [brCode, ready, state, PaidFractionNegation.finalState, PaidFractionNegation.state]
  · intro j hj; cases j with
    | negBr k => cases k <;> first | rfl | exact (hj .output rfl).elim
    | negAi k => cases k <;> rfl
    | _ => rfl

private theorem copy_call (f : Parts) (i : Fin 8) (out : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.copy i .emit), default, ready f out []⟩
    ⟨some (nextCopy i), default, ready f (piece f i.val ++ out) []⟩ (copyFee (piece f i.val) out) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution NatEmit.program
      ⟨some .emit, default, Parsing.triple (piece f i.val).reverse [] out⟩
      ⟨none, default, Parsing.triple (piece f i.val).reverse [] (piece f i.val ++ out)⟩
      (copyFee (piece f i.val) out) := by
    have hdefault : (default : Symbol) = none := rfl
    refine ⟨2 * (piece f i.val).reverse.length + 3, ?_, ?_⟩
    · simpa only [List.reverse_reverse, hdefault] using (NatEmit.copy_complete (piece f i.val).reverse out default).1
    · simpa only [copyFee, List.length_reverse] using NatEmit.copy_clock_bound (piece f i.val).reverse out default
  refine lift (copyCode i) (copyCode_inj i) (Label.copy i) (nextCopy i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) NatEmit.program (fun _ => rfl)
    (ready f out []) (ready f (piece f i.val ++ out) []) _ _ .emit _ e ?_ ?_ ?_ rfl
  · intro k; fin_cases k
    · fin_cases i <;> rfl
    · rfl
    · rfl
  · intro k; fin_cases k
    · fin_cases i <;> rfl
    · rfl
    · rfl
  · intro j hj; cases j with
    | negAi k => cases k <;> rfl
    | negBr k => cases k <;> rfl
    | buffer => exact (hj 2 rfl).elim
    | _ => rfl

private theorem transfer_call (f : Parts) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.transfer 0), default, ready f (buffer f 8) []⟩
    ⟨some .done, default, finalState f⟩ (20 * (1 + (buffer f 8).length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (buffer f 8) [] (default : Symbol)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (buffer f 8) [] (default : Symbol)
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift transferCode transferCode_inj Label.transfer .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    (ready f (buffer f 8) []) (finalState f) _ _ 0 _
    ⟨(buffer f 8).length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_ rfl
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j with
    | negAi k => cases k <;> rfl
    | negBr k => cases k <;> rfl
    | buffer => exact (hj 0 rfl).elim
    | output => exact (hj 1 rfl).elim
    | _ => rfl

theorem source_exec (f : Parts) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial f)
    ⟨none, default, finalState f⟩ (budget f) := by
  have e0 := ai_call f
  have e1 := br_call f
  have e2 := copy_call f 0 (buffer f 0)
  have e3 := copy_call f 1 (buffer f 1)
  have e4 := copy_call f 2 (buffer f 2)
  have e5 := copy_call f 3 (buffer f 3)
  have e6 := copy_call f 4 (buffer f 4)
  have e7 := copy_call f 5 (buffer f 5)
  have e8 := copy_call f 6 (buffer f 6)
  have e9 := copy_call f 7 (buffer f 7)
  have e10 := transfer_call f
  have e11 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState f⟩
      ⟨none, default, finalState f⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ee := ((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11
  simpa [budget, copyBudget, Nat.add_assoc] using ee

theorem output (f : Parts) : finalState f outputSlot = (CandidateMatrixData.encodeParts f).reverse := by
  simp only [finalState, ready, state, buffer, piece, CandidateMatrixData.encodeParts,
    List.append_nil, List.append_assoc]
  rfl

theorem part_preserved (f : Parts) (i : Fin 4) :
    finalState f (inputSlot i) = (RedundantGridTable.encode (f i)).reverse := rfl

theorem piece_length_bound {b : ℕ} {f : Parts} (h : ∀ i, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (f i)) (n : ℕ) :
    (piece f n).length ≤ 8 * b + 12 := by
  unfold piece
  split_ifs <;> first
    | exact RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (h _))
    | exact RedundantGridTable.encode_length (h _)
theorem buffer_length_bound {b : ℕ} {f : Parts} (h : ∀ i, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (f i)) (n : ℕ) :
    (buffer f n).length ≤ n * (8 * b + 12) := by
  induction n with
  | zero => simp [buffer]
  | succ n ih =>
    have hp := piece_length_bound h n
    simp only [buffer, List.length_append, Nat.add_mul, Nat.one_mul]
    omega

theorem budget_bound {b : ℕ} {f : Parts} (h : ∀ i, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (f i)) : budget f ≤ sizeBudget b := by
  have ha := PaidFractionNegation.budget_bound (h 1)
  have hb := PaidFractionNegation.budget_bound (h 2)
  have hf (i : ℕ) (hi : i < 8) : copyFee (piece f i) (buffer f i) ≤ 25 * (1 + 9 * (8 * b + 12)) ^ 2 := by
    have hp := piece_length_bound h i
    have hw := (buffer_length_bound h i).trans
      (Nat.mul_le_mul_right (8 * b + 12) (show i ≤ 8 by omega))
    unfold copyFee
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have ht := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left
    (Nat.add_le_add_left (buffer_length_bound h 8) 1) 2)
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide); have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide); have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide); have h7 := hf 7 (by decide)
  unfold budget copyBudget sizeBudget
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
