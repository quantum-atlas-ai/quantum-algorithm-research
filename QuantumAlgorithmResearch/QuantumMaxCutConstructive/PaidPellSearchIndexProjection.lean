import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual projection of the second original field of a search-state codec.
Two fixed natural-field reads produce the index. Both binary byproducts, the
first codec and the actual remaining reader word are physically drained. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchIndexProjection
inductive Slot where
  | raw | reader | markers | payload | value | temporary | discard | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (second : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | clear (i : Fin 4) (l : Fin 1) | reset (second : Bool) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output

def getIO (v : Local) := v.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1, w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (second : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
  | .temporary => .temporary | .output => if second then .output else .discard
def clearSlot (i : Fin 4) : Slot := if i = 1 then .discard else if i = 3 then .reader else .value
def clearWord (i : Fin 4) (reader value discard : Bits) : Bits :=
  if i = 1 then discard else if i = 3 then reader else value
def afterClear : Fin 4 → Label
  | 0 => .clear 1 0 | 1 => .reset false | 2 => .clear 3 0 | _ => .reset true
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read false (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode second) (Label.read second) (.clear (if second then 2 else 0) 0)
      id (fun _ w => w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .clear i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => clearSlot i) (Label.clear i) (afterClear i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset second => .load (fun _ => default) (.goto (fun _ => if second then .done else .read true (.read .unary)))
  | .done => .load (fun _ => default) .halt

def state (raw reader value discard output : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .value => value | .discard => discard | .output => output | _ => []
def input (x : PellSearchData.State) : Bits := PellSearchData.encode x
def initial (x : PellSearchData.State) : Config := TM2.init rawSlot (input x).reverse
def finalState (x : PellSearchData.State) : Slot → Bits := Function.update (fun _ => []) outputSlot (natBits x.index).reverse
def readLast (a : ℕ) : Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField a.bits none), none)
def drainFee (word : Bits) : ℕ := word.length ^ 2 + 3 * word.length + 3
def tailWord (x : PellSearchData.State) : Bits := natBits x.first ++ natBits x.second
def budget (x : PellSearchData.State) : ℕ := 1020 * (1 + (input x).length) ^ 2 +
  drainFee x.threshold.bits + drainFee (natBits x.threshold).reverse + drainFee x.index.bits + drainFee (tailWord x) + 3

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

private theorem start_call (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    (TM2.init rawSlot word.reverse) ⟨some (.read false (.read .unary)), default, state [] word [] [] []⟩
    (20 * (1 + word.length) ^ 2) := by
  have hi : (TM2.init rawSlot word.reverse : Config) = ⟨some (.start 0), default, state word.reverse [] [] [] []⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) rawSlot word.reverse⟩ : Config) = _
    congr 1
    funext k; cases k <;> simp [rawSlot, state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word.reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word.reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode])
    Label.start (.read false (.read .unary)) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨word.length + 1, hr, hc.le.trans (by nlinarith only [Nat.zero_le word.length])⟩
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl) ?_
  intro j hj; cases j <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl

private theorem read_call (second : Bool) (n : ℕ) (tail : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.read second (.read .unary)), default, state [] (natBits n ++ tail) [] [] []⟩
    ⟨some (.clear (if second then 2 else 0) 0), readLast n,
      state [] tail n.bits (if second then [] else (natBits n).reverse)
        (if second then (natBits n).reverse else [])⟩
    (500 * (1 + (natBits n ++ tail).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (default : Local)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift (readCode second) (by intro a b h; cases second <;> cases a <;> cases b <;> simp_all [readCode])
    (Label.read second) (.clear (if second then 2 else 0) 0) id (fun _ w => w)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩
    (by intro k; cases second <;> cases k <;> rfl)
    (by intro k; cases second <;> cases k <;> rfl) ?_
  intro j hj; cases second <;> cases j <;> first
    | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim | rfl

private theorem clear_call (i : Fin 4) (reader value discard output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.clear i 0), v, state [] reader value discard output⟩
      ⟨some (afterClear i), putIO v none,
        state [] (if i = 3 then [] else reader) (if i = 1 ∨ i = 3 then value else [])
          (if i = 1 then [] else discard) output⟩ (drainFee (clearWord i reader value discard)) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (clearWord i reader value discard) (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (clearWord i reader value discard) (getIO v)
  refine lift (fun _ : Fin 1 => clearSlot i) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.clear i) (afterClear i) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨(clearWord i reader value discard).length + 1, hr, hc.le⟩
    (by intro k; fin_cases k; fin_cases i <;> rfl)
    (by intro k; fin_cases k; fin_cases i <;> rfl) ?_
  intro j hj; fin_cases i <;> cases j <;> first | exact (hj 0 rfl).elim | rfl

theorem source_exec (x : PellSearchData.State) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x)
    ⟨none, default, finalState x⟩ (budget x) := by
  let tail := tailWord x
  have e0 := start_call (input x)
  have e1 := read_call false x.threshold (natBits x.index ++ tail)
  have e2 := clear_call 0 (natBits x.index ++ tail) x.threshold.bits (natBits x.threshold).reverse [] (readLast x.threshold)
  have e3 := clear_call 1 (natBits x.index ++ tail) [] (natBits x.threshold).reverse [] (readLast x.threshold)
  have er0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.reset false), readLast x.threshold, state [] (natBits x.index ++ tail) [] [] []⟩
      ⟨some (.read true (.read .unary)), default, state [] (natBits x.index ++ tail) [] [] []⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hread : 500 * (1 + (natBits x.index ++ tail).length) ^ 2 ≤
      500 * (1 + (input x).length) ^ 2 := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [input, PellSearchData.encode, tail, tailWord, List.length_append]
    omega
  have e4 := (read_call true x.index tail).mono hread
  have e5 := clear_call 2 tail x.index.bits [] (natBits x.index).reverse (readLast x.index)
  have e6 := clear_call 3 tail [] [] (natBits x.index).reverse (readLast x.index)
  have er1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.reset true), readLast x.index, state [] [] [] [] (natBits x.index).reverse⟩
      ⟨some .done, default, state [] [] [] [] (natBits x.index).reverse⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state [] [] [] [] (natBits x.index).reverse⟩
      ⟨none, default, state [] [] [] [] (natBits x.index).reverse⟩ 1 := ⟨1, rfl, le_rfl⟩
  have ee := ((((((((e0.trans e1).trans e2).trans e3).trans er0).trans e4).trans e5).trans e6).trans er1).trans ed
  have hf : state [] [] [] [] (natBits x.index).reverse = finalState x := by
    funext k; cases k <;> simp [state, finalState, outputSlot]
  rw [hf] at ee
  apply ee.mono
  change 20 * (1 + (input x).length) ^ 2 + 500 * (1 + (input x).length) ^ 2 +
    drainFee x.threshold.bits + drainFee (natBits x.threshold).reverse + 1 +
    500 * (1 + (input x).length) ^ 2 + drainFee x.index.bits + drainFee (tailWord x) + 1 + 1 ≤ budget x
  unfold budget
  omega

theorem output (x : PellSearchData.State) : finalState x outputSlot = (natBits x.index).reverse := by simp [finalState]

theorem budget_bound (x : PellSearchData.State) : budget x ≤ 2000 * (1 + (input x).length) ^ 2 := by
  let N := (input x).length
  have ht : x.threshold.bits.length ≤ N := by simp only [N, input, PellSearchData.encode, List.length_append, natBits_length]; omega
  have hi : x.index.bits.length ≤ N := by simp only [N, input, PellSearchData.encode, List.length_append, natBits_length]; omega
  have hd : (natBits x.threshold).reverse.length ≤ N := by simp only [N, input, PellSearchData.encode, List.length_append, List.length_reverse]; omega
  have ha : (tailWord x).length ≤ N := by simp only [N, input, PellSearchData.encode, tailWord, List.length_append]; omega
  have ht2 := Nat.pow_le_pow_left ht 2
  have hi2 := Nat.pow_le_pow_left hi 2
  have hd2 := Nat.pow_le_pow_left hd 2
  have ha2 := Nat.pow_le_pow_left ha 2
  unfold budget drainFee
  change 1020 * (1 + N) ^ 2 + (x.threshold.bits.length ^ 2 + 3 * x.threshold.bits.length + 3) +
    ((natBits x.threshold).reverse.length ^ 2 + 3 * (natBits x.threshold).reverse.length + 3) +
    (x.index.bits.length ^ 2 + 3 * x.index.bits.length + 3) +
    ((tailWord x).length ^ 2 + 3 * (tailWord x).length + 3) + 3 ≤ 2000 * (1 + N) ^ 2
  nlinarith only [ht, hi, hd, ha, ht2, hi2, hd2, ha2, Nat.zero_le N]

theorem raw_index_quadratic :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x : PellSearchData.State,
      Runs M (PellSearchData.encode x) (natBits x.index)
        (coef * (1 + (PellSearchData.encode x).length) ^ 2)
        (coef * (1 + (PellSearchData.encode x).length) ^ 2) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q, 2002 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro x
  obtain ⟨ticks, hr, hc⟩ := source_exec x
  have hh := hM (input x) (natBits x.index) ticks default hr
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input x).reverse) ≤ budget x at hc
  have hs := budget_bound x
  have ho : 1 + (natBits x.index).length ≤ 1 + (input x).length := by
    simp only [input, PellSearchData.encode, List.length_append]; omega
  have ho2 := Nat.pow_le_pow_left ho 2
  have hf : (1 + (input x).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input x).reverse) + (1 + (natBits x.index).length) ^ 2 ≤
      2002 * (1 + (input x).length) ^ 2 := by omega
  have hm := Nat.mul_le_mul_left C hf
  have he : C * (2002 * (1 + (input x).length) ^ 2) = 2002 * C * (1 + (input x).length) ^ 2 := by ring
  exact runs_mono hh (hm.trans_eq he) (hm.trans_eq he)

theorem raw_index :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x : PellSearchData.State,
      Runs M (PellSearchData.encode x) (natBits x.index)
        (coef * (1 + (PellSearchData.encode x).length) ^ 4)
        (coef * (1 + (PellSearchData.encode x).length) ^ 4) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_index_quadratic
  refine ⟨q, coef, M, hc, ?_⟩
  intro x
  have hb := Nat.mul_le_mul_left coef (Nat.pow_le_pow_right
    (by omega : 0 < 1 + (PellSearchData.encode x).length) (by decide : 2 ≤ 4))
  exact runs_mono (hM x) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchIndexProjection
