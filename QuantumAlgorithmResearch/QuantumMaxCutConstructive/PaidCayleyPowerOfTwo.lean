import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNatFieldEmitCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The Cayley denominator is generated from the sole canonical count field.
An actual runtime counter pushes zero bits onto the fixed binary seed for two.
Parsing, retained-codec erasure, canonical emission and raw I/O are all paid.
The polynomial bound is in numerical d, not its binary encoding length.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPowerOfTwo

def denominator (d : ℕ) : ℕ := 2 * 2 ^ d
theorem denominator_bits (d : ℕ) :
    (denominator d).bits = List.replicate d false ++ [false, true] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have he : denominator (d + 1) = 2 * denominator d := by
      unfold denominator
      rw [Nat.pow_succ]
      ring
    rw [he, Nat.bit0_bits _ (by unfold denominator; positivity), ih]
    rfl
theorem denominator_bits_length (d : ℕ) : (denominator d).bits.length = d + 2 := by
  rw [denominator_bits]
  simp
theorem natBits_denominator_length (d : ℕ) : (natBits (denominator d)).length = 2 * d + 5 := by
  rw [natBits_length, denominator_bits_length]
  omega

inductive Slot where
  | raw | reader | markers | payload | counter | temporary | discard | block | power | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drain (l : Fin 1) | seed
  | repeat (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Label) | emit (l : PaidNatFieldEmitCore.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def state (raw reader counter discard block power output : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .counter => counter | .discard => discard
  | .block => block | .power => power | .output => output | _ => []
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getRepeat (v : Local) := v.2
def putRepeat (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Local) : Local := (v.1, w)
def getIO (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol := v.1.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := ((v.1.1, w), v.2)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .counter | .temporary => .temporary | .output => .discard
def repeatCode : Fin 4 → Slot | 0 => .counter | 1 => .temporary | 2 => .block | _ => .power
def emitCode : PaidNatFieldEmitCore.Slot → Slot | .arg => .power | .temp => .temporary | .output => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.drain 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .discard) Label.drain .seed getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .seed => .load (fun _ => default)
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .block [false] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .power [true, false]
        (.goto (fun _ => .repeat (.counter .borrow)))))
  | .repeat l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt repeatCode Label.repeat (.emit (.emit .count)) getRepeat putRepeat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program l)
  | .emit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit .done getIO putIO (PaidNatFieldEmitCore.program l)
  | .done => .load (fun _ => default) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k) (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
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
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, s⟩ ⟨none, last, t⟩ B)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [startCode]
private theorem readCode_inj : Function.Injective readCode := by
  intro i j h; cases i <;> cases j <;> simp_all [readCode]
private theorem repeatCode_inj : Function.Injective repeatCode := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [repeatCode]
private theorem emitCode_inj : Function.Injective emitCode := by
  intro i j h; cases i <;> cases j <;> simp_all [emitCode]

def readLast (d : ℕ) : Local := (((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField d.bits none), none), default)

theorem start_call (input : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot input.reverse)
      ⟨some (.read (.read .unary)), default, state [] input [] [] [] [] []⟩
      (20 * (1 + input.length) ^ 2) := by
  have hi : (TM2.init rawSlot input.reverse : Config) =
      ⟨some (.start 0), default, state input.reverse [] [] [] [] [] []⟩ := by
    unfold TM2.init
    congr 1; funext k; cases k <;> simp [state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input.reverse [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock input.reverse [] none
  simp only [List.length_reverse, List.reverse_reverse, List.length_nil, Nat.add_zero, List.append_nil] at hr hc
  refine lift startCode startCode_inj Label.start (.read (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨input.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read (.read .unary)), default, state [] (natBits d) [] [] [] [] []⟩
      ⟨some (.drain 0), readLast d, state [] [] d.bits (natBits d).reverse [] [] []⟩
      (500 * (1 + (natBits d).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete d [] [] default
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift readCode readCode_inj Label.read (.drain 0) getRead putRead
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .markers rfl).elim | exact (hj .payload rfl).elim | exact (hj .value rfl).elim | exact (hj .temporary rfl).elim | exact (hj .output rfl).elim

theorem drain_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0), readLast d, state [] [] d.bits (natBits d).reverse [] [] []⟩
      ⟨some .seed, readLast d, state [] [] d.bits [] [] [] []⟩
      ((natBits d).length ^ 2 + 3 * (natBits d).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (natBits d).reverse none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (natBits d).reverse none
  simp only [List.length_reverse] at hr hc
  refine lift (fun _ : Fin 1 => .discard) (fun _ _ _ => Subsingleton.elim _ _)
    Label.drain .seed getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) (readLast d) _ _ _ _ _ _ _
    ⟨(natBits d).length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem seed_call (counter : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed, v, state [] [] counter [] [] [] []⟩
      ⟨some (.repeat (.counter .borrow)), default, state [] [] counter [] [false] [false, true] []⟩ 12 := by
  refine ⟨1, ?_, ?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step]
    congr 2; funext k; cases k <;> simp [state]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock, state]

private theorem repeated_bits (d : ℕ) :
    (List.replicate d [false]).flatten.reverse ++ [false, true] = (denominator d).bits := by
  have hf : (List.replicate d [false]).flatten = List.replicate d false := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, ih]
  rw [hf, List.reverse_replicate, denominator_bits]

def repeatFee (d : ℕ) : ℕ :=
  20 * (d + 1) * (1 + d.bits.length) ^ 2 + 50 * (d + 1) * (d + 4) ^ 2
theorem repeat_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.repeat (.counter .borrow)), default, state [] [] d.bits [] [false] [false, true] []⟩
      ⟨some (.emit (.emit .count)), default, state [] [] [] [] [] (denominator d).bits []⟩
      (repeatFee d) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.complete d d.bits [false] [false, true] default (binaryValue_bits d)
  rw [repeated_bits] at hr
  have hc' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program ticks
      ⟨some (.counter .borrow), default, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad d.bits [] [false] [false, true]⟩ ≤ repeatFee d := by
    simpa [repeatFee, Nat.add_comm] using hc
  refine lift repeatCode repeatCode_inj Label.repeat (.emit (.emit .count)) getRepeat putRepeat
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program (fun _ => rfl)
    default _ _ _ _ _ _ _ ⟨ticks, hr, hc'⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim

def emitFee (d : ℕ) : ℕ :=
  100 * (1 + (denominator d).bits.length) ^ 2 + (denominator d).bits.length ^ 2 +
    3 * (denominator d).bits.length + 4
theorem emit_call (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit (.emit .count)), default, state [] [] [] [] [] (denominator d).bits []⟩
      ⟨some .done, default, state [] [] [] [] [] [] (natBits (denominator d)).reverse⟩ (emitFee d) := by
  refine lift emitCode emitCode_inj Label.emit .done getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidNatFieldEmitCore.program (fun _ => rfl)
    default _ _ _ _ _ _ _ (PaidNatFieldEmitCore.source_exec (denominator d)) ?_ ?_ ?_
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj .arg rfl).elim | exact (hj .temp rfl).elim | exact (hj .output rfl).elim

def budget (d : ℕ) : ℕ :=
  20 * (1 + (natBits d).length) ^ 2 + 500 * (1 + (natBits d).length) ^ 2 +
    ((natBits d).length ^ 2 + 3 * (natBits d).length + 3) + 12 + repeatFee d + emitFee d + 1
theorem source_exec (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot (natBits d).reverse)
      ⟨none, default, Function.update (fun _ => []) outputSlot (natBits (2 * 2 ^ d)).reverse⟩ (budget d) := by
  have e := ((((start_call (natBits d)).trans (read_call d)).trans (drain_call d)).trans
    (seed_call d.bits (readLast d))).trans (repeat_call d)
  have ee := e.trans (emit_call d)
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state [] [] [] [] [] [] (natBits (denominator d)).reverse⟩
      ⟨none, default, state [] [] [] [] [] [] (natBits (denominator d)).reverse⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hall := ee.trans ef
  have hf (bits : Bits) : state [] [] [] [] [] [] bits = Function.update (fun _ => []) outputSlot bits := by
    funext k; cases k <;> simp [state]
  simpa only [budget, denominator, hf] using hall

theorem budget_bound (d : ℕ) : budget d ≤ 10000 * (d + 4) ^ 3 := by
  have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le d
  have hn : (natBits d).length ≤ 2 * d + 1 := by rw [natBits_length]; omega
  have hn2 := Nat.pow_le_pow_left (show 1 + (natBits d).length ≤ 2 * (d + 4) by omega) 2
  have hn2' := Nat.pow_le_pow_left hn 2
  have hd2 := Nat.pow_le_pow_left (show 1 + d.bits.length ≤ d + 4 by omega) 2
  have hr := Nat.mul_le_mul (show d + 1 ≤ d + 4 by omega) hd2
  have hr' := Nat.mul_le_mul_right ((d + 4) ^ 2) (show d + 1 ≤ d + 4 by omega)
  have h23 : (d + 4) ^ 2 ≤ (d + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h13 : d + 4 ≤ (d + 4) ^ 3 := Nat.le_pow (by decide)
  unfold budget repeatFee emitFee
  rw [denominator_bits_length]
  nlinarith only [hn, hn2, hn2', hr, hr', h23, h13, Nat.zero_le (d ^ 2)]

theorem raw_denominator :
    ∃ (q coef : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ d : ℕ, Runs M (natBits d) (natBits (2 * 2 ^ d))
        (coef * (d + 4) ^ 3) (coef * (d + 4) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q, 11000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro d
  obtain ⟨ticks, hr, hc⟩ := source_exec d
  have hh := hM (natBits d) (natBits (2 * 2 ^ d)) ticks default hr
  have hi : 1 + (natBits d).length ≤ 2 * (d + 4) := by
    rw [natBits_length]
    have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le d
    omega
  have ho : 1 + (natBits (2 * 2 ^ d)).length ≤ 2 * (d + 4) := by
    change 1 + (natBits (denominator d)).length ≤ _
    rw [natBits_length, denominator_bits_length]
    omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have h23 : (d + 4) ^ 2 ≤ (d + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs := budget_bound d
  have hfee : (1 + (natBits d).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (natBits d).reverse) +
      (1 + (natBits (2 * 2 ^ d)).length) ^ 2 ≤ 11000 * (d + 4) ^ 3 := by
    nlinarith only [hi2, ho2, h23, hs, hc]
  have hmul := Nat.mul_le_mul_left C hfee
  have he : C * (11000 * (d + 4) ^ 3) = 11000 * C * (d + 4) ^ 3 := by ring
  rw [he] at hmul
  exact runs_mono hh hmul hmul

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPowerOfTwo
