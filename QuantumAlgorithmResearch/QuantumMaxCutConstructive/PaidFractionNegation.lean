import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Paid negation from one physical reversed fraction codec.

The source is preserved. The first numerator field is held while the second is
read, then two transfers put the first after the second in codec order. The two
denominator fields are copied unchanged. All scratch stacks are cleared.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation

inductive Slot where
  | source | reader | markers | payload | value | temp | first | output
  deriving DecidableEq, Fintype
inductive Label where
  | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | read (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 4) (l : Fin 1)
  | join1 (l : Fin 1) | join2 (l : Fin 1) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.copy .emit⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def state (source reader value first temp output : Bits) : Slot → Bits
  | .source => source | .reader => reader | .value => value
  | .first => first | .temp => temp | .output => output | _ => []
def getIO (v : Local) : Symbol := v.2
def putIO (v : Local) (bit : Symbol) : Local := (v.1, bit)
def copyCode : Fin 3 → Slot | 0 => .source | 1 => .temp | _ => .reader
def readCode (i : Fin 4) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .value | .temporary => .temp | .output => if i = 0 then .first else .output
def join1Code : Fin 2 → Slot | 0 => .first | _ => .temp
def join2Code : Fin 2 → Slot | 0 => .temp | _ => .output
def afterDrain : Fin 4 → Label
  | 0 => .read 1 (.read .unary)
  | 1 => .join1 0
  | 2 => .read 3 (.read .unary)
  | _ => .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.read 0 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0)
      id (fun _ x => x) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (afterDrain i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .join1 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt join1Code Label.join1 (.join2 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .join2 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt join2Code Label.join2 (.read 2 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .load (fun _ => default) .halt

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (fee : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ fee)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ fee := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

private theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [copyCode] at h ⊢
private theorem readCode_inj (i : Fin 4) : Function.Injective (readCode i) := by
  intro a b h
  fin_cases i <;> cases a <;> cases b <;> simp [readCode] at h ⊢
private theorem join1Code_inj : Function.Injective join1Code := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [join1Code] at h ⊢
private theorem join2Code_inj : Function.Injective join2Code := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [join2Code] at h ⊢

def input (p n r s : ℕ) : Bits := natBits p ++ (natBits n ++ (natBits r ++ natBits s))
def readLast (n : ℕ) : Local := ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)

theorem copy_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy .emit), v, state bits.reverse [] [] [] [] []⟩
      ⟨some (.read 0 (.read .unary)), putIO v none, state bits.reverse bits [] [] [] []⟩
      (25 * (1 + bits.length) ^ 2) := by
  have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits.reverse [] bits⟩
      (25 * (1 + bits.length) ^ 2) := by
    refine ⟨2 * bits.reverse.length + 3, ?_, ?_⟩
    · simpa only [List.reverse_reverse, List.append_nil] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits.reverse [] (getIO v)).1
    · simpa only [List.length_reverse, List.length_nil, Nat.add_zero] using
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound bits.reverse [] (getIO v)
  refine lift copyCode copyCode_inj Label.copy (.read 0 (.read .unary))
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ e ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | exact (hj 2 rfl).elim

theorem read_call (i : Fin 4) (n : ℕ) (source tail first out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v, state source (natBits n ++ tail) [] first [] out⟩
      ⟨some (.drain i 0), readLast n,
        state source tail n.bits (if i = 0 then (natBits n).reverse ++ first else first) []
          (if i = 0 then out else (natBits n).reverse ++ out)⟩
      (500 * (1 + (natBits n ++ tail).length + first.length + out.length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail (if i = 0 then first else out) v
  have hl : (if i = 0 then first else out).length ≤ first.length + out.length := by
    split_ifs <;> omega
  have hb := Nat.mul_le_mul_left 500
    (Nat.pow_le_pow_left (Nat.add_le_add_left hl (1 + (natBits n ++ tail).length)) 2)
  refine lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0)
    id (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨ticks, hr, hc.trans (by simpa only [Nat.add_assoc] using hb)⟩ ?_ ?_ ?_
  · intro k; fin_cases i <;> cases k <;> rfl
  · intro k; fin_cases i <;> cases k <;> rfl
  · intro j hj
    fin_cases i <;> cases j <;> first
      | rfl
      | exact (hj .reader rfl).elim
      | exact (hj .value rfl).elim
      | exact (hj .output rfl).elim

theorem drain_call (i : Fin 4) (source reader value first out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain i 0), v, state source reader value first [] out⟩
      ⟨some (afterDrain i), putIO v none, state source reader [] first [] out⟩
      (value.length ^ 2 + 3 * value.length + 3) := by
  refine lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain i) (afterDrain i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨value.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (getIO v),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock value (getIO v)).le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem join1_call (source reader bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join1 0), v, state source reader [] bits.reverse [] out⟩
      ⟨some (.join2 0), putIO v none, state source reader [] [] bits out⟩
      (bits.length * (2 * bits.length + 5) + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero,
    List.reverse_reverse, List.append_nil] at hr hc
  refine lift join1Code join1Code_inj Label.join1 (.join2 0) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem join2_call (source reader bits out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join2 0), v, state source reader [] [] bits out⟩
      ⟨some (.read 2 (.read .unary)), putIO v none,
        state source reader [] [] [] (bits.reverse ++ out)⟩
      (bits.length * (2 * (bits.length + out.length) + 5) + 3) := by
  refine lift join2Code join2Code_inj Label.join2 (.read 2 (.read .unary)) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits out (getIO v),
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits out (getIO v)).le⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

private theorem read_fee (r a b L : ℕ) (h : r + a + b ≤ L) :
    500 * (1 + r + a + b) ^ 2 ≤ 500 * (1 + L) ^ 2 :=
  Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega : 1 + r + a + b ≤ 1 + L) 2)
private theorem drain_fee {m L : ℕ} (h : m ≤ L) :
    m ^ 2 + 3 * m + 3 ≤ 10 * (1 + L) ^ 2 := by
  have hs := Nat.pow_le_pow_left h 2
  nlinarith only [h, hs]
private theorem transfer_fee {m t L : ℕ} (h : m + t ≤ L) :
    m * (2 * (m + t) + 5) + 3 ≤ 20 * (1 + L) ^ 2 := by
  have hm : m ≤ L := by omega
  have hp := Nat.mul_le_mul hm (show 2 * (m + t) + 5 ≤ 2 * L + 5 by omega)
  nlinarith only [hp]

theorem fields_exec (p n r s : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .emit), default, state (input p n r s).reverse [] [] [] [] []⟩
      ⟨none, default, state (input p n r s).reverse [] [] [] [] (input n p r s).reverse⟩
      (10000 * (1 + (input p n r s).length) ^ 2) := by
  let bits := input p n r s
  let src := bits.reverse
  let L := bits.length
  have hlen : L = (natBits p).length + (natBits n).length + (natBits r).length + (natBits s).length := by
    simp [L, bits, input, List.length_append, Nat.add_assoc]
  have e0 := copy_call bits default
  have er0 := (read_call 0 p src (natBits n ++ natBits r ++ natBits s) [] [] (putIO default none)).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_nil]; omega))
  have ed0 := (drain_call 0 src (natBits n ++ natBits r ++ natBits s) p.bits (natBits p).reverse [] (readLast p)).mono
    (drain_fee (show p.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er1 := (read_call 1 n src (natBits r ++ natBits s) (natBits p).reverse [] (readLast p)).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed1 := (drain_call 1 src (natBits r ++ natBits s) n.bits (natBits p).reverse (natBits n).reverse (readLast n)).mono
    (drain_fee (show n.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have ej1 := (join1_call src (natBits r ++ natBits s) (natBits p) (natBits n).reverse (readLast n)).mono
    (by simpa only [Nat.add_zero] using transfer_fee (show (natBits p).length + 0 ≤ L by omega))
  have ej2 := (join2_call src (natBits r ++ natBits s) (natBits p) (natBits n).reverse (readLast n)).mono
    (transfer_fee (show (natBits p).length + (natBits n).reverse.length ≤ L by simp only [List.length_reverse]; omega))
  have er2 := (read_call 2 r src (natBits s) [] (natBits n ++ natBits p).reverse (readLast n)).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed2 := (drain_call 2 src (natBits s) r.bits [] (natBits n ++ natBits p ++ natBits r).reverse (readLast r)).mono
    (drain_fee (show r.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  have er3 := (read_call 3 s src [] [] (natBits n ++ natBits p ++ natBits r).reverse (readLast r)).mono
    (read_fee _ _ _ L (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega))
  have ed3 := (drain_call 3 src [] s.bits [] (input n p r s).reverse (readLast s)).mono
    (drain_fee (show s.bits.length ≤ L by simp only [natBits_length] at hlen; omega))
  simp only [input, List.append_nil, List.reverse_append, List.append_assoc] at er0 ed0 er1 ed1 ej1 ej2 er2 ed2 er3 ed3
  have ep := (((((((((e0.trans er0).trans ed0).trans er1).trans ed1).trans ej1).trans ej2).trans er2).trans ed2).trans er3).trans ed3
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, putIO (readLast s) none, state src [] [] [] [] (input n p r s).reverse⟩
      ⟨none, default, state src [] [] [] [] (input n p r s).reverse⟩ 1 := ⟨1, rfl, le_rfl⟩
  simp only [input, List.reverse_append, List.append_assoc] at done
  have he := (ep.trans done).mono (show _ ≤ 10000 * (1 + L) ^ 2 by
    have hpos : 0 < (1 + L) ^ 2 := by positivity
    dsimp only [L, bits] at hpos ⊢
    omega)
  simpa only [L, src, bits, input, List.reverse_append, List.append_assoc] using he

def initial (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some (.copy .emit), default, state (RedundantGridTable.encode x).reverse [] [] [] [] []⟩
def finalState (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (RedundantGridTable.encode x).reverse [] [] [] []
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse
def budget (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  10000 * (1 + (RedundantGridTable.encode x).length) ^ 2

theorem source_exec (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨none, default, finalState x⟩ (budget x) := by
  simpa only [initial, finalState, budget, input, RedundantGridTable.encode,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg, List.append_assoc] using
      fields_exec x.num.1 x.num.2 x.den.1 x.den.2
theorem output (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x .output = (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse := rfl
theorem source_preserved (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x .source = (RedundantGridTable.encode x).reverse := rfl
theorem budget_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) :
    budget x ≤ 10000 * (8 * b + 13) ^ 2 := by
  have h := RedundantGridTable.encode_length hx
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
