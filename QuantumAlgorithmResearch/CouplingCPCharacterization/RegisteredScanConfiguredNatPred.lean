import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatCopy
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A real canonical predecessor field. The fixed-width counter output is
actually reversed and normalized before the canonical natural emitter runs.
The input is positive; this is not an underflow implementation of pred zero. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatPred
set_option autoImplicit false
open Turing
namespace Nat
export RegisteredScanConfiguredNatCopy (Slot Local getIO putIO putIO_getIO)
end Nat
abbrev Slot := Nat.Slot
abbrev Local := Nat.Local

inductive Label where
  | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | toCounter (l : Fin 1) | counter (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Label)
  | toPayload (l : Fin 1) | normalize (l : Fin 1) | canonical (l : Fin 1)
  | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | drain (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.read .unary⟩

def getCounter (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local := v.reader.1
def putCounter (v : Local) (c : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) : Local := {v with reader:=(c,v.reader.2)}
theorem putCounter_get (v : Local) : putCounter v (getCounter v)=v := by cases v; rfl

def readCode : Fin 3 → Slot | 0 => .reader | 1 => .markers | _ => .payload
def transferCode (back : Bool) : Fin 2 → Slot
  | 0 => if back then .value else .payload
  | _ => if back then .payload else .value
def counterCode : Fin 2 → Slot | 0 => .value | _ => .temporary
def normalizeCode (_ : Fin 1) : Slot := .payload
def emitCode : Fin 3 → Slot | 0 => .value | 1 => .temporary | _ => .output
def drainCode (_ : Fin 1) : Slot := .value

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.toCounter 0) getCounter putCounter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program l)
  | .toCounter l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode false) Label.toCounter (.counter .borrow)
      Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .counter l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt counterCode Label.counter (.toPayload 0)
      getCounter putCounter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program l)
  | .toPayload l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode true) Label.toPayload (.normalize 0)
      Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .normalize l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt normalizeCode Label.normalize (.canonical 0)
      Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program l)
  | .canonical l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode false) Label.canonical (.emit .count)
      Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .emit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit (.drain 0) Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode Label.drain .done Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

/-- Markers are empty at every public boundary. Spectator banks are explicit. -/
def store (reader payload value temporary cfg tasks tag output : Bits) : Slot → Bits
  | .reader => reader | .payload => payload | .value => value | .temporary => temporary
  | .cfg => cfg | .tasks => tasks | .tag => tag | .output => output | .markers => []

def readFrame (cfg tasks tag output : Bits) (S : Fin 3 → Bits) : Slot → Bits
  | .reader => S 0 | .markers => S 1 | .payload => S 2
  | .cfg => cfg | .tasks => tasks | .tag => tag | .output => output | _ => []
def transferFrame (back : Bool) (reader temporary cfg tasks tag output : Bits)
    (S : Fin 2 → Bits) : Slot → Bits :=
  store reader (if back then S 1 else S 0) (if back then S 0 else S 1)
    temporary cfg tasks tag output
def counterFrame (reader payload cfg tasks tag output : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  store reader payload (S 0) (S 1) cfg tasks tag output
def normalizeFrame (reader value temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  store reader (S 0) value temporary cfg tasks tag output
def emitFrame (reader payload cfg tasks tag : Bits) (S : Fin 3 → Bits) : Slot → Bits :=
  store reader payload (S 0) (S 1) cfg tasks tag (S 2)
def drainFrame (reader payload temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  store reader payload (S 0) temporary cfg tasks tag output

theorem read_at (cfg tasks tag output : Bits) (S : Fin 3 → Bits) (k : Fin 3) :
    readFrame cfg tasks tag output S (readCode k)=S k := by fin_cases k <;> rfl
theorem read_update (cfg tasks tag output : Bits) (S : Fin 3 → Bits) (k : Fin 3) (bs : Bits) :
    readFrame cfg tasks tag output (Function.update S k bs)=
      Function.update (readFrame cfg tasks tag output S) (readCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem read_triple (cfg tasks tag output a d : Bits) :
    readFrame cfg tasks tag output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple a [] d)=store a d [] [] cfg tasks tag output := by
  funext k; cases k <;> rfl

theorem transfer_at (back : Bool) (reader temporary cfg tasks tag output : Bits)
    (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame back reader temporary cfg tasks tag output S (transferCode back k)=S k := by
  cases back <;> fin_cases k <;> rfl
theorem transfer_update (back : Bool) (reader temporary cfg tasks tag output : Bits)
    (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame back reader temporary cfg tasks tag output (Function.update S k bs)=
      Function.update (transferFrame back reader temporary cfg tasks tag output S) (transferCode back k) bs := by
  funext j; cases back <;> fin_cases k <;> cases j <;> rfl
theorem transfer_pair (back : Bool) (reader temporary cfg tasks tag output a d : Bits) :
    transferFrame back reader temporary cfg tasks tag output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=
      store reader (if back then d else a) (if back then a else d) temporary cfg tasks tag output := by
  funext k; cases k <;> rfl

theorem counter_at (reader payload cfg tasks tag output : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    counterFrame reader payload cfg tasks tag output S (counterCode k)=S k := by fin_cases k <;> rfl
theorem counter_update (reader payload cfg tasks tag output : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    counterFrame reader payload cfg tasks tag output (Function.update S k bs)=
      Function.update (counterFrame reader payload cfg tasks tag output S) (counterCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem counter_pair (reader payload cfg tasks tag output a d : Bits) :
    counterFrame reader payload cfg tasks tag output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store reader payload a d cfg tasks tag output := by
  funext k; cases k <;> rfl

theorem normalize_at (reader value temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    normalizeFrame reader value temporary cfg tasks tag output S (normalizeCode k)=S k := by fin_cases k; rfl
theorem normalize_update (reader value temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    normalizeFrame reader value temporary cfg tasks tag output (Function.update S k bs)=
      Function.update (normalizeFrame reader value temporary cfg tasks tag output S) (normalizeCode k) bs := by
  funext j; fin_cases k; cases j <;> rfl
theorem normalize_single (reader value temporary cfg tasks tag output bs : Bits) :
    normalizeFrame reader value temporary cfg tasks tag output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bs)=
      store reader bs value temporary cfg tasks tag output := by funext k; cases k <;> rfl

theorem emit_at (reader payload cfg tasks tag : Bits) (S : Fin 3 → Bits) (k : Fin 3) :
    emitFrame reader payload cfg tasks tag S (emitCode k)=S k := by fin_cases k <;> rfl
theorem emit_update (reader payload cfg tasks tag : Bits) (S : Fin 3 → Bits) (k : Fin 3) (bs : Bits) :
    emitFrame reader payload cfg tasks tag (Function.update S k bs)=
      Function.update (emitFrame reader payload cfg tasks tag S) (emitCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem emit_triple (reader payload cfg tasks tag a d out : Bits) :
    emitFrame reader payload cfg tasks tag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple a d out)=store reader payload a d cfg tasks tag out := by
  funext k; cases k <;> rfl

theorem drain_at (reader payload temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader payload temporary cfg tasks tag output S (drainCode k)=S k := by fin_cases k; rfl
theorem drain_update (reader payload temporary cfg tasks tag output : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    drainFrame reader payload temporary cfg tasks tag output (Function.update S k bs)=
      Function.update (drainFrame reader payload temporary cfg tasks tag output S) (drainCode k) bs := by
  funext j; fin_cases k; cases j <;> rfl
theorem drain_single (reader payload temporary cfg tasks tag output bs : Bits) :
    drainFrame reader payload temporary cfg tasks tag output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bs)=
      store reader payload bs temporary cfg tasks tag output := by funext k; cases k <;> rfl

def readLast (n : ℕ) (v : Local) : Local := putCounter v (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none)

theorem read_call (n : ℕ) (tail cfg tasks tag output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .unary),v,store (natBits n++tail) [] [] [] cfg tasks tag output⟩
      ⟨some (.toCounter 0),readLast n v,store tail n.bits.reverse [] [] cfg tasks tag output⟩
      (50*(1+(natBits n++tail).length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.valid_execution n tail [] (getCounter v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution readCode Label.read (.toCounter 0) getCounter putCounter
    (readFrame cfg tasks tag output) (read_at cfg tasks tag output) (read_update cfg tasks tag output)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putCounter_get,read_triple,List.append_nil,List.length_nil,Nat.add_zero] at hN hNC hc
  exact ⟨ticks,hN,hNC.trans_le hc⟩

inductive Transfer where | initial | back | canonical deriving DecidableEq,Fintype
def transferEntry : Transfer → Fin 1 → Label
  | .initial => Label.toCounter | .back => Label.toPayload | .canonical => Label.canonical
def transferNext : Transfer → Label
  | .initial => .counter .borrow | .back => .normalize 0 | .canonical => .emit .count
def transferBack : Transfer → Bool | .back => true | _ => false

theorem transfer_call (stage : Transfer) (bits reader temporary cfg tasks tag output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (transferEntry stage 0),v,
        store reader (if transferBack stage then [] else bits)
          (if transferBack stage then bits else []) temporary cfg tasks tag output⟩
      ⟨some (transferNext stage),Nat.putIO v none,
        store reader (if transferBack stage then bits.reverse else [])
          (if transferBack stage then [] else bits.reverse) temporary cfg tasks tag output⟩
      (bits.length*(2*bits.length+5)+3) := by
  have hp : ∀ l, program (transferEntry stage l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode (transferBack stage)) (transferEntry stage) (transferNext stage)
        Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l) := by cases stage <;> intro l <;> rfl
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (transferCode (transferBack stage))
    (transferEntry stage) (transferNext stage) Nat.getIO Nat.putIO
    (transferFrame (transferBack stage) reader temporary cfg tasks tag output)
    (transfer_at (transferBack stage) reader temporary cfg tasks tag output)
    (transfer_update (transferBack stage) reader temporary cfg tasks tag output)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program hp
    v (bits.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    List.append_nil,Nat.putIO_getIO,transfer_pair] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

theorem counter_call (j : ℕ) (reader cfg tasks tag output : Bits) (v : Local) :
    ∃ y : Bits, y.length=(j+1).bits.length ∧ binaryValue y=j ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        ⟨some (.counter .borrow),v,store reader [] (j+1).bits [] cfg tasks tag output⟩
        ⟨some (.toPayload 0),putCounter v (true,none),store reader [] y [] cfg tasks tag output⟩
        (10*(1+(j+1).bits.length)^2) := by
  have hp : 0 < binaryValue (j+1).bits := by rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]; omega
  obtain ⟨ticks,y,_,hlen,hval,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_positive (j+1).bits (getCounter v) hp
  have hy : binaryValue y=j := by rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits] at hval; omega
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution counterCode Label.counter (.toPayload 0) getCounter putCounter
    (counterFrame reader [] cfg tasks tag output) (counter_at reader [] cfg tasks tag output)
    (counter_update reader [] cfg tasks tag output) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putCounter_get,counter_pair] at hN hNC
  exact ⟨y,hlen,hy,⟨ticks,hN,hNC.trans_le hc⟩⟩

/-- Fixed width is not accepted as a canonical field: the real normalizer
removes the high zeroes, including the sole zero remaining after 1→0. -/
theorem normalize_call (j : ℕ) (y : Bits) (hy : binaryValue y=j)
    (reader cfg tasks tag output : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.normalize 0),v,store reader y.reverse [] [] cfg tasks tag output⟩
      ⟨some (.canonical 0),last,store reader j.bits.reverse [] [] cfg tasks tag output⟩
      (20*(1+y.length)^2) := by
  obtain ⟨ticks,last,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.complete y.reverse (Nat.getIO v)
  simp only [List.reverse_reverse,hy,List.length_reverse] at hr hc
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution normalizeCode Label.normalize (.canonical 0) Nat.getIO Nat.putIO
    (normalizeFrame reader [] [] cfg tasks tag output) (normalize_at reader [] [] cfg tasks tag output)
    (normalize_update reader [] [] cfg tasks tag output) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Nat.putIO_getIO,normalize_single] at hN hNC
  exact ⟨Nat.putIO v last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem emit_call (j : ℕ) (reader cfg tasks tag output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit .count),v,store reader [] j.bits [] cfg tasks tag output⟩
      ⟨some (.drain 0),Nat.putIO v none,
        store reader [] j.bits [] cfg tasks tag ((natBits j).reverse++output)⟩
      (100*(1+j.bits.length+output.length)^2) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution emitCode Label.emit (.drain 0) Nat.getIO Nat.putIO
    (emitFrame reader [] cfg tasks tag) (emit_at reader [] cfg tasks tag)
    (emit_update reader [] cfg tasks tag) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program program (fun _ => rfl) v (4*j.bits.length+5) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete j output (Nat.getIO v)).1
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Nat.putIO_getIO,emit_triple] at hN hNC
  exact ⟨_,hN,hNC.trans_le (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound j output (Nat.getIO v))⟩

theorem drain_call (value reader cfg tasks tag output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain 0),v,store reader [] value [] cfg tasks tag output⟩
      ⟨some .done,Nat.putIO v none,store reader [] [] [] cfg tasks tag output⟩
      (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode Label.drain .done Nat.getIO Nat.putIO
    (drainFrame reader [] [] cfg tasks tag output) (drain_at reader [] [] cfg tasks tag output)
    (drain_update reader [] [] cfg tasks tag output) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) v (value.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Nat.putIO_getIO,drain_single] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem done_call (reader cfg tasks tag output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store reader [] [] [] cfg tasks tag output⟩
      ⟨none,v,store reader [] [] [] cfg tasks tag output⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem transfer_fee_le (r D : ℕ) (hr : r ≤ D) (hD : 1 ≤ D) :
    r*(2*r+5)+3 ≤ 10*D^2 := by
  have hs := Nat.pow_le_pow_left hr 2
  have hDD : D ≤ D^2 := Nat.le_pow (by decide)
  nlinarith

theorem drain_fee_le (r D : ℕ) (hr : r ≤ D) (hD : 1 ≤ D) :
    r^2+3*r+3 ≤ 10*D^2 := by
  have hs := Nat.pow_le_pow_left hr 2
  have hDD : D ≤ D^2 := Nat.le_pow (by decide)
  nlinarith

/-- The original positive canonical field is consumed from tape. The output
is the complete canonical predecessor field, not a fixed-width value witness.
All common work banks clear; the three explicit spectator banks are preserved. -/
theorem complete_poly (j : ℕ) (tail cfg tasks tag output : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .unary),v,store (natBits (j+1)++tail) [] [] [] cfg tasks tag output⟩
      ⟨none,last,store tail [] [] [] cfg tasks tag ((natBits j).reverse++output)⟩
      (100000*(1+(natBits (j+1)).length+tail.length+output.length)^2) := by
  let D := 1+(natBits (j+1)).length+tail.length+output.length
  let v₁ := readLast (j+1) v
  let v₂ := Nat.putIO v₁ none
  let v₃ := putCounter v₂ (true,none)
  let v₄ := Nat.putIO v₃ none
  have hR := read_call (j+1) tail cfg tasks tag output v
  have hT₁ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.toCounter 0),v₁,store tail (j+1).bits.reverse [] [] cfg tasks tag output⟩
      ⟨some (.counter .borrow),v₂,store tail [] (j+1).bits [] cfg tasks tag output⟩
      ((j+1).bits.length*(2*(j+1).bits.length+5)+3) := by
    simpa only [transferEntry,transferNext,transferBack,Bool.false_eq_true,↓reduceIte,
      List.reverse_reverse,List.length_reverse] using
      transfer_call .initial (j+1).bits.reverse tail [] cfg tasks tag output v₁
  obtain ⟨y,hylen,hyval,hC⟩ := counter_call j tail cfg tasks tag output v₂
  have hT₂ := transfer_call .back y tail [] cfg tasks tag output v₃
  obtain ⟨v₅,hN⟩ := normalize_call j y hyval tail cfg tasks tag output v₄
  let v₆ := Nat.putIO v₅ none
  let v₇ := Nat.putIO v₆ none
  let v₈ := Nat.putIO v₇ none
  have hT₃ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.canonical 0),v₅,store tail j.bits.reverse [] [] cfg tasks tag output⟩
      ⟨some (.emit .count),v₆,store tail [] j.bits [] cfg tasks tag output⟩
      (j.bits.length*(2*j.bits.length+5)+3) := by
    simpa only [transferEntry,transferNext,transferBack,Bool.false_eq_true,↓reduceIte,
      List.reverse_reverse,List.length_reverse] using
      transfer_call .canonical j.bits.reverse tail [] cfg tasks tag output v₅
  have hE := emit_call j tail cfg tasks tag output v₆
  have hDr := drain_call j.bits tail cfg tasks tag ((natBits j).reverse++output) v₇
  have hDone := done_call tail cfg tasks tag ((natBits j).reverse++output) v₈
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hRarg : 1+(natBits (j+1)++tail).length ≤ D := by
    dsimp [D]; rw [List.length_append]; omega
  have hr : (j+1).bits.length ≤ (natBits (j+1)).length := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]; omega
  have hrD : (j+1).bits.length ≤ D := by dsimp [D]; omega
  have hcountarg : 1+(j+1).bits.length ≤ D := by dsimp [D]; omega
  have hjr : j.bits.length ≤ (j+1).bits.length := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length y
    rw [hyval,hylen] at h
    exact h
  have hjD : j.bits.length ≤ D := hjr.trans hrD
  have hEarg : 1+j.bits.length+output.length ≤ D := by dsimp [D]; omega
  have hR' := hR.mono (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hRarg 2))
  have hT₁' := hT₁.mono (transfer_fee_le _ D hrD hD)
  have hC' := hC.mono (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hcountarg 2))
  have hyD : y.length ≤ D := by rw [hylen]; exact hrD
  have hT₂' := hT₂.mono (transfer_fee_le _ D hyD hD)
  have hNarg : 1+y.length ≤ D := by rw [hylen]; exact hcountarg
  have hN' := hN.mono (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hNarg 2))
  have hT₃' := hT₃.mono (transfer_fee_le _ D hjD hD)
  have hE' := hE.mono (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hEarg 2))
  have hDr' := hDr.mono (drain_fee_le _ D hjD hD)
  have h := (((((((hR'.trans hT₁').trans hC').trans hT₂').trans hN').trans hT₃').trans hE').trans hDr').trans hDone
  refine ⟨v₈,h.mono ?_⟩
  have hsq : 1 ≤ D^2 := Nat.one_le_pow 2 D hD
  change 50*D^2+10*D^2+10*D^2+10*D^2+20*D^2+10*D^2+100*D^2+10*D^2+1 ≤ 100000*D^2
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatPred
