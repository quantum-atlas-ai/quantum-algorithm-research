import Qatlib.Concepts.QueryComplexity.DegreeMethod.BitWordNaturalExecution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag

/-! A paid canonical natural-field read and duplicate. The input field is
read from tape, emitted to cfg, then emitted again from its retained binary
value to tasks. The value is retained for subsequent tag dispatch or drain. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatCopy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Turing

inductive Slot where
  | reader | markers | payload | value | temporary | cfg | tasks | tag | output
  deriving DecidableEq
instance : Fintype Slot := Fintype.ofList [.reader, .markers, .payload, .value, .temporary, .cfg, .tasks, .tag, .output] (by intro x; cases x <;> simp)
structure Local where
  reader : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
  tag : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Local
  io : Option Bool
  deriving Fintype
instance : Inhabited Local := ⟨⟨default,default,none⟩⟩
inductive Label where
  | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.read (.read .unary)⟩

def store (reader value cfg tasks tag : Bits) : Slot → Bits
  | .reader => reader | .value => value | .cfg => cfg | .tasks => tasks | .tag => tag | _ => []
def getRead (v : Local) := v.reader
def putRead (v : Local) (r : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := {v with reader:=r}
def getTag (v : Local) := v.tag
def putTag (v : Local) (t : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Local) : Local := {v with tag:=t}
def getIO (v : Local) := v.io
def putIO (v : Local) (b : Option Bool) : Local := {v with io:=b}
theorem putRead_getRead (v : Local) : putRead v (getRead v)=v := by cases v; rfl
theorem putIO_getIO (v : Local) : putIO v (getIO v)=v := by cases v; rfl

def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .value | .temporary => .temporary | .output => .cfg
def emitCode : Fin 3 → Slot | 0 => .value | 1 => .temporary | _ => .tasks

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.emit .count) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .emit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .done => .halt

def readFrame (tasks tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits) : Slot → Bits
  | .reader => S .reader | .markers => S .markers | .payload => S .payload
  | .value => S .value | .temporary => S .temporary | .cfg => S .output
  | .tasks => tasks | .tag => tag | .output => []
def emitFrame (reader cfg tag : Bits) (S : Fin 3 → Bits) : Slot → Bits
  | .reader => reader | .value => S 0 | .temporary => S 1 | .cfg => cfg
  | .tasks => S 2 | .tag => tag | _ => []

theorem readFrame_at (tasks tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot) :
    readFrame tasks tag S (readCode k)=S k := by cases k <;> rfl
theorem readFrame_update (tasks tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits)
    (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot) (bs : Bits) :
    readFrame tasks tag (Function.update S k bs)=Function.update (readFrame tasks tag S) (readCode k) bs := by
  funext j
  cases k <;> cases j <;> simp [readFrame,readCode,Function.update]
theorem readFrame_store (reader value cfg tasks tag : Bits) :
    readFrame tasks tag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store reader [] [] value [] cfg)=store reader value cfg tasks tag := by
  funext k
  cases k <;> rfl
theorem emitFrame_at (reader cfg tag : Bits) (S : Fin 3 → Bits) (k : Fin 3) :
    emitFrame reader cfg tag S (emitCode k)=S k := by fin_cases k <;> rfl
theorem emitFrame_update (reader cfg tag : Bits) (S : Fin 3 → Bits) (k : Fin 3) (bs : Bits) :
    emitFrame reader cfg tag (Function.update S k bs)=Function.update (emitFrame reader cfg tag S) (emitCode k) bs := by
  funext j
  fin_cases k <;> cases j <;> simp [emitFrame,emitCode,Function.update]
theorem emitFrame_triple (reader cfg tag value tasks : Bits) :
    emitFrame reader cfg tag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple value [] tasks)=store reader value cfg tasks tag := by
  funext k
  cases k <;> rfl

def readLast (n : ℕ) (v : Local) : Local :=
  putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

theorem read_call (n : ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),v,store (natBits n++tail) [] cfg tasks tag⟩
      ⟨some (.emit .count),readLast n v,store tail n.bits ((natBits n).reverse++cfg) tasks tag⟩
      (500*(1+(natBits n++tail).length+cfg.length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail cfg (getRead v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution readCode Label.read (.emit .count) getRead putRead
    (readFrame tasks tag) (readFrame_at tasks tag) (readFrame_update tasks tag)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at hN hNC
  simp only [putRead_getRead,readFrame_store] at hN hNC
  exact ⟨ticks,hN,hNC.trans_le hc⟩

theorem emit_call (n : ℕ) (reader cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.emit .count),v,store reader n.bits cfg tasks tag⟩
      ⟨some .done,putIO v none,store reader n.bits cfg ((natBits n).reverse++tasks) tag⟩
      (100*(1+n.bits.length+tasks.length)^2) := by
  have hr := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n tasks (getIO v)).1
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.clock_bound n tasks (getIO v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution emitCode Label.emit .done getIO putIO
    (emitFrame reader cfg tag) (emitFrame_at reader cfg tag) (emitFrame_update reader cfg tag)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program program (fun _ => rfl)
    v (4*n.bits.length+5) _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_getIO,emitFrame_triple] at hN hNC
  exact ⟨_,hN,hNC.trans_le hc⟩

theorem done_call (reader value cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store reader value cfg tasks tag⟩
      ⟨none,v,store reader value cfg tasks tag⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem complete_exact (n : ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),v,store (natBits n++tail) [] cfg tasks tag⟩
      ⟨none,putIO (readLast n v) none,
        store tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) tag⟩
      (1000*(1+(natBits n).length+tail.length+cfg.length+tasks.length)^2) := by
  have hr := read_call n tail cfg tasks tag v
  have he := emit_call n tail ((natBits n).reverse++cfg) tasks tag (readLast n v)
  have hd := done_call tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) tag
    (putIO (readLast n v) none)
  refine ((hr.trans he).trans hd).mono ?_
  let D := 1+(natBits n).length+tail.length+cfg.length+tasks.length
  have hn : n.bits.length ≤ (natBits n).length := by simp [natBits]
  have hD : 1 ≤ D := by dsimp [D]; omega
  have h₁ : 1+(natBits n++tail).length+cfg.length ≤ D := by
    dsimp [D]; simp only [List.length_append]; omega
  have h₂ : 1+n.bits.length+tasks.length ≤ D := by dsimp [D]; omega
  have hs₁ := Nat.mul_le_mul h₁ h₁
  have hs₂ := Nat.mul_le_mul h₂ h₂
  change 500*(1+(natBits n++tail).length+cfg.length)^2+
    100*(1+n.bits.length+tasks.length)^2+1 ≤ 1000*D^2
  nlinarith

theorem complete (n : ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),v,store (natBits n++tail) [] cfg tasks tag⟩
      ⟨none,last,store tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) tag⟩
      (1000*(1+(natBits n).length+tail.length+cfg.length+tasks.length)^2) :=
  ⟨_,complete_exact n tail cfg tasks tag v⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatCopy
