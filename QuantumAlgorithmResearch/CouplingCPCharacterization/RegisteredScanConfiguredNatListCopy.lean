import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatCopy
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Actual copying of a canonical natural-list field to both configured
accumulators. List markers are read and copied as literal bits; a natural
value, including 5, is never interpreted as a gate tag. The complete state
contract retains the unread suffix and clears every temporary work bank. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatListCopy
set_option autoImplicit false
open Turing
namespace Nat
export RegisteredScanConfiguredNatCopy
  (Slot Local store getIO putIO putIO_getIO)
end Nat
abbrev Slot := Nat.Slot
abbrev Local := Nat.Local

inductive Label where
  | loop
  | copy (l : RegisteredScanConfiguredNatCopy.Label)
  | drain (l : Fin 1)
  | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.loop⟩

def copyStart : RegisteredScanConfiguredNatCopy.Label := .read (.read .unary)
def markerNext (bit : Bool) : Label := if bit then .copy copyStart else .done
def drainCode (_ : Fin 1) : Slot := .value

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .loop => .pop .reader (fun v bit => Nat.putIO v bit)
      (.branch (fun v => (Nat.getIO v).getD false)
        (.push .cfg (fun _ => true) (.push .tasks (fun _ => true)
          (.load (fun v => Nat.putIO v none) (.goto (fun _ => .copy copyStart)))))
        (.push .cfg (fun _ => false) (.push .tasks (fun _ => false)
          (.load (fun v => Nat.putIO v none) (.goto (fun _ => .done))))))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.copy (.drain 0) id (fun _ v => v)
      (RegisteredScanConfiguredNatCopy.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode Label.drain .loop Nat.getIO Nat.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

theorem store_update_reader (r value cfg tasks tag bs : Bits) :
    Function.update (Nat.store r value cfg tasks tag) .reader bs =
      Nat.store bs value cfg tasks tag := by
  funext k
  cases k <;> rfl
theorem store_update_cfg (r value cfg tasks tag bs : Bits) :
    Function.update (Nat.store r value cfg tasks tag) .cfg bs =
      Nat.store r value bs tasks tag := by
  funext k
  cases k <;> rfl
theorem store_update_tasks (r value cfg tasks tag bs : Bits) :
    Function.update (Nat.store r value cfg tasks tag) .tasks bs =
      Nat.store r value cfg bs tag := by
  funext k
  cases k <;> rfl

theorem store_reader (r value cfg tasks tag : Bits) :
    Nat.store r value cfg tasks tag .reader=r := rfl
theorem store_cfg (r value cfg tasks tag : Bits) :
    Nat.store r value cfg tasks tag .cfg=cfg := rfl
theorem store_tasks (r value cfg tasks tag : Bits) :
    Nat.store r value cfg tasks tag .tasks=tasks := rfl

def markerFee (tail cfg tasks : Bits) : ℕ :=
  2*(tail.length+cfg.length+tasks.length)+10

/-- One actual pop and two actual pushes, including the full sweep charge. -/
theorem marker_call (bit : Bool) (tail cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .loop,v,Nat.store (bit::tail) [] cfg tasks tag⟩
      ⟨some (markerNext bit),Nat.putIO v none,
        Nat.store tail [] (bit::cfg) (bit::tasks) tag⟩
      (markerFee tail cfg tasks) := by
  refine ⟨1,?_,?_⟩
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,markerNext,
        store_reader,store_cfg,store_tasks,RegisteredScanConfiguredNatCopy.getIO,
        RegisteredScanConfiguredNatCopy.putIO,store_update_reader,
        store_update_cfg,store_update_tasks]
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
        store_reader,store_cfg,store_tasks,RegisteredScanConfiguredNatCopy.getIO,
        RegisteredScanConfiguredNatCopy.putIO,store_update_reader,
        store_update_cfg,store_update_tasks,markerFee]
      <;> omega

/-- Invoke the common actual dual-field program, retaining its binary value
until the subsequent drain. No second natural reader is introduced. -/
theorem copy_call (n : ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy copyStart),v,Nat.store (natBits n++tail) [] cfg tasks tag⟩
      ⟨some (.drain 0),last,Nat.store tail n.bits
        ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) tag⟩
      (1000*(1+(natBits n).length+tail.length+cfg.length+tasks.length)^2) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ :=
    RegisteredScanConfiguredNatCopy.complete n tail cfg tasks tag v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.copy (.drain 0) id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredNatCopy.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,id_eq] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

def drainFrame (reader cfg tasks tag : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  Nat.store reader (S 0) cfg tasks tag

theorem drainFrame_at (reader cfg tasks tag : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader cfg tasks tag S (drainCode k)=S k := by
  fin_cases k
  rfl
theorem drainFrame_update (reader cfg tasks tag : Bits) (S : Fin 1 → Bits)
    (k : Fin 1) (bs : Bits) :
    drainFrame reader cfg tasks tag (Function.update S k bs)=
      Function.update (drainFrame reader cfg tasks tag S) (drainCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl
theorem drainFrame_single (reader cfg tasks tag value : Bits) :
    drainFrame reader cfg tasks tag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack value)=
      Nat.store reader value cfg tasks tag := by
  funext k
  cases k <;> rfl

theorem drain_call (value reader cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain 0),v,Nat.store reader value cfg tasks tag⟩
      ⟨some .loop,Nat.putIO v none,Nat.store reader [] cfg tasks tag⟩
      (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode Label.drain .loop Nat.getIO Nat.putIO
    (drainFrame reader cfg tasks tag) (drainFrame_at reader cfg tasks tag)
    (drainFrame_update reader cfg tasks tag) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) v (value.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,Nat.putIO_getIO,drainFrame_single] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem done_call (reader cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,Nat.store reader [] cfg tasks tag⟩
      ⟨none,v,Nat.store reader [] cfg tasks tag⟩ 1 := by
  exact ⟨1,rfl,Nat.le_refl _⟩

def capacity (values : List ℕ) (tail cfg tasks : Bits) : ℕ :=
  1+tail.length+cfg.length+tasks.length+
    2*(RegisteredScanControlBits.natList values).length

def budget (values : List ℕ) (tail cfg tasks : Bits) : ℕ :=
  1100*(values.length+1)*(capacity values tail cfg tasks)^2

theorem capacity_cons (n : ℕ) (values : List ℕ) (tail cfg tasks : Bits) :
    capacity values tail ((natBits n).reverse++true::cfg)
      ((natBits n).reverse++true::tasks)=capacity (n::values) tail cfg tasks := by
  simp only [capacity,RegisteredScanControlBits.natList,List.length_cons,
    List.length_append,List.length_reverse,List.length_nil]
  omega

/-- Full actual list copy, including nil, both reverse accumulators and every
temporary work bank. The tag bank is a preserved spectator. -/
theorem complete (values : List ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .loop,v,Nat.store (RegisteredScanControlBits.natList values++tail)
        [] cfg tasks tag⟩
      ⟨none,last,Nat.store tail []
        ((RegisteredScanControlBits.natList values).reverse++cfg)
        ((RegisteredScanControlBits.natList values).reverse++tasks) tag⟩
      (budget values tail cfg tasks) := by
  induction values generalizing cfg tasks v with
  | nil =>
      have hm := marker_call false tail cfg tasks tag v
      have hd := done_call tail (false::cfg) (false::tasks) tag (Nat.putIO v none)
      refine ⟨Nat.putIO v none,?_⟩
      have he := hm.trans hd
      have hcost : markerFee tail cfg tasks+1 ≤ budget [] tail cfg tasks := by
        unfold markerFee budget capacity
        simp only [List.length_nil,RegisteredScanControlBits.natList,
          List.length_cons,List.length_nil]
        nlinarith
      have he' := he.mono hcost
      simpa [RegisteredScanControlBits.natList,markerNext] using he'
  | cons n values ih =>
      let rest := RegisteredScanControlBits.natList values++tail
      let cfg' := (natBits n).reverse++true::cfg
      let tasks' := (natBits n).reverse++true::tasks
      have hm := marker_call true (natBits n++rest) cfg tasks tag v
      obtain ⟨middle,hc⟩ := copy_call n rest (true::cfg) (true::tasks) tag
        (Nat.putIO v none)
      have hd := drain_call n.bits rest cfg' tasks' tag middle
      obtain ⟨last,hi⟩ := ih cfg' tasks' (Nat.putIO middle none)
      have he := ((hm.trans hc).trans hd).trans hi
      refine ⟨last,?_⟩
      have hcap : capacity values tail cfg' tasks'=capacity (n::values) tail cfg tasks :=
        capacity_cons n values tail cfg tasks
      have hB : 1 ≤ capacity (n::values) tail cfg tasks := by unfold capacity; omega
      have hfield : 1+(natBits n).length+rest.length+(true::cfg).length+
          (true::tasks).length ≤ capacity (n::values) tail cfg tasks := by
        dsimp only [rest]
        simp only [capacity,RegisteredScanControlBits.natList,List.length_cons,
          List.length_append]
        omega
      have hn : n.bits.length ≤ capacity (n::values) tail cfg tasks := by
        have hnat : n.bits.length ≤ (natBits n).length := by
          rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
          omega
        omega
      have hmfee : markerFee (natBits n++rest) cfg tasks ≤
          12*capacity (n::values) tail cfg tasks := by
        dsimp only [rest]
        simp only [markerFee,capacity,RegisteredScanControlBits.natList,
          List.length_cons,List.length_append]
        omega
      have hcost : markerFee (natBits n++rest) cfg tasks+
          1000*(1+(natBits n).length+rest.length+(true::cfg).length+
            (true::tasks).length)^2+
          (n.bits.length^2+3*n.bits.length+3)+budget values tail cfg' tasks' ≤
          budget (n::values) tail cfg tasks := by
        have hfield2 := Nat.pow_le_pow_left hfield 2
        have hn2 := Nat.pow_le_pow_left hn 2
        have hBB : capacity (n::values) tail cfg tasks ≤
            (capacity (n::values) tail cfg tasks)^2 := by
          have hmul := Nat.mul_le_mul_left (capacity (n::values) tail cfg tasks) hB
          simpa only [Nat.mul_one,pow_two] using hmul
        have hstep : markerFee (natBits n++rest) cfg tasks+
            1000*(1+(natBits n).length+rest.length+(true::cfg).length+
              (true::tasks).length)^2+(n.bits.length^2+3*n.bits.length+3) ≤
            1100*(capacity (n::values) tail cfg tasks)^2 := by
          nlinarith
        simp only [List.length_cons] at hstep
        simp only [budget,hcap,List.length_cons]
        nlinarith
      have he' := he.mono hcost
      simpa [RegisteredScanControlBits.natList,rest,cfg',tasks',
        markerNext,List.append_assoc] using he'

theorem natList_length_ge (values : List ℕ) :
    values.length+1 ≤ (RegisteredScanControlBits.natList values).length := by
  induction values with
  | nil => decide
  | cons n values ih =>
      simp only [RegisteredScanControlBits.natList,List.length_cons,List.length_append]
      omega

theorem budget_le (values : List ℕ) (tail cfg tasks : Bits) :
    budget values tail cfg tasks ≤
      4400*(1+(RegisteredScanControlBits.natList values++tail).length+
        cfg.length+tasks.length)^3 := by
  let D := 1+(RegisteredScanControlBits.natList values++tail).length+
    cfg.length+tasks.length
  have hcount : values.length+1 ≤ D := by
    have hv := natList_length_ge values
    dsimp [D]
    rw [List.length_append]
    omega
  have hcap : capacity values tail cfg tasks ≤ 2*D := by
    dsimp [capacity,D]
    rw [List.length_append]
    omega
  change 1100*(values.length+1)*(capacity values tail cfg tasks)^2 ≤ 4400*D^3
  calc
    _ ≤ 1100*D*(2*D)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1100 hcount) (Nat.pow_le_pow_left hcap 2)
    _ = _ := by ring

theorem complete_poly (values : List ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .loop,v,Nat.store (RegisteredScanControlBits.natList values++tail)
        [] cfg tasks tag⟩
      ⟨none,last,Nat.store tail []
        ((RegisteredScanControlBits.natList values).reverse++cfg)
        ((RegisteredScanControlBits.natList values).reverse++tasks) tag⟩
      (4400*(1+(RegisteredScanControlBits.natList values++tail).length+
        cfg.length+tasks.length)^3) := by
  obtain ⟨last,he⟩ := complete values tail cfg tasks tag v
  exact ⟨last,he.mono (budget_le values tail cfg tasks)⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredNatListCopy
