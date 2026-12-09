import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Classical preparation of one reserved result cell at absolute raw head 0.
The actual machine consumes canonical action mode 10 and emits false::payload
for every payload. Both reversals, both header pops, the new cell and raw I/O
are paid. No malformed-input rejection or quantum operation is asserted. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanResultCellPreparation
set_option autoImplicit false
open Turing

abbrev Slot := Fin 2
abbrev Local := Option Bool
inductive Label where | first (l : Fin 1) | prepare | second (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.first 0⟩

def store (result work : Bits) : Slot → Bits | 0 => result | _ => work
def getIO (v : Local) : Option Bool := v
def putIO (_ : Local) (v : Option Bool) : Local := v
theorem putIO_get (v : Local) : putIO v (getIO v)=v := rfl

def secondCode : Fin 2 → Slot | 0 => 1 | _ => 0

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .first l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.first .prepare getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .prepare => .pop 1 (fun v _ => v) (.pop 1 (fun v _ => v)
      (.push 0 (fun _ => false) (.goto (fun _ => .second 0))))
  | .second l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt secondCode Label.second .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem store_zero (a b : Bits) : store a b 0=a := rfl
theorem store_one (a b : Bits) : store a b 1=b := rfl
theorem store_update_zero (a b bits : Bits) :
    Function.update (store a b) 0 bits=store bits b := by funext k; fin_cases k <;> rfl
theorem store_update_one (a b bits : Bits) :
    Function.update (store a b) 1 bits=store a bits := by funext k; fin_cases k <;> rfl
theorem store_pair (a b : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b=store a b := by
  funext k; fin_cases k <;> rfl

/-- The first actual transfer restores the input's forward reading order. -/
theorem first_call (input : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.first 0),v,store input []⟩
      ⟨some .prepare,none,store [] input.reverse⟩
      (input.length*(2*input.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.first .prepare getIO putIO
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (input.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input [] v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,putIO,store_pair,List.append_nil] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,← store_pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

/-- Two real pops remove the canonical mode cells, then a real push reserves
false in the final output bank. The payload is neither decoded nor supplied
as a finite-control constant. -/
theorem prepare_call (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prepare,v,store [] ([true,false]++payload)⟩
      ⟨some (.second 0),v,store [false] payload⟩ (4*payload.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,
      store_zero,store_one,store_update_zero,store_update_one]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_zero,store_one,store_update_zero,store_update_one]
    omega

def secondFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 1) (S 0)
theorem secondFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    secondFrame S (secondCode k)=S k := by fin_cases k <;> rfl
theorem secondFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    secondFrame (Function.update S k bits)=Function.update (secondFrame S) (secondCode k) bits := by
  funext j; fin_cases k <;> fin_cases j <;> rfl
theorem secondFrame_pair (a b : Bits) : secondFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=store b a := by
  funext k; fin_cases k <;> rfl

/-- The second actual transfer puts the payload reverse above the reserved
cell. It consumes the work bank completely. -/
theorem second_call (payload result : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.second 0),v,store result payload⟩
      ⟨some .done,none,store (payload.reverse++result) []⟩
      (payload.length*(2*(payload.length+result.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution secondCode Label.second .done getIO putIO
    secondFrame secondFrame_at secondFrame_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (payload.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run payload result v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO,secondFrame_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (out : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,none,store out []⟩
      ⟨none,none,store out []⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

/-- The initial finite local may be arbitrary. The final store contains only
reverse(false::payload), ready for the ordinary clean raw compiler. -/
theorem complete_poly (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.first 0),v,store ([true,false]++payload).reverse []⟩
      ⟨none,none,store (false::payload).reverse []⟩ (1000*(1+payload.length)^2) := by
  have hF := first_call ([true,false]++payload).reverse v
  simp only [List.reverse_reverse,List.length_reverse] at hF
  have hP := prepare_call payload none
  have hS := second_call payload [false] none
  have hD := done_call (payload.reverse++[false])
  have he := ((hF.trans hP).trans hS).trans hD
  have hfee : ([true,false]++payload).length*(2*([true,false]++payload).length+5)+3+
      (4*payload.length+16)+(payload.length*(2*(payload.length+[false].length)+5)+3)+1 ≤
      1000*(1+payload.length)^2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    nlinarith
  simpa only [List.reverse_cons] using he.mono hfee

theorem init_eq (payload : Bits) :
    (TM2.init (0 : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some (.first 0),none,store payload []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) 0 payload=store payload [] := by
    funext k; fin_cases k <;> rfl
  exact congrArg (fun S => (⟨some (.first 0),none,S⟩ :
    TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (out : Bits) : store out []=Function.update (fun _ : Slot => []) 0 out := by
  funext k; fin_cases k <;> rfl

/-- One fixed finite raw machine handles every payload. It really consumes
mode 10 and prepares the head-zero result cell, with whole raw I/O charged.
The physical source or subsequent overwrite of that cell is not claimed. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ payload : Bits, Runs M ([true,false]++payload) (false::payload)
        (C*(1+payload.length)^2) (C*(1+payload.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (0 : Slot) (0 : Slot)
  refine ⟨q,M,2000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro payload
  obtain ⟨ticks,hr,hc⟩ := complete_poly payload none
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (0 : Slot) ([true,false]++payload).reverse)=
      some ⟨none,none,Function.update (fun _ => []) (0 : Slot) (false::payload).reverse⟩ := by
    rw [init_eq,← output_eq]
    exact hr
  have hraw := hM ([true,false]++payload) (false::payload) ticks none hrun
  let D := 1+payload.length
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (0 : Slot) ([true,false]++payload).reverse) ≤ 1000*D^2 := by
    rw [init_eq]
    exact hc
  have hi : 1+([true,false]++payload).length ≤ 3*D := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp only [D]
    omega
  have ho : 1+(false::payload).length ≤ 2*D := by
    simp only [List.length_cons]
    dsimp only [D]
    omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+([true,false]++payload).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init (0 : Slot) ([true,false]++payload).reverse)+
      (1+(false::payload).length)^2 ≤ 2000*D^2 := by
    calc
      _ ≤ (3*D)^2+1000*D^2+(2*D)^2 :=
        Nat.add_le_add (Nat.add_le_add hi2 hclock) ho2
      _ = 1013*D^2 := by ring
      _ ≤ 2000*D^2 := Nat.mul_le_mul_right (D^2) (by decide)
  have hb : C*((1+([true,false]++payload).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init (0 : Slot) ([true,false]++payload).reverse)+
      (1+(false::payload).length)^2) ≤ (2000*C)*(1+payload.length)^2 := by
    calc
      _ ≤ C*(2000*(1+payload.length)^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanResultCellPreparation
