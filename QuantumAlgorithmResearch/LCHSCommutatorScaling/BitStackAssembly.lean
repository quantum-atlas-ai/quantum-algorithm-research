import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-! Compilation and actual finite-time fragment exits. Intermediate exits are
observed at their real arrival time; only a final halt may absorb extra fuel.
All continuations and conditional branches execute existing bit instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
open QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
open scoped BigOperators Classical

@[simp] theorem framed_at {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (i : Fin k) :
    framedTapes e v f (e i) = v i := e.injective.extend_apply v f i

theorem framed_off {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (j : Fin h)
    (hj : ¬ ∃ i, e i = j) : framedTapes e v f j = f j :=
  Function.extend_apply' v f j hj

theorem framed_update {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (i : Fin k) (bs : List Bool) :
    framedTapes e (Function.update v i bs) f =
      Function.update (framedTapes e v f) (e i) bs := by
  funext j
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a,rfl⟩ := hj
    by_cases ha : a = i
    · subst a; simp
    · have he : e a ≠ e i := fun h => ha (e.injective h)
      simp [Function.update_of_ne,ha,he]
  · have he : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    rw [framed_off e _ f j hj,Function.update_of_ne he,framed_off e v f j hj]

theorem framed_restrict {k h : ℕ} (e : Fin k ↪ Fin h)
    (f : Fin h → List Bool) : framedTapes e (fun i => f (e i)) f = f := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj; simp
  · exact framed_off e _ f j hj

theorem framed_snoc {k K : ℕ} (e : Fin k ↪ Fin K)
    (v : Fin k → List Bool) (f : Fin K → List Bool) :
    framedTapes (reservedPorts e) v (Fin.snoc f []) = Fin.snoc (framedTapes e v f) [] := by
  change Function.extend (Fin.castSucc ∘ e) v (Fin.snoc f []) = _
  rw [e.injective.extend_comp (Fin.castSucc_injective K)]
  have hf : Fin.snoc f [] ∘ Fin.castSucc = f := by funext i; simp
  rw [hf]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨i,hi⟩; exact Fin.castSucc_ne_last i hi)]
    simp
  · rw [(Fin.castSucc_injective K).extend_apply]
    simp [framedTapes]

@[simp] theorem embed_restrict {p S k K : ℕ} (pc : Fin p ↪ Fin S)
    (port : Fin k ↪ Fin K) (label : Fin p) (frame : Fin K → List Bool) :
    embedFragment pc port ⟨label,fun i => frame (port i)⟩ frame =
      ⟨pc label,Fin.snoc frame []⟩ := by
  simp only [embedFragment,framed_restrict]

theorem run_succ {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (n+1) x = bitStackRun P n (bitStackStep P x) := rfl

theorem run_succ' {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (n+1) x = bitStackStep P (bitStackRun P n x) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (m n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (m+n) x = bitStackRun P m (bitStackRun P n x) :=
  Function.iterate_add_apply _ _ _ _

theorem run_halt {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (x : BitStackConfig s k) (hx : P x.pc = .halt) (n : ℕ) :
    bitStackRun P n x = x :=
  Function.iterate_fixed (by simp [bitStackStep,hx]) n

theorem mapped_step {s t k h : ℕ} (pc : Fin s → Fin t) (e : Fin k ↪ Fin h)
    (P : Fin s → BitStackInstruction s k) (R : Fin t → BitStackInstruction t h)
    (x : BitStackConfig s k) (f : Fin h → List Bool)
    (hx : R (pc x.pc) = mapInstruction pc e (P x.pc)) :
    bitStackStep R ⟨pc x.pc,framedTapes e x.tapes f⟩ =
      ⟨pc (bitStackStep P x).pc,framedTapes e (bitStackStep P x).tapes f⟩ := by
  cases hi : P x.pc with
  | halt => simp [bitStackStep,hx,hi,mapInstruction]
  | push i b next => simp [bitStackStep,hx,hi,mapInstruction,framed_update]
  | pop i empty zero one =>
    cases ht : x.tapes i with
    | nil => simp [bitStackStep,hx,hi,mapInstruction,ht]
    | cons b bs =>
      cases b <;> simp [bitStackStep,hx,hi,mapInstruction,ht,framed_update]

theorem compiler_fragments : CompilerFragments := by
  intro blocks K sizes arities body ports onHalt b i
  change assemble sizes arities body ports onHalt ((addressCode sizes) ⟨b,i⟩) = _
  unfold assemble
  rw [Equiv.symm_apply_apply]

theorem fragment_step {p S k K : ℕ}
    (P : Fin p → BitStackInstruction p k) (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1))
    (hSpec : FragmentSpec P R pc port onHalt)
    (x : BitStackConfig p k) (frame : Fin K → List Bool) (hx : P x.pc ≠ .halt) :
    bitStackStep R (embedFragment pc port x frame) =
      embedFragment pc port (bitStackStep P x) frame := by
  have hi := hSpec x.pc
  rw [if_neg hx] at hi
  have h := mapped_step pc (reservedPorts port) P R x (Fin.snoc frame []) hi
  simpa only [framed_snoc,embedFragment] using h

theorem fragment_exit : FragmentExit := by
  intro p S k K P R pc port onHalt hSpec x frame budget hhalt
  induction budget generalizing x with
  | zero =>
    refine ⟨0,le_rfl,rfl,?_⟩
    intro j hj
    omega
  | succ budget ih =>
    by_cases hx : P x.pc = .halt
    · refine ⟨0,by omega,?_,?_⟩
      · rw [run_halt P x hx]
        rfl
      · intro j hj; omega
    · rw [run_succ] at hhalt
      obtain ⟨steps,hsteps,hrun,hfirst⟩ := ih (bitStackStep P x) hhalt
      refine ⟨steps+1,by omega,?_,?_⟩
      · rw [run_succ,fragment_step P R pc port onHalt hSpec x frame hx,hrun,run_succ]
      · intro j hj
        cases j with
        | zero => simpa only [bitStackRun,Function.iterate_zero_apply] using hx
        | succ j =>
          rw [run_succ]
          exact hfirst j (by omega)

theorem paid_fragment_jump : PaidFragmentJump := by
  intro p S k K P R pc port onHalt hSpec x frame budget target hhalt hjump
  obtain ⟨steps,hsteps,hrun,_⟩ := fragment_exit p S k K P R pc port onHalt
    hSpec x frame budget hhalt
  have hexit : R (pc (bitStackRun P budget x).pc) = paidJump target := by
    rw [hSpec (bitStackRun P budget x).pc,if_pos hhalt,hjump]
  refine ⟨steps+1,by omega,by omega,?_⟩
  rw [run_succ',hrun]
  simp [bitStackStep,embedFragment,hexit,paidJump]

theorem snoc_update {K : ℕ} (frame : Fin K → List Bool) (i : Fin K) (bs : List Bool) :
    Function.update (Fin.snoc frame [] : Fin (K+1) → List Bool) i.castSucc bs =
      Fin.snoc (Function.update frame i bs) [] :=
  (Fin.snoc_update (α := fun _ : Fin (K+1) => List Bool) [] frame i bs).symm

theorem actual_branch_step : ActualBranchStep := by
  intro S K R pc empty zero one i frame hR
  cases ht : frame i with
  | nil => simp [bitStackRun,bitStackStep,hR,ht]
  | cons b bs => simp [bitStackRun,bitStackStep,hR,ht]

theorem stored_update {s k : ℕ} (x : BitStackConfig s k) (pc : Fin s)
    (i : Fin k) (bs : List Bool) :
    bitStackStoredBits (⟨pc,Function.update x.tapes i bs⟩ : BitStackConfig s k) +
      (x.tapes i).length = bitStackStoredBits x + bs.length := by
  have h : ∀ j : Fin k,
      (Function.update x.tapes i bs j).length + (if j=i then (x.tapes i).length else 0) =
      (x.tapes j).length + (if j=i then bs.length else 0) := by
    intro j
    by_cases hj : j=i
    · subst j; simp [Nat.add_comm]
    · simp [Function.update_of_ne,hj]
  have hh := congrArg (fun v : Fin k → ℕ => ∑ j, v j) (funext h)
  simpa [bitStackStoredBits,Finset.sum_add_distrib] using hh

theorem step_stored {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (x : BitStackConfig s k) :
    bitStackStoredBits (bitStackStep P x) ≤ bitStackStoredBits x + 1 := by
  cases hi : P x.pc with
  | halt => simp [bitStackStep,hi]
  | push i b next =>
    have h := stored_update x next i (b::x.tapes i)
    simp only [List.length_cons] at h
    simp only [bitStackStep,hi]
    omega
  | pop i empty zero one =>
    cases ht : x.tapes i with
    | nil => simp [bitStackStep,hi,ht,bitStackStoredBits]
    | cons b bs =>
      have h := stored_update x (if b then one else zero) i bs
      rw [ht,List.length_cons] at h
      simp only [bitStackStep,hi,ht]
      omega

theorem run_stored {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (x : BitStackConfig s k) (n : ℕ) :
    bitStackStoredBits (bitStackRun P n x) ≤ bitStackStoredBits x + n := by
  induction n with
  | zero => simp [bitStackRun]
  | succ n ih =>
    have h := step_stored P (bitStackRun P n x)
    have h' := Nat.add_le_add_right ih 1
    simpa only [bitStackRun,Function.iterate_succ_apply',Nat.add_assoc] using h.trans h'

theorem step_empty {s k : ℕ} (P : Fin s → BitStackInstruction s k) (i : Fin k)
    (hP : ∀ pc j b next, P pc = .push j b next → j ≠ i)
    (x : BitStackConfig s k) (hx : x.tapes i = []) :
    (bitStackStep P x).tapes i = [] := by
  cases hi : P x.pc with
  | halt => simpa [bitStackStep,hi] using hx
  | push j b next =>
    have hj := hP x.pc j b next hi
    simp [bitStackStep,hi,Function.update_of_ne,Ne.symm hj,hx]
  | pop j empty zero one =>
    by_cases hj : i=j
    · subst j; simp [bitStackStep,hi,hx]
    · cases ht : x.tapes j <;> simp [bitStackStep,hi,ht,Function.update_of_ne,hj,hx]

theorem fresh_and_space : FreshAndSpace := by
  intro S K R hR x hx steps
  constructor
  · induction steps with
    | zero => simpa only [bitStackRun,Function.iterate_zero_apply] using hx
    | succ steps ih =>
      rw [run_succ']
      exact step_empty R (Fin.last K) hR _ ih
  · exact run_stored R x steps

/-- G60: finite compilation, real fragment arrival, paid continuation,
consuming branches, and primitive prefix invariants. -/
theorem binary_stack_assembly_execution : AssemblyContract :=
  ⟨compiler_fragments,fragment_exit,paid_fragment_jump,actual_branch_step,fresh_and_space⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
