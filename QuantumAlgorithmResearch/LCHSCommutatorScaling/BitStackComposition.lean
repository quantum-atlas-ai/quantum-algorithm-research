import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompositionModel
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-! Actual instruction-by-instruction port simulation and sequential assembly.
The transfer uses the explicitly empty last stack and costs one transition.
Left-hand budgets may include arbitrarily many absorbed halt steps. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
open scoped BigOperators Classical

@[simp] private theorem framed_at {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (i : Fin k) :
    framedTapes e v f (e i) = v i := e.injective.extend_apply v f i

private theorem framed_off {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (j : Fin h)
    (hj : ¬ ∃ i, e i = j) : framedTapes e v f j = f j :=
  Function.extend_apply' v f j hj

private theorem framed_update {k h : ℕ} (e : Fin k ↪ Fin h)
    (v : Fin k → List Bool) (f : Fin h → List Bool) (i : Fin k) (bs : List Bool) :
    framedTapes e (Function.update v i bs) f =
      Function.update (framedTapes e v f) (e i) bs := by
  funext j
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a,rfl⟩ := hj
    by_cases ha : a = i
    · subst a; simp
    · have he : e a ≠ e i := fun h => ha (e.injective h)
      simp [Function.update_of_ne, ha, he]
  · have he : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    rw [framed_off e _ f j hj, Function.update_of_ne he, framed_off e v f j hj]

private theorem framed_restrict {k h : ℕ} (e : Fin k ↪ Fin h)
    (f : Fin h → List Bool) : framedTapes e (fun i => f (e i)) f = f := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj; simp
  · exact framed_off e _ f j hj

private theorem run_succ {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (n+1) x = bitStackRun P n (bitStackStep P x) := rfl

private theorem run_add {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (m n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (m+n) x = bitStackRun P m (bitStackRun P n x) :=
  Function.iterate_add_apply _ _ _ _

private theorem run_halt {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (x : BitStackConfig s k) (hx : P x.pc = .halt) (n : ℕ) :
    bitStackRun P n x = x :=
  Function.iterate_fixed (by simp [bitStackStep,hx]) n

private theorem mapped_step {s t k h : ℕ} (pc : Fin s → Fin t) (e : Fin k ↪ Fin h)
    (P : Fin s → BitStackInstruction s k) (R : Fin t → BitStackInstruction t h)
    (x : BitStackConfig s k) (f : Fin h → List Bool)
    (hx : R (pc x.pc) = mapInstruction pc e (P x.pc)) :
    bitStackStep R ⟨pc x.pc, framedTapes e x.tapes f⟩ =
      ⟨pc (bitStackStep P x).pc, framedTapes e (bitStackStep P x).tapes f⟩ := by
  cases hi : P x.pc with
  | halt => simp [bitStackStep,hx,hi,mapInstruction]
  | push i b next => simp [bitStackStep,hx,hi,mapInstruction,framed_update]
  | pop i empty zero one =>
    cases ht : x.tapes i with
    | nil => simp [bitStackStep,hx,hi,mapInstruction,ht]
    | cons b bs =>
      cases b <;> simp [bitStackStep,hx,hi,mapInstruction,ht,framed_update]

private theorem mapped_run {s t k h : ℕ} (pc : Fin s → Fin t) (e : Fin k ↪ Fin h)
    (P : Fin s → BitStackInstruction s k) (R : Fin t → BitStackInstruction t h)
    (hP : ∀ i, R (pc i) = mapInstruction pc e (P i))
    (x : BitStackConfig s k) (f : Fin h → List Bool) (n : ℕ) :
    bitStackRun R n ⟨pc x.pc, framedTapes e x.tapes f⟩ =
      ⟨pc (bitStackRun P n x).pc, framedTapes e (bitStackRun P n x).tapes f⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run_succ, mapped_step pc e P R x f (hP x.pc), ih, run_succ]

theorem port_simulation : PortSimulation := by
  intro s t k h pc port P R hP x frame steps
  exact mapped_run pc port P R hP x frame steps

private def upPorts {k K : ℕ} (e : Fin k ↪ Fin K) : Fin k ↪ Fin (K+1) :=
  ⟨fun i => (e i).castSucc, (Fin.castSucc_injective K).comp e.injective⟩

private theorem framed_snoc {k K : ℕ} (e : Fin k ↪ Fin K)
    (v : Fin k → List Bool) (f : Fin K → List Bool) :
    framedTapes (upPorts e) v (Fin.snoc f []) = Fin.snoc (framedTapes e v f) [] := by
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

private theorem seq_right_run {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp) (Q : Fin q → BitStackInstruction q kq)
    (ep : Fin kp ↪ Fin K) (eq : Fin kq ↪ Fin K) (q₀ : Fin q)
    (x : BitStackConfig q kq) (f : Fin K → List Bool) (n : ℕ) :
    bitStackRun (seqProgram P Q ep eq q₀) n
      ⟨Fin.natAdd p x.pc, Fin.snoc (framedTapes eq x.tapes f) []⟩ =
      ⟨Fin.natAdd p (bitStackRun Q n x).pc,
        Fin.snoc (framedTapes eq (bitStackRun Q n x).tapes f) []⟩ := by
  have h := mapped_run (Fin.natAdd p) (upPorts eq) Q (seqProgram P Q ep eq q₀)
    (fun i => by simp [seqProgram,mapInstruction,upPorts]) x (Fin.snoc f []) n
  simpa only [framed_snoc] using h

private theorem seq_left_step {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp) (Q : Fin q → BitStackInstruction q kq)
    (ep : Fin kp ↪ Fin K) (eq : Fin kq ↪ Fin K) (q₀ : Fin q)
    (x : BitStackConfig p kp) (f : Fin K → List Bool) (hx : P x.pc ≠ .halt) :
    bitStackStep (seqProgram P Q ep eq q₀)
      ⟨Fin.castAdd q x.pc, Fin.snoc (framedTapes ep x.tapes f) []⟩ =
      ⟨Fin.castAdd q (bitStackStep P x).pc,
        Fin.snoc (framedTapes ep (bitStackStep P x).tapes f) []⟩ := by
  have hi : (seqProgram P Q ep eq q₀) (Fin.castAdd q x.pc) =
      mapInstruction (Fin.castAdd q) (upPorts ep) (P x.pc) := by
    cases h : P x.pc <;> simp_all [seqProgram,mapInstruction,upPorts]
  have h := mapped_step (Fin.castAdd q) (upPorts ep) P (seqProgram P Q ep eq q₀)
    x (Fin.snoc f []) hi
  simpa only [framed_snoc] using h

private theorem seq_transfer {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp) (Q : Fin q → BitStackInstruction q kq)
    (ep : Fin kp ↪ Fin K) (eq : Fin kq ↪ Fin K) (q₀ : Fin q)
    (x : BitStackConfig p kp) (f : Fin K → List Bool) (m : ℕ)
    (hm : P (bitStackRun P m x).pc = .halt) :
    ∃ t ≤ m, bitStackRun (seqProgram P Q ep eq q₀) (t+1)
      ⟨Fin.castAdd q x.pc, Fin.snoc (framedTapes ep x.tapes f) []⟩ =
      ⟨Fin.natAdd p q₀, Fin.snoc (framedTapes ep (bitStackRun P m x).tapes f) []⟩ := by
  induction m generalizing x with
  | zero =>
    change P x.pc = .halt at hm
    refine ⟨0,le_rfl,?_⟩
    simp [bitStackRun,bitStackStep,seqProgram,hm]
  | succ m ih =>
    by_cases hx : P x.pc = .halt
    · refine ⟨0,by omega,?_⟩
      rw [run_halt P x hx]
      simp [bitStackRun,bitStackStep,seqProgram,hx]
    · rw [run_succ] at hm
      obtain ⟨t,ht,he⟩ := ih (bitStackStep P x) hm
      refine ⟨t+1,by omega,?_⟩
      rw [run_succ, seq_left_step P Q ep eq q₀ x f hx, he, run_succ]

private theorem stored_update {s k : ℕ} (x : BitStackConfig s k) (pc : Fin s)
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

private theorem step_stored {s k : ℕ} (P : Fin s → BitStackInstruction s k)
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

private theorem run_stored {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (x : BitStackConfig s k) (n : ℕ) :
    bitStackStoredBits (bitStackRun P n x) ≤ bitStackStoredBits x + n := by
  induction n with
  | zero => simp [bitStackRun]
  | succ n ih =>
    have h := step_stored P (bitStackRun P n x)
    have h' := Nat.add_le_add_right ih 1
    simpa only [bitStackRun,Function.iterate_succ_apply',Nat.add_assoc] using h.trans h'

private theorem step_empty {s k : ℕ} (P : Fin s → BitStackInstruction s k) (i : Fin k)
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

private theorem seq_no_push_fresh {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp) (Q : Fin q → BitStackInstruction q kq)
    (ep : Fin kp ↪ Fin K) (eq : Fin kq ↪ Fin K) (q₀ : Fin q) :
    ∀ pc j b next, seqProgram P Q ep eq q₀ pc = .push j b next → j ≠ Fin.last K := by
  intro pc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · cases hi : P i <;>
      simp [seqProgram,hi,mapInstruction,BitStackInstruction.push.injEq,Fin.castSucc_ne_last]
  · cases hi : Q i <;>
      simp [seqProgram,hi,mapInstruction,BitStackInstruction.push.injEq,Fin.castSucc_ne_last]

private theorem seq_fresh {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp) (Q : Fin q → BitStackInstruction q kq)
    (ep : Fin kp ↪ Fin K) (eq : Fin kq ↪ Fin K) (p₀ : Fin p) (q₀ : Fin q)
    (f : Fin K → List Bool) (n : ℕ) :
    (bitStackRun (seqProgram P Q ep eq q₀) n (seqInput (q:=q) p₀ f)).tapes (Fin.last K) = [] := by
  induction n with
  | zero => simp [bitStackRun,seqInput]
  | succ n ih =>
    simpa only [bitStackRun,Function.iterate_succ_apply'] using
      step_empty (seqProgram P Q ep eq q₀) (Fin.last K)
        (seq_no_push_fresh P Q ep eq q₀) _ ih

theorem sequential_execution : SequentialExecution := by
  intro p q kp kq K P Q ep eq p₀ q₀ frame m n
  dsimp only
  let x : BitStackConfig p kp := ⟨p₀,fun i => frame (ep i)⟩
  let left := bitStackRun P m x
  let middle := framedTapes ep left.tapes frame
  let y : BitStackConfig q kq := ⟨q₀,fun i => middle (eq i)⟩
  let right := bitStackRun Q n y
  let final : BitStackConfig (p+q) (K+1) :=
    ⟨Fin.natAdd p right.pc,Fin.snoc (framedTapes eq right.tapes middle) []⟩
  let program := seqProgram P Q ep eq q₀
  let input := seqInput (q:=q) p₀ frame
  intro hP hQ
  obtain ⟨t,ht,htransfer⟩ := seq_transfer P Q ep eq q₀ x frame m hP
  have htrans : bitStackRun program (t+1) input =
      (⟨Fin.natAdd p q₀,Fin.snoc middle []⟩ : BitStackConfig (p+q) (K+1)) := by
    simpa only [program,input,seqInput,middle,left,x,framed_restrict] using htransfer
  have hright : bitStackRun program n
      (⟨Fin.natAdd p q₀,Fin.snoc middle []⟩ : BitStackConfig (p+q) (K+1)) = final := by
    simpa only [program,final,right,y,framed_restrict] using seq_right_run P Q ep eq q₀ y middle n
  have hhalt : program final.pc = .halt := by
    change seqProgram P Q ep eq q₀ (Fin.natAdd p right.pc) = .halt
    change Q right.pc = .halt at hQ
    simp only [seqProgram,Fin.addCases_right,hQ,mapInstruction]
  have hrun : bitStackRun program (m+1+n) input = final := by
    have he : m+1+n = (m-t) + n + (t+1) := by omega
    rw [he,run_add,htrans,run_add,hright,run_halt program final hhalt]
  refine ⟨hrun,hhalt,?_,?_,?_⟩
  · intro extra
    rw [Nat.add_comm (m+1+n) extra,run_add,hrun,run_halt program final hhalt]
  · intro j; exact seq_fresh P Q ep eq p₀ q₀ frame j
  · intro j hj; exact run_stored program input j

private theorem copy_frame (xs ys : List Bool) :
    framedTapes copyPorts (![xs,xs,[]] : Fin 3 → List Bool)
      (![xs,[],[],ys,[]] : Fin 5 → List Bool) = ![xs,xs,[],ys,[]] := by
  funext j; fin_cases j
  all_goals first
    | exact framed_at copyPorts _ _ 0
    | exact framed_at copyPorts _ _ 1
    | exact framed_at copyPorts _ _ 2
    | (apply framed_off; decide)

private theorem compare_frame (xs ys : List Bool) :
    framedTapes comparePorts
      (![[],[],[decide (binaryLSBValue xs ≤ binaryLSBValue ys)]] : Fin 3 → List Bool)
      (![xs,xs,[],ys,[]] : Fin 5 → List Bool) =
      ![xs,[],[],[],[decide (binaryLSBValue xs ≤ binaryLSBValue ys)]] := by
  funext j; fin_cases j
  all_goals first
    | exact framed_at comparePorts _ _ 0
    | exact framed_at comparePorts _ _ 1
    | exact framed_at comparePorts _ _ 2
    | (apply framed_off; decide)

theorem copy_then_compare_execution : CopyThenCompareExecution := by
  intro xs ys
  dsimp only
  let m := 5*xs.length+2
  let n := 2*max xs.length ys.length+3
  let frame : Fin 5 → List Bool := ![xs,[],[],ys,[]]
  have hx : (⟨(0 : Fin 9),fun i => frame (copyPorts i)⟩ : BitStackConfig 9 3) =
      binaryCopyInput xs := by
    congr 1
    funext i; fin_cases i <;> rfl
  have hl : bitStackRun binaryCopyProgram m ⟨0,fun i => frame (copyPorts i)⟩ =
      binaryCopyOutput xs := by rw [hx]; exact (binary_stack_copy_execution xs).1
  have hmid : framedTapes copyPorts
      (bitStackRun binaryCopyProgram m ⟨0,fun i => frame (copyPorts i)⟩).tapes frame =
      ![xs,xs,[],ys,[]] := by rw [hl]; exact copy_frame xs ys
  have hy : (⟨(0 : Fin 15),fun i => (![xs,xs,[],ys,[]] : Fin 5 → List Bool)
      (comparePorts i)⟩ : BitStackConfig 15 3) = binaryUnsignedLeInput xs ys := by
    congr 1
    funext i; fin_cases i <;> rfl
  have hr : bitStackRun binaryUnsignedLeProgram n
      ⟨0,fun i => (![xs,xs,[],ys,[]] : Fin 5 → List Bool) (comparePorts i)⟩ =
      binaryUnsignedLeOutput xs ys := by
    rw [hy]
    exact (binary_stack_comparison_execution.1.2 xs ys).1
  have hh := sequential_execution 9 15 3 3 5 binaryCopyProgram binaryUnsignedLeProgram
    copyPorts comparePorts 0 0 frame m n
  dsimp only at hh
  rw [hmid,hl,hr] at hh
  have hresult := hh rfl rfl
  have hin : seqInput (q:=15) (0 : Fin 9) frame = copyThenCompareInput xs ys := by
    unfold seqInput copyThenCompareInput
    congr 1
    funext i; fin_cases i <;> rfl
  have hout : (⟨Fin.natAdd 9 (binaryUnsignedLeOutput xs ys).pc,
      Fin.snoc (framedTapes comparePorts (binaryUnsignedLeOutput xs ys).tapes
        (![xs,xs,[],ys,[]] : Fin 5 → List Bool)) []⟩ : BitStackConfig 24 6) =
      copyThenCompareOutput xs ys := by
    rw [show (binaryUnsignedLeOutput xs ys).tapes =
      (![[],[],[decide (binaryLSBValue xs ≤ binaryLSBValue ys)]] : Fin 3 → List Bool) from rfl,
      compare_frame]
    congr 1
    funext i; fin_cases i <;> rfl
  have hbudget : m+1+n = 5*xs.length+2*max xs.length ys.length+6 := by dsimp [m,n]; omega
  rw [hin,hout,hbudget] at hresult
  refine ⟨hresult.1,hresult.2.1,hresult.2.2.1,hresult.2.2.2.1,?_⟩
  intro j hj
  have h := hresult.2.2.2.2 j hj
  have hsize : bitStackStoredBits (copyThenCompareInput xs ys) = xs.length+ys.length := by
    simp [bitStackStoredBits,copyThenCompareInput,Fin.sum_univ_succ]
  rw [hsize] at h
  change bitStackStoredBits (bitStackRun copyThenCompareProgram j
    (copyThenCompareInput xs ys)) ≤ xs.length+ys.length+j at h
  exact h.trans (Nat.add_le_add_left hj (xs.length+ys.length))

/-- G58: actual port simulation, paid sequential composition, and the concrete
preserving-copy/consuming-comparison program. -/
theorem binary_stack_composition_execution :
    PortSimulation ∧ SequentialExecution ∧ CopyThenCompareExecution :=
  ⟨port_simulation,sequential_execution,copy_then_compare_execution⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
