import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachineModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordPlan
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Scheduler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Resource consequences of actual finite stack executions. These lemmas
do not assume an execution certificate, predicted clock, or padded halt fuel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


section Generic
variable {K Λ σ : Type} [DecidableEq K]

/-- Every successful source transition contributes at least one to the
actual accumulated source clock, including a genuine halt transition. -/
theorem run_steps_le_clock (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n first=some last) :
    n≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first := by
  induction n generalizing first with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
    | some next =>
      have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      have hb := ih next ht
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock_step M n first next hs]
      rcases first with ⟨l,v,S⟩
      cases l with
      | none => simp only [TM2.step,reduceCtorEq] at hs
      | some l =>
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,Nat.add_zero]
        omega

/-- A run which still has a future successful transition has not halted.
This gives every earlier-active obligation from the same actual final run. -/
theorem run_earlier_active (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n first=some last) :
    ∀ j<n,∃ c,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M j first=some c ∧ c.l≠none := by
  induction n generalizing first with
  | zero => intro j hj; omega
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
    | some next =>
      have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      intro j hj
      cases j with
      | zero =>
        refine ⟨first,rfl,?_⟩
        intro hl
        rcases first with ⟨l,v,S⟩
        change l=none at hl
        subst l
        simp only [TM2.step,reduceCtorEq] at hs
      | succ j =>
        obtain ⟨c,hc,hl⟩ := ih next ht j (by omega)
        refine ⟨c,?_,hl⟩
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hc

/-- Stopping is not an absorbing source step: every larger fuel evaluates
to none after one additional attempted transition. -/
theorem run_after_stop (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n first=some last) (hl : last.l=none) :
    ∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (n+1+extra) first=none := by
  intro extra
  rw [Nat.add_assoc,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
  have hs : TM2.step M last=none := by
    rcases last with ⟨l,v,S⟩
    change l=none at hl
    subst l
    rfl
  simp only [show 1+extra=extra+1 by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none]

private theorem statement_length_cap
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → List Bool)
    (H : ℕ) (hS : ∀ k,(S k).length≤H) :
    ∀ k,((TM2.stepAux q v S).stk k).length≤H+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock q v S := by
  induction q generalizing v S H with
  | push k f q ih =>
    have hU : ∀ j,(Function.update S k (f v::S k) j).length≤H+1 := by
      intro j
      by_cases hj : j=k
      · subst j; simpa only [Function.update_self,List.length_cons] using Nat.add_le_add_right (hS k) 1
      · simpa only [Function.update_of_ne hj] using (hS j).trans (Nat.le_succ H)
    intro j
    have hb := ih v (Function.update S k (f v::S k)) (H+1) hU j
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | peek k f q ih =>
    simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock] using
      fun j => (ih (f v (S k).head?) S H hS j).trans (by omega)
  | pop k f q ih =>
    have hU : ∀ j,(Function.update S k (S k).tail j).length≤H := by
      intro j
      by_cases hj : j=k
      · subst j
        simp only [Function.update_self,List.length_tail]
        have hk := hS k
        omega
      · simpa only [Function.update_of_ne hj] using hS j
    intro j
    have hb := ih (f v (S k).head?) (Function.update S k (S k).tail) H hU j
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    omega
  | load f q ih => exact ih (f v) S H hS
  | branch p a b iha ihb =>
    cases hp : p v
    · simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hp,cond,Bool.false_eq_true,ite_false] using ihb v S H hS
    · simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hp,cond,ite_true] using iha v S H hS
  | goto f => simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero] using hS
  | halt => simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero] using hS

variable [Fintype K]

/-- Work storage in every actual prefix is bounded by the initial height
plus actual sweep time. This deliberately conservative bound needs no
separate hypothetical prefix-space certificate. -/
theorem max_height_le_initial_add_clock
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first≤
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first := by
  induction n generalizing first with
  | zero =>
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Nat.add_zero]
    exact le_rfl
  | succ n ih =>
    rcases first with ⟨l,v,S⟩
    cases l with
    | none =>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,Nat.add_zero]
      exact le_rfl
    | some l =>
      let next := TM2.stepAux (M l) v S
      have hS : ∀ k,(S k).length≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S := by
        intro k
        exact Finset.le_sup (f:=fun k => (S k).length) (Finset.mem_univ k)
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight next.stk≤
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (M l) v S := by
        apply Finset.sup_le
        intro k _
        exact statement_length_cap (M l) v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S) hS k
      have ht := ih next
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step]
      apply max_le
      · omega
      · change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n next≤
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S+(1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (M l) v S+
            Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n next)
        omega

end Generic
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

attribute [local irreducible] computedRawSchedule

private theorem flatMap_length_le {α β : Type} (f : α → List β)
    (xs : List α) (B : ℕ) (h : ∀ x∈xs,(f x).length≤B) :
    (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul,le_refl]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem toffoli_length (a b target : ℕ) : (toffoli a b target).length=15 := rfl

theorem andSteps_length (m : ℕ) : (andSteps m).length=15*(m-1) := by
  have hstage : ∀ i,(andStage m i).length=15 := by
    intro i
    by_cases hi : i=0 <;> simp [andStage,hi,toffoli]
  have hall : ∀ xs : List ℕ,(xs.flatMap (andStage m)).length=15*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,hstage,ih,List.length_cons]
      omega
  simpa only [andSteps,List.length_range] using hall (List.range (m-1))

theorem sourceFlips_length_le {n : ℕ} (i₀ : Reg n) : (sourceFlips i₀).length≤n := by
  have h := flatMap_length_le
    (fun i : Fin n => if i₀ i then [Opcode.x (2+i.val)] else [])
    (List.ofFn (fun i : Fin n => i)) 1 (by
      intro i _
      split <;> simp)
  simpa only [sourceFlips,List.length_ofFn,Nat.mul_one] using h

theorem zeroReflectionSteps_length_le (n : ℕ) :
    (zeroReflectionSteps (2+n)).length≤32*n+38 := by
  rw [zeroReflectionSteps,if_neg (by omega),if_neg (by omega)]
  simp only [List.length_append,List.length_map,List.length_range,adjoint,
    List.length_reverse,andSteps_length,List.length_cons,List.length_nil]
  omega

/-- The emitted source block counts every elementary Toffoli position. -/
theorem source_length_le {n : ℕ} (i₀ : Reg n) : (source i₀).length≤34*n+72 := by
  have hf := sourceFlips_length_le i₀
  have hz := zeroReflectionSteps_length_le n
  simp only [source,List.length_reverse,List.length_append]
  omega

private theorem bounds_legal_append (n : ℕ) (xs ys : List Opcode) :
    Legal n (xs++ys) ↔ Legal n xs ∧ Legal n ys := by
  simp [Legal,List.mem_append,or_imp,forall_and]

private theorem bounds_legal_reverse (n : ℕ) (xs : List Opcode)
    (h : Legal n xs) : Legal n xs.reverse := by
  intro op hop
  exact h op (List.mem_reverse.mp hop)

private theorem bounds_legal_adjoint (n : ℕ) (xs : List Opcode)
    (h : Legal n xs) : Legal n (adjoint xs) := by
  intro op hop
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hop
  have hh := h a (List.mem_reverse.mp ha)
  cases a <;> exact hh

private theorem toffoli_legal (n a b target : ℕ)
    (ha : a<2*n+3) (hb : b<2*n+3) (ht : target<2*n+3)
    (hab : a≠b) (hat : a≠target) (hbt : b≠target) :
    Legal n (toffoli a b target) := by
  simp [Legal,toffoli,Opcode.Legal,ha,hb,ht,hab,hat,hbt]

private theorem source_flips_legal {n : ℕ} (i₀ : Reg n) : Legal n (sourceFlips i₀) := by
  intro op hop
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hop
  by_cases hx : i₀ i=true
  · simp only [hx,ite_true,List.mem_singleton] at hi
    subst op
    change 2+i.val<2*n+3
    have hn := i.isLt
    omega
  · simp [hx] at hi

private theorem and_steps_legal (n : ℕ) : Legal n (andSteps (2+n)) := by
  intro op hop
  obtain ⟨i,hi,hgate⟩ := List.mem_flatMap.mp hop
  have hi' := List.mem_range.mp hi
  have hstage : Legal n (andStage (2+n) i) := by
    by_cases hz : i=0
    · rw [andStage,if_pos hz]
      apply toffoli_legal <;> omega
    · rw [andStage,if_neg hz]
      apply toffoli_legal <;> omega
  exact hstage op hgate

private theorem zero_reflection_legal (n : ℕ) : Legal n (zeroReflectionSteps (2+n)) := by
  have hx : Legal n ((List.range (2+n)).map Opcode.x) := by
    intro op hop
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hop
    have hh := List.mem_range.mp hi
    change i<2*n+3
    omega
  have hand := and_steps_legal n
  have hadj := bounds_legal_adjoint n (andSteps (2+n)) hand
  have hz : Legal n [Opcode.rzPi (2*(2+n)-2)] := by
    simp only [Legal,List.mem_singleton,forall_eq,Opcode.Legal]
    omega
  have hfix : Legal n [Opcode.x (2+n),Opcode.rzPi (2+n),Opcode.x (2+n)] := by
    have hwire : 2+n<2*n+3 := by omega
    simp [Legal,Opcode.Legal,hwire]
  rw [zeroReflectionSteps,if_neg (by omega),if_neg (by omega)]
  simp only [bounds_legal_append]
  tauto

/-- Every source instruction is a genuine legal one- or two-wire native
gate, including the n=0 case with its one clean reflection work wire. -/
theorem source_legal {n : ℕ} (i₀ : Reg n) : Legal n (source i₀) := by
  have hf := source_flips_legal i₀
  have hz := zero_reflection_legal n
  apply bounds_legal_reverse
  simp only [bounds_legal_append]
  tauto

theorem bits_length_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem tape_length_le_stored {states stackCount : ℕ}
    (x : BitStackConfig states stackCount) (i : Fin stackCount) :
    (x.tapes i).length≤bitStackStoredBits x := by
  exact Finset.single_le_sum (f:=fun j : Fin stackCount => (x.tapes j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- All original numerical tapes, not just selected rational values, have
uniform width as a consequence of the actual G106 run and its prefix bound. -/
theorem numeric_tape_widths : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∀ i : Fin 191,(numericTapes A Ω T E Z i).length≤C*W^5 := by
  obtain ⟨Cs,_,hsource⟩ := RawSchedulePreparedWord.complete_prepared_source_execution
  refine ⟨Cs+12,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
  let W := L+r.frequencyBits+1
  have hs := hsource A Ω T E Z ha haw he he1 hz hz1
  dsimp only at hs
  have hf := hs.2.2.2.2 (Cs*W^5) le_rfl
  rw [hs.1] at hf
  change bitStackStoredBits (RawSchedulePreparedWord.final A Ω T E Z)≤
    2*L+10+Cs*W^5 at hf
  have hW : 1≤W := by dsimp only [W]; omega
  have hL : L≤W := by dsimp only [W]; omega
  have hw5 : W≤W^5 := Nat.le_pow (by decide)
  have hone : 1≤W^5 := Nat.one_le_pow 5 W hW
  intro i
  have hi : ((RawSchedulePreparedWord.final A Ω T E Z).tapes i).length≤
      bitStackStoredBits (RawSchedulePreparedWord.final A Ω T E Z) :=
    tape_length_le_stored _ i
  change ((RawSchedulePreparedWord.final A Ω T E Z).tapes i).length≤(Cs+12)*W^5
  nlinarith only [hi,hf,hL,hw5,hone]

/-- Normalizing the interpretation of a physical tape cannot enlarge its
binary payload. No canonical-input promise is needed for this width fact. -/
theorem payload_width (numeric : Fin 191 → Bits) (i : Fin 191) :
    (payload numeric i).bits.length≤(numeric i).length :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length (numeric i)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


section
variable {K Λ σ : Type} [DecidableEq K]

private theorem statement_nodes_cap
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → List Bool)
    (H : ℕ) (hS : ∀ k,(S k).length≤H) :
    ∀ k,((TM2.stepAux q v S).stk k).length≤H+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes q := by
  induction q generalizing v S H with
  | push k f q ih =>
    have hU : ∀ j,(Function.update S k (f v::S k) j).length≤H+1 := by
      intro j
      by_cases hj : j=k
      · subst j; simpa only [Function.update_self,List.length_cons] using Nat.add_le_add_right (hS k) 1
      · simpa only [Function.update_of_ne hj] using (hS j).trans (Nat.le_succ H)
    intro j
    have hb := ih v (Function.update S k (f v::S k)) (H+1) hU j
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes]
    omega
  | peek k f q ih =>
    intro j
    have hb := ih (f v (S k).head?) S H hS j
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes]
    omega
  | pop k f q ih =>
    have hU : ∀ j,(Function.update S k (S k).tail j).length≤H := by
      intro j
      by_cases hj : j=k
      · subst j
        simp only [Function.update_self,List.length_tail]
        have hk := hS k
        omega
      · simpa only [Function.update_of_ne hj] using hS j
    intro j
    have hb := ih (f v (S k).head?) (Function.update S k (S k).tail) H hU j
    simp only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes]
    omega
  | load f q ih => exact ih (f v) S H hS
  | branch p a b iha ihb =>
    intro k
    cases hp : p v
    · have hh := ihb v S H hS k
      simp only [TM2.stepAux,hp,cond_false,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes]
      omega
    · have hh := iha v S H hS k
      simp only [TM2.stepAux,hp,cond_true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes]
      omega
  | goto f => simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes,Nat.add_zero] using hS
  | halt => simpa only [TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes,Nat.add_zero] using hS

theorem total_clock_le_ticks_mul_max
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first≤n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n first := by
  induction n generalizing first with
  | zero => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock]
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]
    | some next =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock_step M n first next hs]
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]
      have ht := (ih next).trans (Nat.mul_le_mul_left n (Nat.le_max_right
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 first) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n next)))
      have hl := Nat.le_max_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 first) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n next)
      nlinarith

variable [Fintype K] [Fintype Λ]

theorem fixed_program_height_le
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first≤
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n := by
  induction n generalizing first with
  | zero => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,Nat.mul_zero,Nat.add_zero,le_refl]
  | succ n ih =>
    rcases first with ⟨l,v,S⟩
    cases l with
    | none =>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,TM2.step]
      exact Nat.le_add_right _ _
    | some l =>
      let next := TM2.stepAux (M l) v S
      have hS : ∀ k,(S k).length≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S := by
        intro k
        exact Finset.le_sup (f:=fun k => (S k).length) (Finset.mem_univ k)
      have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight next.stk≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (M l) := by
        apply Finset.sup_le
        intro k _
        exact statement_nodes_cap (M l) v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S) hS k
      have hnodes : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (M l)≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M :=
        Finset.le_sup (f:=fun l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (M l)) (Finset.mem_univ l)
      have ht := ih next
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,TM2.step,Nat.mul_succ]
      apply max_le
      · omega
      · change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n next≤_
        omega

/-- Tick bounds for a fixed finite table yield real accumulated sweep
costs. A desired clock bound is not a premise of this theorem. -/
theorem fixed_program_clock_le
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first≤
      n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1) := by
  have hm := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.maxClock_height M n first
  have hh := fixed_program_height_le M n first
  have hc := total_clock_le_ticks_mul_max M n first
  calc
    _≤n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n first := hc
    _≤n*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first+1)) :=
      Nat.mul_le_mul_left n hm
    _≤n*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1)) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ (by omega))
    _=n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1) :=
      (Nat.mul_assoc _ _ _).symm

end
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord


private theorem natBits_linear (x : ℕ) : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits x).length≤2*x+1 := by
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le x)) 1

private theorem natBits_payload (numeric : Fin 191 → Bits) (i : Fin 191)
    (B : ℕ) (h : (numeric i).length≤B) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (payload numeric i)).length≤2*B+1 := by
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((payload_width numeric i).trans h)) 1

theorem rotation_encoded_length_le (numeric : Fin 191 → Bits) (B : ℕ)
    (hB : ∀ i,(numeric i).length≤B) (j : Fin 2) (inv : Bool) :
    (encodeOpcode (rotationFrom numeric j inv)).length≤6*B+32 := by
  have hc := natBits_payload numeric (if j=0 then 89 else 100) B (hB _)
  have hs := natBits_payload numeric (if j=0 then 90 else 101) B (hB _)
  have hd := natBits_payload numeric (if j=0 then 91 else 102) B (hB _)
  have ht := natBits_linear 7
  have hj := natBits_linear j.val
  have hb := natBits_linear (if inv then 1 else 0)
  have hj' := j.isLt
  have hb' : (if inv then 1 else 0 : ℕ)≤1 := by cases inv <;> decide
  simp only [encodeOpcode,rotationFrom,Opcode.fields,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Nat.add_zero]
  omega

theorem phase_encoded_length_le (a b c : Fin 4) (inv : Bool) :
    (encodeOpcode (.phase a b c inv)).length≤64 := by
  have ht := natBits_linear 9
  have ha := natBits_linear a.val
  have hb := natBits_linear b.val
  have hc := natBits_linear c.val
  have hi := natBits_linear (if inv then 1 else 0)
  have ha' := a.isLt
  have hb' := b.isLt
  have hc' := c.isLt
  have hi' : (if inv then 1 else 0 : ℕ)≤1 := by cases inv <;> decide
  simp only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Nat.add_zero]
  omega

theorem pauli_encoded_length_le (n : ℕ) (j : Fin 2) (wire : ℕ) (axis : Fin 4)
    (hwire : wire≤2*n+3) :
    (encodeOpcode (.pauli j wire axis)).length≤32+2*(2*n+3).bits.length := by
  have ht := natBits_linear 8
  have hj := natBits_linear j.val
  have ha := natBits_linear axis.val
  have hw : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits wire).length≤2*(2*n+3).bits.length+1 := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bits_length_mono hwire)) 1
  have hj' := j.isLt
  have ha' := axis.isLt
  simp only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Nat.add_zero]
  omega

private theorem foldl_add_constant {α : Type} (xs : List α) (a b : ℕ) :
    xs.foldl (fun total _ => total+b) a=a+xs.length*b := by
  induction xs generalizing a with
  | nil => simp only [List.foldl_nil,List.length_nil,Nat.zero_mul,Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The fixed scheduler work is output-linear plus thirteen paid loop jobs
per amplification round. The repeat bound is the actual binary round input. -/
theorem fixedPlan_work_buffers (header W Wadj src mark forward backward : Bits)
    (rounds k : ℕ) (counters : List ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.work [header,W,Wadj,src,mark,forward,backward,rounds.bits] k counters fixedPlan=
      header.length+W.length+forward.length+
        rounds*(W.length+forward.length+src.length+backward.length+Wadj.length+mark.length+13)+12 := by
  dsimp only [fixedPlan,appendCopies,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.work,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.value]
  simp only [List.getD_cons_zero,List.getD_cons_succ]
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
  rw [foldl_add_constant]
  simp only [List.length_range,Nat.zero_add,List.length_nil,
    show (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0).length=1 from rfl]
  ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

def Elementary : Opcode → Prop
  | .h _ | .x _ | .t _ | .tdg _ | .rzPi _ | .cx _ _ => True
  | _ => False

theorem source_elementary {n : ℕ} (i₀ : Reg n) : ∀ op∈source i₀,Elementary op := by
  have happ {xs ys : List Opcode}
      (hx : ∀ op∈xs,Elementary op) (hy : ∀ op∈ys,Elementary op) :
      ∀ op∈xs++ys,Elementary op := by
    intro op hop
    exact (List.mem_append.mp hop).elim (hx op) (hy op)
  have htoff : ∀ a b target,∀ op∈toffoli a b target,Elementary op := by
    intro a b target
    simp [toffoli,Elementary]
  have hand : ∀ op∈andSteps (2+n),Elementary op := by
    intro op hop
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hop
    by_cases hz : i=0
    · exact htoff 0 1 (2+n) op (by simpa only [andStage,if_pos hz] using hi)
    · exact htoff (i+1) (2+n+i-1) (2+n+i) op (by simpa only [andStage,if_neg hz] using hi)
  have hadj : ∀ op∈adjoint (andSteps (2+n)),Elementary op := by
    intro op hop
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hop
    have hh := hand a (List.mem_reverse.mp ha)
    cases a <;> exact hh
  have hx : ∀ op∈(List.range (2+n)).map Opcode.x,Elementary op := by
    intro op hop
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hop
    trivial
  have hzero : ∀ op∈zeroReflectionSteps (2+n),Elementary op := by
    intro op hop
    rw [zeroReflectionSteps,if_neg (by omega),if_neg (by omega)] at hop
    have hall : ∀ a∈(List.range (2+n)).map Opcode.x ++ andSteps (2+n) ++
        [Opcode.rzPi (2*(2+n)-2)] ++ adjoint (andSteps (2+n)) ++
        (List.range (2+n)).map Opcode.x ++
        [Opcode.x (2+n),Opcode.rzPi (2+n),Opcode.x (2+n)],Elementary a := by
      apply happ
      · apply happ
        · apply happ
          · apply happ
            · exact happ hx hand
            · simp [Elementary]
          · exact hadj
        · exact hx
      · simp [Elementary]
    exact hall op hop
  have hflips : ∀ op∈sourceFlips i₀,Elementary op := by
    intro op hop
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hop
    by_cases hx : i₀ i=true
    · simp only [hx,ite_true,List.mem_singleton] at hi
      subst op
      trivial
    · simp [hx] at hi
  intro op hop
  have hh : op∈sourceFlips i₀ ++ zeroReflectionSteps (2+n) ++ sourceFlips i₀ :=
    List.mem_reverse.mp hop
  exact happ (happ hflips hzero) hflips op hh

private theorem small_tag_field (n tag wire : ℕ) (htag : tag≤6)
    (hwire : wire≤2*n+3) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits wire).length≤20*(1+(2*n+3).bits.length) := by
  have ht : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits tag).length≤2*tag+1 := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le tag)) 1
  have hw : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits wire).length≤2*(2*n+3).bits.length+1 := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bits_length_mono hwire)) 1
  rw [List.length_append]
  omega

theorem elementary_encoded_length_le (n : ℕ) (op : Opcode)
    (he : Elementary op) (hl : op.Legal n) :
    (encodeOpcode op).length≤20*(1+(2*n+3).bits.length) := by
  cases op with
  | h w =>
    simpa only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      small_tag_field n 1 w (by decide) (by exact Nat.le_of_lt hl)
  | x w =>
    simpa only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      small_tag_field n 2 w (by decide) (by exact Nat.le_of_lt hl)
  | t w =>
    simpa only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      small_tag_field n 3 w (by decide) (by exact Nat.le_of_lt hl)
  | tdg w =>
    simpa only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      small_tag_field n 4 w (by decide) (by exact Nat.le_of_lt hl)
  | rzPi w =>
    simpa only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      small_tag_field n 5 w (by decide) (by exact Nat.le_of_lt hl)
  | cx c target =>
    have hc := bits_length_mono (Nat.le_of_lt hl.1)
    have ht := bits_length_mono (Nat.le_of_lt hl.2.1)
    have htag : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 6).length=7 := rfl
    simp only [encodeOpcode,Opcode.fields,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,htag,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    omega
  | rotation _ _ _ _ _ | pauli _ _ _ | phase _ _ _ _ | mark | forward | backward =>
    cases he

theorem source_encoded_length_le {n : ℕ} (i₀ : Reg n) :
    (encodeBlock (source i₀)).length≤1440*(n+1)*(1+(2*n+3).bits.length) := by
  have hlist : ∀ xs : List Opcode,
      (∀ op∈xs,Elementary op ∧ op.Legal n) →
      (encodeBlock xs).length≤xs.length*(20*(1+(2*n+3).bits.length)) := by
    intro xs
    induction xs with
    | nil => intro _; simp [encodeBlock]
    | cons op xs ih =>
      intro hh
      have hfirst := hh op (by simp)
      have ht := ih (fun a ha => hh a (by simp only [List.mem_cons]; exact Or.inr ha))
      change (xs.flatMap encodeOpcode).length≤_ at ht
      have ho := elementary_encoded_length_le n op hfirst.1 hfirst.2
      simp only [encodeBlock,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hlen := hlist (source i₀) (fun op hop =>
    ⟨source_elementary i₀ op hop,source_legal i₀ op hop⟩)
  have hs := source_length_le i₀
  calc
    _≤(source i₀).length*(20*(1+(2*n+3).bits.length)) := hlen
    _≤(34*n+72)*(20*(1+(2*n+3).bits.length)) := Nat.mul_le_mul_right _ hs
    _≤1440*(n+1)*(1+(2*n+3).bits.length) := by
      have hcoef : (34*n+72)*20≤1440*(n+1) := by omega
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (1+(2*n+3).bits.length) hcoef

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

/-- All algebra is over abstract natural inputs, so polynomial normalization
does not unfold the original numerical schedule. -/
theorem width_product_le (K U n a B : ℕ) (hB : B≤K*U) :
    (B+n+1)*(1+a)≤(K+1)*((n+U+1)*(1+a)) := by
  have hbase : B+n+1≤(K+1)*(n+U+1) := by nlinarith
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (1+a) hbase

theorem budget_algebra (I U n a rounds : ℕ) :
    let M := (n+U+1)*(1+a)
    let H := 1+I+U+(rounds+1)*M
    1≤H ∧ I≤H ∧ U≤H ∧ n≤M ∧ 1≤M ∧ rounds≤H ∧
      M≤H ∧ rounds*M≤H ∧ (rounds+1)*M≤H := by
  dsimp only
  have hM : 1≤(n+U+1)*(1+a) := by nlinarith
  have hn : n≤(n+U+1)*(1+a) := by nlinarith
  have hr : rounds≤rounds*((n+U+1)*(1+a)) :=
    by simpa only [Nat.mul_one] using Nat.mul_le_mul_left rounds hM
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · exact hn
  constructor
  · exact hM
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · omega

theorem output_budget_algebra (I U n a rounds K B w wa src head : ℕ)
    (hB : B≤K*U)
    (hw : w≤256*(B+n+1)*(1+a)) (hwa : wa≤3*w)
    (hs : src≤1440*(n+1)*(1+a)) (hh : head≤2*n+1) :
    head+rounds*(w+9+src+9+wa+9)+w+9+1≤
      10000*(K+1)*(1+I+U+(rounds+1)*((n+U+1)*(1+a))) := by
  let M := (n+U+1)*(1+a)
  have hM : 1≤M := by dsimp only [M]; nlinarith
  have hn : n≤M := by dsimp only [M]; nlinarith
  have hprod := width_product_le K U n a B hB
  have hw' : w≤256*(K+1)*M := by
    have ht := Nat.mul_le_mul_left 256 hprod
    have hw'' : w≤256*((B+n+1)*(1+a)) := by
      simpa only [Nat.mul_assoc] using hw
    simpa only [M,Nat.mul_assoc] using hw''.trans ht
  have hwa' : wa≤768*(K+1)*M := by nlinarith only [hw',hwa]
  have hs' : src≤1440*M := by
    have ht : (n+1)*(1+a)≤M := by dsimp only [M]; nlinarith
    nlinarith only [hs,ht]
  have hhead : head≤3*M := by nlinarith only [hh,hn,hM]
  have hround : w+9+src+9+wa+9≤3000*(K+1)*M := by
    nlinarith only [hw',hwa',hs',hM,Nat.zero_le (K*M)]
  have hrepeat := Nat.mul_le_mul_left rounds hround
  have hfinal : head+w+10≤1000*(K+1)*M := by
    nlinarith only [hhead,hw',hM,Nat.zero_le (K*M)]
  have hcombined :
      head+rounds*(w+9+src+9+wa+9)+w+9+1≤
        10000*(K+1)*((rounds+1)*M) := by
    nlinarith only [hrepeat,hfinal,Nat.zero_le (rounds*((K+1)*M))]
  exact hcombined.trans (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))

theorem work_budget_algebra (I U n a rounds K B w wa src head : ℕ)
    (hB : B≤K*U)
    (hw : w≤256*(B+n+1)*(1+a)) (hwa : wa≤3*w)
    (hs : src≤1440*(n+1)*(1+a)) (hh : head≤2*n+1) :
    head+w+9+rounds*(w+9+src+9+wa+9+13)+12≤
      11000*(K+1)*(1+I+U+(rounds+1)*((n+U+1)*(1+a))) := by
  have ho := output_budget_algebra I U n a rounds K B w wa src head hB hw hwa hs hh
  have hr : rounds≤1+I+U+(rounds+1)*((n+U+1)*(1+a)) :=
    (budget_algebra I U n a rounds).2.2.2.2.2.1
  have hH : 1≤1+I+U+(rounds+1)*((n+U+1)*(1+a)) :=
    (budget_algebra I U n a rounds).1
  nlinarith only [ho,hr,hH,Nat.zero_le
    (K*(1+I+U+(rounds+1)*((n+U+1)*(1+a))))]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


section
variable {K Λ σ : Type} [Fintype K] [DecidableEq K] [Fintype Λ]

theorem fixed_program_cubic_height
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n H A D : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hn : n≤D*H^3) (hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤A*H^3) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first≤(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D)*H^3 := by
  have hh := fixed_program_height_le M n first
  have ht := Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M) hn
  nlinarith only [hh,ht,hfirst]

theorem fixed_program_cubic_clock
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n H A D : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hH : 1≤H) (hn : n≤D*H^3)
    (hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤A*H^3) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first≤
      (D*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1))*H^6 := by
  have hpow : 1≤H^3 := Nat.one_le_pow 3 H hH
  have ht := Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M) hn
  have hcap : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1≤
      (A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1)*H^3 := by
    nlinarith only [hfirst,ht,hpow]
  calc
    _≤n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1) :=
      fixed_program_clock_le M n first
    _≤(D*H^3)*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*((A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1)*H^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) hcap
    _=(D*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1))*H^6 := by ring

end
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

theorem encoded_adjoint_opcode_length_le (op : Opcode) :
    (encodeOpcode op.adjoint).length≤3*(encodeOpcode op).length := by
  cases op with
  | rotation j c s d inv =>
    cases inv <;>
      simp [Opcode.adjoint,encodeOpcode,Opcode.fields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] <;> omega
  | phase a b c inv =>
    cases inv <;>
      simp [Opcode.adjoint,encodeOpcode,Opcode.fields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] <;> omega
  | h w | x w | t w | tdg w | rzPi w | cx w target | pauli j w a |
      mark | forward | backward =>
    simp [Opcode.adjoint,encodeOpcode,Opcode.fields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] <;>
      norm_num only [show (Nat.bits 3).length=2 from rfl,
        show (Nat.bits 4).length=3 from rfl,
        show (Nat.bits 11).length=4 from rfl,
        show (Nat.bits 12).length=4 from rfl] <;> omega

theorem encoded_adjoint_length_le (ops : List Opcode) :
    (encodeBlock (adjoint ops)).length≤3*(encodeBlock ops).length := by
  induction ops with
  | nil => simp [adjoint,encodeBlock]
  | cons op ops ih =>
    have ho := encoded_adjoint_opcode_length_le op
    have he : encodeBlock (adjoint (op::ops))=
        encodeBlock (adjoint ops)++encodeOpcode op.adjoint := by
      simp [adjoint,encodeBlock]
    rw [he,List.length_append]
    rw [show encodeBlock (op::ops)=encodeOpcode op++encodeBlock ops from rfl,List.length_append]
    omega

private theorem encoded_block_length_le (ops : List Opcode) (B : ℕ)
    (h : ∀ op∈ops,(encodeOpcode op).length≤B) :
    (encodeBlock ops).length≤ops.length*B := by
  induction ops with
  | nil => simp [encodeBlock]
  | cons op ops ih =>
    have ho := h op (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem op ha))
    change (encodeOpcode op++encodeBlock ops).length≤(ops.length+1)*B
    rw [List.length_append,Nat.add_mul,Nat.one_mul]
    omega

theorem expectedW_encoded_length_le {n : ℕ} (numeric : Fin 191 → Bits)
    (p q : Fin n → Fin 4) (B : ℕ) (hB : ∀ i,(numeric i).length≤B) :
    (encodeBlock (expectedW numeric p q)).length≤
      256*(B+n+1)*(1+(2*n+3).bits.length) := by
  have hPauli (j : Fin 2) (axes : Fin n → Fin 4) :
      (encodeBlock ((List.ofFn (fun i : Fin n => Opcode.pauli j (2+i.val) (axes i))).reverse)).length≤
        n*(32+2*(2*n+3).bits.length) := by
    have hc := encoded_block_length_le
      ((List.ofFn (fun i : Fin n => Opcode.pauli j (2+i.val) (axes i))).reverse)
      (32+2*(2*n+3).bits.length) (by
        intro op hop
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hop)
        apply pauli_encoded_length_le
        have hi := i.isLt
        omega)
    simpa only [List.length_reverse,List.length_ofFn] using hc
  have hp := hPauli 0 p
  have hq := hPauli 1 q
  have h0t := rotation_encoded_length_le numeric B hB 0 true
  have h1t := rotation_encoded_length_le numeric B hB 1 true
  have h1f := rotation_encoded_length_le numeric B hB 1 false
  have h0f := rotation_encoded_length_le numeric B hB 0 false
  have hphase := phase_encoded_length_le (phaseCode numeric 123)
    (phaseCode numeric 124) (phaseCode numeric 125) false
  change (encodeOpcode (phaseFrom numeric false)).length≤64 at hphase
  have hsum : (encodeBlock (expectedW numeric p q)).length≤
      24*B+192+2*n*(32+2*(2*n+3).bits.length) := by
    simp only [expectedW,encodeBlock_append,List.length_append]
    simp only [encodeBlock,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append]
    change (List.flatMap encodeOpcode _).length≤_ at hp hq
    nlinarith only [hp,hq,h0t,h1t,h1f,h0f,hphase]
  exact hsum.trans (by nlinarith)

private theorem encode_replicate_length (rounds : ℕ) (bits : Bits) :
    (List.replicate rounds bits).flatten.length=rounds*bits.length := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul]
    omega

theorem physicalAA_encoded_length (W src : List Opcode) (rounds : ℕ) :
    (encodeBlock (physicalAA W src rounds)).length=
      rounds*((encodeBlock W).length+(encodeBlock [.forward]).length+
        (encodeBlock src).length+(encodeBlock [.backward]).length+
        (encodeBlock (adjoint W)).length+(encodeBlock [.mark]).length)+
      (encodeBlock W).length+(encodeBlock [.forward]).length := by
  simp only [physicalAA,encodeBlock_append,encodeBlock_replicate_flatten,
    encode_replicate_length,List.length_append]

theorem expected_parameters_widths {n : ℕ} (numeric : Fin 191 → Bits)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds B : ℕ)
    (hB : ∀ i,(numeric i).length≤B) :
    ∀ bits∈planParameters n (expectedW numeric p q) (source i₀) rounds,
      bits.length≤2048*(B+n+1)*(1+(2*n+3).bits.length)+rounds := by
  have hW := expectedW_encoded_length_le numeric p q B hB
  have hWa := encoded_adjoint_length_le (expectedW numeric p q)
  have hsrc := source_encoded_length_le i₀
  have hn : (header n).length≤2*n+1 := by
    rw [header,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n)) 1
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le rounds
  intro bits hbits
  simp only [planParameters,List.mem_cons,List.not_mem_nil,or_false] at hbits
  rcases hbits with h | h | h | h | h | h | h | h
  · subst bits; nlinarith
  · subst bits; nlinarith
  · subst bits; nlinarith
  · subst bits; nlinarith
  · subst bits; change 9≤_; nlinarith
  · subst bits; change 9≤_; nlinarith
  · subst bits; change 9≤_; nlinarith
  · subst bits; omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord


namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord


private theorem framed_table_length_le (params : List Bits) (B : ℕ)
    (hparams : ∀ bits∈params,bits.length≤B) :
    (params.flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed).length≤params.length*(3*B+1) := by
  induction params with
  | nil => simp
  | cons bits params ih =>
    have hb := hparams bits (by simp)
    have hf := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Scheduler.framed_length_bound bits
    have ht := ih (fun a ha => hparams a (List.mem_cons_of_mem bits ha))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem emitter_input_budget_le (params : List Bits) (B O J : ℕ)
    (hcount : params.length=8) (hparams : ∀ bits∈params,bits.length≤B)
    (hout : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] fixedPlan).length≤O)
    (hwork : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.work params 0 [] fixedPlan≤J) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget fixedPlan params 0≤
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+19+24*B+O+J := by
  have htable := framed_table_length_le params B hparams
  have hframed : (params.flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed).length≤24*B+8 := by
    rw [hcount] at htable
    omega
  have h8 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 8).length=9 := rfl
  have h0 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0).length=1 := rfl
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput,List.length_append,hcount,h8,h0]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


section
variable {K Λ σ : Type} [Fintype K] [DecidableEq K]

theorem run_final_height_le_max
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n first=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight last.stk≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first := by
  induction n generalizing first with
  | zero =>
    change some first=some last at hr
    cases Option.some.inj hr
    exact le_rfl
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_none,reduceCtorEq] at hr
    | some next =>
      have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n next=some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,hs]
      exact (ih next ht).trans (Nat.le_max_right _ _)

theorem fixed_program_final_lengths_le [Fintype Λ]
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n B : ℕ) (first last : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M n first=some last)
    (hfirst : ∀ k,(first.stk k).length≤B) :
    ∀ k,(last.stk k).length≤B+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n := by
  have hheight : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤B := by
    exact Finset.sup_le (fun k _ => hfirst k)
  have hlast := run_final_height_le_max M n first last hr
  have hmax := fixed_program_height_le M n first
  intro k
  have hk : (last.stk k).length≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight last.stk :=
    Finset.le_sup (f:=fun j => (last.stk j).length) (Finset.mem_univ k)
  omega

end
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine
open Turing


section
variable {K Λ σ : Type} [Fintype K] [DecidableEq K] [Fintype Λ]

theorem fixed_program_quintic_height
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n H A D : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hn : n≤D*H^5) (hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤A*H^5) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first≤(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D)*H^5 := by
  have hh := fixed_program_height_le M n first
  have ht := Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M) hn
  nlinarith only [hh,ht,hfirst]

theorem fixed_program_quintic_clock
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (n H A D : ℕ) (first : TM2.Cfg (fun _ : K => Bool) Λ σ)
    (hH : 1≤H) (hn : n≤D*H^5)
    (hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤A*H^5) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first≤
      (D*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1))*H^10 := by
  have hpow : 1≤H^5 := Nat.one_le_pow 5 H hH
  have ht := Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M) hn
  have hcap : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1≤
      (A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1)*H^5 := by
    nlinarith only [hfirst,ht,hpow]
  calc
    _≤n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*n+1) :=
      fixed_program_clock_le M n first
    _≤(D*H^5)*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*((A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1)*H^5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) hcap
    _=(D*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor M*(A+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes M*D+1))*H^10 := by ring

end
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordMachine

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
set_option maxRecDepth 12000

attribute [local irreducible] computedRawSchedule

theorem native_budget_from_widths (I U n rounds K : ℕ)
    (numeric : Fin 191 → Bits) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (hNumeric : ∀ i,(numeric i).length≤K*U) :
    let H := 1+I+U+(rounds+1)*((n+U+1)*(1+(2*n+3).bits.length))
    let C := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+1000000*(K+1)+100
    let W := expectedW numeric p q
    let params := planParameters n W (source i₀) rounds
    1+I+(encode n (physicalAA W (source i₀) rounds)).length≤C*H ∧
      (∀ bits∈params,bits.length≤C*H) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget fixedPlan params 0≤C*H := by
  dsimp only
  let a := (2*n+3).bits.length
  let M := (n+U+1)*(1+a)
  let H := 1+I+U+(rounds+1)*M
  let W := expectedW numeric p q
  let params := planParameters n W (source i₀) rounds
  have hBounds := budget_algebra I U n a rounds
  have hH : 1≤H := hBounds.1
  have hI : I≤H := hBounds.2.1
  have hr : rounds≤H := hBounds.2.2.2.2.2.1
  have hM : M≤H := hBounds.2.2.2.2.2.2.1
  have hW := expectedW_encoded_length_le numeric p q (K*U) hNumeric
  change (encodeBlock W).length≤256*(K*U+n+1)*(1+a) at hW
  have hWa := encoded_adjoint_length_le W
  have hSrc := source_encoded_length_le i₀
  change (encodeBlock (source i₀)).length≤1440*(n+1)*(1+a) at hSrc
  have hHeader : (header n).length≤2*n+1 := by
    rw [header,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n)) 1
  have hForward : (encodeBlock [.forward]).length=9 := rfl
  have hBackward : (encodeBlock [.backward]).length=9 := rfl
  have hMark : (encodeBlock [.mark]).length=9 := rfl
  have hEnd : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0).length=1 := rfl
  have hOutput : (encode n (physicalAA W (source i₀) rounds)).length≤10000*(K+1)*H := by
    have ho := output_budget_algebra I U n a rounds K (K*U)
      (encodeBlock W).length (encodeBlock (adjoint W)).length
      (encodeBlock (source i₀)).length (header n).length le_rfl hW hWa hSrc hHeader
    simpa only [encode,List.length_append,physicalAA_encoded_length,
      hForward,hBackward,hMark,hEnd,Nat.add_assoc,H,M,a] using ho
  have hWork : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.work params 0 [] fixedPlan≤11000*(K+1)*H := by
    have hw := work_budget_algebra I U n a rounds K (K*U)
      (encodeBlock W).length (encodeBlock (adjoint W)).length
      (encodeBlock (source i₀)).length (header n).length le_rfl hW hWa hSrc hHeader
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.work [header n,encodeBlock W,encodeBlock (adjoint W),encodeBlock (source i₀),
      encodeBlock [.mark],encodeBlock [.forward],encodeBlock [.backward],rounds.bits] 0 [] fixedPlan≤_
    rw [fixedPlan_work_buffers,hForward,hBackward,hMark]
    exact hw
  have hParams : ∀ bits∈params,bits.length≤(2048*(K+1)+1)*H := by
    intro bits hbits
    have hp := expected_parameters_widths numeric p q i₀ rounds (K*U) hNumeric bits hbits
    change bits.length≤2048*(K*U+n+1)*(1+a)+rounds at hp
    have hprod := width_product_le K U n a (K*U) le_rfl
    have hpM : 2048*(K*U+n+1)*(1+a)≤2048*(K+1)*M := by
      simpa only [M,Nat.mul_assoc] using Nat.mul_le_mul_left 2048 hprod
    have hmH := Nat.mul_le_mul_left (2048*(K+1)) hM
    nlinarith only [hp,hpM,hmH,hr]
  have hEmitOutput : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params 0 [] fixedPlan).length≤10000*(K+1)*H := by
    rw [fixedPlan_emit]
    exact hOutput
  have hEmitter := emitter_input_budget_le params ((2048*(K+1)+1)*H)
    (10000*(K+1)*H) (11000*(K+1)*H) rfl hParams hEmitOutput hWork
  have hPlan : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length≤(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length*H := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length hH
  constructor
  · change 1+I+(encode n (physicalAA W (source i₀) rounds)).length≤
      ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+1000000*(K+1)+100)*H
    nlinarith only [hOutput,hI,hH,Nat.zero_le (K*H),
      Nat.zero_le ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length*H)]
  constructor
  · intro bits hbits
    have hp := hParams bits hbits
    change bits.length≤((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+1000000*(K+1)+100)*H
    nlinarith only [hp,Nat.zero_le (K*H),
      Nat.zero_le ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length*H)]
  · change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget fixedPlan params 0≤
      ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+1000000*(K+1)+100)*H
    nlinarith only [hEmitter,hPlan,hH,Nat.zero_le (K*H)]

theorem original_native_widths : ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let H := budgetParameter A Ω T E Z n p q i₀ rounds
    1+(combinedInput A Ω T E Z n p q i₀ rounds).length+
        (expectedOutput A Ω T E Z n p q i₀ rounds).length≤C*H ∧
      (∀ bits∈expectedParameters A Ω T E Z n p q i₀ rounds,bits.length≤C*H) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.EmitterCore.inputBudget fixedPlan (expectedParameters A Ω T E Z n p q i₀ rounds) 0≤C*H := by
  obtain ⟨K,_,hWidths⟩ := numeric_tape_widths
  refine ⟨(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.planBits fixedPlan).length+1000000*(K+1)+100,by omega,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1 n p q i₀ rounds
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  have hNumeric : ∀ i,(numericTapes A Ω T E Z i).length≤K*W^5 :=
    hWidths A Ω T E Z ha haw he he1 hz hz1
  simpa only [budgetParameter,expectedOutput,expectedOps,expectedParameters,W,r,Nat.mul_assoc] using
    native_budget_from_widths
      (combinedInput A Ω T E Z n p q i₀ rounds).length (W^5) n rounds K
      (numericTapes A Ω T E Z) p q i₀ hNumeric

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
