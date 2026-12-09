import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetup
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

def trialPosition (k : ℕ) : Label :=
  if h : k < trialCleanup.length then .drain (.trial ⟨k,h⟩) 0 else .trialBegin

theorem setup_frame_trial_empty (fields : Fin 5 → Bits) (w cap n : ℕ) :
    ∀ b∈trialCleanup,setupFrame fields w cap n b=[] := by
  intro b hb
  simp only [trialCleanup,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with hb|hb
  · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · simp only [List.mem_map] at hb
    obtain ⟨i,_,rfl⟩ := hb
    rfl

/-- A true empty drain still executes its pop and costs three source sweeps.
The arbitrary incoming IO is overwritten, and no other local field changes. -/
theorem trial_empty_step (i : Fin trialCleanup.length) (v : Local) (S : Store)
    (hS : ∀ b∈trialCleanup,S b=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 1 (sourceConfig (.drain (.trial i) 0) v S)=
      some (sourceConfig (afterDrain (.trial i)) (putIO v none) S) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 1 (sourceConfig (.drain (.trial i) 0) v S)=3 := by
  have hs : S (drainBank (.trial i))=[] :=
    hS _ (List.getElem_mem i.isLt)
  have hu : Function.update S (drainBank (.trial i)) []=S := by
    rw [←hs]
    exact Function.update_eq_self _ _
  constructor
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,TM2.step,TM2.stepAux,drainCode,hs,hu,getIO,putIO]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,TM2.step,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,drainCode,hs]

theorem trial_position_after (i : Fin trialCleanup.length) :
    afterDrain (.trial i)=trialPosition (i.val+1) := rfl

theorem trial_clean_run (v : Local) (S : Store)
    (hS : ∀ b∈trialCleanup,S b=[]) (k : ℕ) (hk : k≤trialCleanup.length) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource k (sourceConfig trialEntry v S)=
      some (sourceConfig (trialPosition k) (if k=0 then v else putIO v none) S) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource k (sourceConfig trialEntry v S)=3*k := by
  induction k with
  | zero =>
    constructor
    · change some (sourceConfig trialEntry v S)=
        some (sourceConfig (trialPosition 0) v S)
      rfl
    · rfl
  | succ k ih =>
    have hk' : k < trialCleanup.length := by omega
    obtain ⟨hr,hc⟩ := ih (by omega)
    let current := if k=0 then v else putIO v none
    obtain ⟨hs,hsclock⟩ := trial_empty_step ⟨k,hk'⟩ current S hS
    have hpos : trialPosition k=.drain (.trial ⟨k,hk'⟩) 0 := dif_pos hk'
    have hp : putIO current none=putIO v none := by
      dsimp only [current]
      split_ifs <;> rfl
    rw [trial_position_after,hp] at hs
    rw [←hpos] at hs hsclock
    constructor
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
      simpa only [Nat.succ_ne_zero,if_false] using hs
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add setupSource k 1 _ _ hr,hc,hsclock]
      omega

theorem setup_trial_cleanup (fields : Fin 5 → Bits) (w cap n : ℕ) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 17
      (sourceConfig trialEntry v (setupFrame fields w cap n))=
      some (sourceConfig .trialBegin (putIO v none) (setupFrame fields w cap n)) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 17
      (sourceConfig trialEntry v (setupFrame fields w cap n))=51 := by
  have h := trial_clean_run v (setupFrame fields w cap n)
    (setup_frame_trial_empty fields w cap n) 17 (by decide)
  simpa [trialPosition,trialCleanup] using h

def trialPrefixStore (S : Store) : ℕ → Store
  | 0 => S
  | k+1 => if h : k < trialCleanup.length then
      Function.update (trialPrefixStore S k) (trialCleanup[k]'h) []
    else trialPrefixStore S k

/-- Every clearing fee uses the actual current tape, after all earlier drains. -/
def trialPrefixCost (S : Store) : ℕ → ℕ
  | 0 => 0
  | k+1 => trialPrefixCost S k+
    if h : k < trialCleanup.length then
      let bits := trialPrefixStore S k (trialCleanup[k]'h)
      bits.length^2+3*bits.length+3
    else 0

theorem trial_clear_prefix (v : Local) (S : Store) (k : ℕ)
    (hk : k≤trialCleanup.length) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig trialEntry v S)
      (sourceConfig (trialPosition k) v' (trialPrefixStore S k))
      (trialPrefixCost S k) := by
  induction k with
  | zero =>
    refine ⟨v,0,?_,le_rfl⟩
    rfl
  | succ k ih =>
    have hk' : k < trialCleanup.length := by omega
    obtain ⟨v₁,h₁⟩ := ih (by omega)
    let bits := trialPrefixStore S k (trialCleanup[k]'hk')
    have h₂ := setup_drain (.trial ⟨k,hk'⟩) v₁ (trialPrefixStore S k) bits rfl
    have hp : trialPosition k=.drain (.trial ⟨k,hk'⟩) 0 := dif_pos hk'
    have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (trialPosition k) v₁ (trialPrefixStore S k))
        (sourceConfig (trialPosition (k+1)) (putIO v₁ none) (trialPrefixStore S (k+1)))
        (bits.length^2+3*bits.length+3) := by
      simpa only [hp,trialPrefixStore,dif_pos hk',trial_position_after,drainBank] using h₂
    refine ⟨putIO v₁ none,?_⟩
    simpa only [trialPrefixCost,dif_pos hk',bits] using h₁.trans h₂'

/-- This is the general retry cleanup. It does not assume that the old sampled
rounds or either compiled-word snapshot is empty. -/
theorem trial_cleanup_execution (v : Local) (S : Store) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig trialEntry v S)
      (sourceConfig .trialBegin v' (trialPrefixStore S trialCleanup.length))
      (trialPrefixCost S trialCleanup.length) := by
  obtain ⟨v',h⟩ := trial_clear_prefix v S trialCleanup.length le_rfl
  exact ⟨v',by simpa [trialPosition] using h⟩

theorem trial_prefix_preserved (S : Store) (b : Bank) (hb : b∉trialCleanup) (k : ℕ) :
    trialPrefixStore S k b=S b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [trialPrefixStore]
    split_ifs with hk
    · have hne : b≠trialCleanup[k]'hk := by
        intro he
        apply hb
        rw [he]
        exact List.getElem_mem hk
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

theorem trial_prefix_cleared (S : Store) (k : ℕ) (hk : k≤trialCleanup.length) :
    ∀ b∈trialCleanup.take k,trialPrefixStore S k b=[] := by
  induction k with
  | zero =>
    intro b hb
    simp only [List.take_zero,List.not_mem_nil] at hb
  | succ k ih =>
    have hk' : k < trialCleanup.length := by omega
    intro b hb
    rw [←List.take_concat_get' trialCleanup k hk'] at hb
    rcases List.mem_append.mp hb with hprev|hlast
    · by_cases hne : b=trialCleanup[k]'hk'
      · subst b
        simp only [trialPrefixStore,dif_pos hk',Function.update_self]
      · rw [trialPrefixStore,dif_pos hk',Function.update_of_ne hne]
        exact ih (by omega) b hprev
    · have he : b=trialCleanup[k]'hk' := List.mem_singleton.mp hlast
      subst b
      simp only [trialPrefixStore,dif_pos hk',Function.update_self]

theorem trial_cleanup_store (S : Store) (b : Bank) :
    trialPrefixStore S trialCleanup.length b=
      if b∈trialCleanup then [] else S b := by
  by_cases hb : b∈trialCleanup
  · rw [if_pos hb]
    apply trial_prefix_cleared S trialCleanup.length le_rfl b
    simpa only [List.take_length] using hb
  · rw [if_neg hb]
    exact trial_prefix_preserved S b hb trialCleanup.length

theorem trial_prefix_length_le (S : Store) (k : ℕ) (b : Bank) :
    (trialPrefixStore S k b).length≤(S b).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [trialPrefixStore]
    split_ifs with hk
    · by_cases he : b=trialCleanup[k]'hk
      · subst b
        simp only [Function.update_self,List.length_nil,Nat.zero_le]
      · rw [Function.update_of_ne he]
        exact ih
    · exact ih

theorem trial_prefix_cost_le (S : Store) (B : ℕ)
    (hS : ∀ b∈trialCleanup,(S b).length≤B) (k : ℕ) :
    trialPrefixCost S k≤k*(B^2+3*B+3) := by
  induction k with
  | zero =>
    change (0 : ℕ)≤0*(B^2+3*B+3)
    simpa only [Nat.zero_mul] using (Nat.le_refl (0 : ℕ))
  | succ k ih =>
    dsimp only [trialPrefixCost]
    split_ifs with hk
    · have hlen : (trialPrefixStore S k (trialCleanup[k]'hk)).length≤B :=
        (trial_prefix_length_le S k _).trans (hS _ (List.getElem_mem hk))
      have hfee : (trialPrefixStore S k (trialCleanup[k]'hk)).length^2+
          3*(trialPrefixStore S k (trialCleanup[k]'hk)).length+3≤B^2+3*B+3 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.pow_le_pow_left hlen 2) (Nat.mul_le_mul_left 3 hlen)) 3
      calc
        _≤k*(B^2+3*B+3)+(B^2+3*B+3) := Nat.add_le_add ih hfee
        _=(k+1)*(B^2+3*B+3) := by rw [Nat.add_mul,Nat.one_mul]
    · simp only [Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))

theorem trial_cleanup_cost_le (S : Store) (B : ℕ)
    (hS : ∀ b∈trialCleanup,(S b).length≤B) :
    trialPrefixCost S trialCleanup.length≤17*(B^2+3*B+3) := by
  simpa [trialCleanup] using trial_prefix_cost_le S B hS trialCleanup.length

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
