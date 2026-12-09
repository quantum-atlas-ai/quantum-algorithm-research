import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerBoundary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetLoop
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid terminal cleanup of every actual controller bank. The final quantum
operator, including a failed fine-measurement branch, is preserved. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

def terminalPosition (accepted : Bool) (k : ℕ) : Label :=
  if h : k < finalCleanup.length then .drain (.terminal accepted ⟨k,h⟩) 0
  else if accepted then .accept else .reject

theorem terminal_position_after (accepted : Bool) (i : Fin finalCleanup.length) :
    afterDrain (.terminal accepted i)=terminalPosition accepted (i.val+1) := rfl

def terminalPrefixStore (S : Store) : ℕ → Store
  | 0 => S
  | k+1 => if h : k < finalCleanup.length then
      Function.update (terminalPrefixStore S k) (finalCleanup[k]'h) []
    else terminalPrefixStore S k

/-- Every clearing fee uses the actual current tape, after all earlier drains. -/
def terminalPrefixCost (S : Store) : ℕ → ℕ
  | 0 => 0
  | k+1 => terminalPrefixCost S k+
    if h : k < finalCleanup.length then
      let bits := terminalPrefixStore S k (finalCleanup[k]'h)
      bits.length^2+3*bits.length+3
    else 0

theorem terminal_clear_prefix (accepted : Bool) (v : Local) (S : Store) (k : ℕ)
    (hk : k≤finalCleanup.length) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (terminalEntry accepted) v S)
      (sourceConfig (terminalPosition accepted k) v' (terminalPrefixStore S k))
      (terminalPrefixCost S k) := by
  induction k with
  | zero =>
    refine ⟨v,0,?_,le_rfl⟩
    rfl
  | succ k ih =>
    have hk' : k < finalCleanup.length := by omega
    obtain ⟨v₁,h₁⟩ := ih (by omega)
    let bits := terminalPrefixStore S k (finalCleanup[k]'hk')
    have h₂ := setup_drain (.terminal accepted ⟨k,hk'⟩) v₁ (terminalPrefixStore S k) bits rfl
    have hp : terminalPosition accepted k=.drain (.terminal accepted ⟨k,hk'⟩) 0 := dif_pos hk'
    have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
        (sourceConfig (terminalPosition accepted k) v₁ (terminalPrefixStore S k))
        (sourceConfig (terminalPosition accepted (k+1)) (putIO v₁ none) (terminalPrefixStore S (k+1)))
        (bits.length^2+3*bits.length+3) := by
      simpa only [hp,terminalPrefixStore,dif_pos hk',terminal_position_after accepted,drainBank] using h₂
    refine ⟨putIO v₁ none,?_⟩
    simpa only [terminalPrefixCost,dif_pos hk',bits] using h₁.trans h₂'

/-- Every bank is really drained, including preserved inputs and all work tapes. -/
theorem terminal_cleanup_execution (accepted : Bool) (v : Local) (S : Store) :
    ∃ v',Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (terminalEntry accepted) v S)
      (sourceConfig (if accepted then .accept else .reject) v' (terminalPrefixStore S finalCleanup.length))
      (terminalPrefixCost S finalCleanup.length) := by
  obtain ⟨v',h⟩ := terminal_clear_prefix accepted v S finalCleanup.length le_rfl
  exact ⟨v',by simpa [terminalPosition] using h⟩

theorem terminal_prefix_preserved (S : Store) (b : Bank) (hb : b∉finalCleanup) (k : ℕ) :
    terminalPrefixStore S k b=S b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [terminalPrefixStore]
    split_ifs with hk
    · have hne : b≠finalCleanup[k]'hk := by
        intro he
        apply hb
        rw [he]
        exact List.getElem_mem hk
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

theorem terminal_prefix_cleared (S : Store) (k : ℕ) (hk : k≤finalCleanup.length) :
    ∀ b∈finalCleanup.take k,terminalPrefixStore S k b=[] := by
  induction k with
  | zero =>
    intro b hb
    simp only [List.take_zero,List.not_mem_nil] at hb
  | succ k ih =>
    have hk' : k < finalCleanup.length := by omega
    intro b hb
    rw [←List.take_concat_get' finalCleanup k hk'] at hb
    rcases List.mem_append.mp hb with hprev|hlast
    · by_cases hne : b=finalCleanup[k]'hk'
      · subst b
        simp only [terminalPrefixStore,dif_pos hk',Function.update_self]
      · rw [terminalPrefixStore,dif_pos hk',Function.update_of_ne hne]
        exact ih (by omega) b hprev
    · have he : b=finalCleanup[k]'hk' := List.mem_singleton.mp hlast
      subst b
      simp only [terminalPrefixStore,dif_pos hk',Function.update_self]

theorem terminal_cleanup_store (S : Store) (b : Bank) :
    terminalPrefixStore S finalCleanup.length b=
      if b∈finalCleanup then [] else S b := by
  by_cases hb : b∈finalCleanup
  · rw [if_pos hb]
    apply terminal_prefix_cleared S finalCleanup.length le_rfl b
    simpa only [List.take_length] using hb
  · rw [if_neg hb]
    exact terminal_prefix_preserved S b hb finalCleanup.length

theorem terminal_prefix_length_le (S : Store) (k : ℕ) (b : Bank) :
    (terminalPrefixStore S k b).length≤(S b).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [terminalPrefixStore]
    split_ifs with hk
    · by_cases he : b=finalCleanup[k]'hk
      · subst b
        simp only [Function.update_self,List.length_nil,Nat.zero_le]
      · rw [Function.update_of_ne he]
        exact ih
    · exact ih

theorem terminal_prefix_cost_le (S : Store) (B : ℕ)
    (hS : ∀ b∈finalCleanup,(S b).length≤B) (k : ℕ) :
    terminalPrefixCost S k≤k*(B^2+3*B+3) := by
  induction k with
  | zero =>
    change (0 : ℕ)≤0*(B^2+3*B+3)
    simpa only [Nat.zero_mul] using (Nat.le_refl (0 : ℕ))
  | succ k ih =>
    dsimp only [terminalPrefixCost]
    split_ifs with hk
    · have hlen : (terminalPrefixStore S k (finalCleanup[k]'hk)).length≤B :=
        (terminal_prefix_length_le S k _).trans (hS _ (List.getElem_mem hk))
      have hfee : (terminalPrefixStore S k (finalCleanup[k]'hk)).length^2+
          3*(terminalPrefixStore S k (finalCleanup[k]'hk)).length+3≤B^2+3*B+3 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.pow_le_pow_left hlen 2) (Nat.mul_le_mul_left 3 hlen)) 3
      calc
        _≤k*(B^2+3*B+3)+(B^2+3*B+3) := Nat.add_le_add ih hfee
        _=(k+1)*(B^2+3*B+3) := by rw [Nat.add_mul,Nat.one_mul]
    · simp only [Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))


theorem terminal_all_empty (S : Store) :
    terminalPrefixStore S finalCleanup.length=(fun _ => []) := by
  funext b
  rw [terminal_cleanup_store]
  simp [finalCleanup]

theorem terminal_cleanup_all (accepted : Bool) (v : Local) (S : Store) :
    ∃ u,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (terminalEntry accepted) v S)
      (sourceConfig (if accepted then .accept else .reject) u (fun _ => []))
      (terminalPrefixCost S finalCleanup.length) := by
  obtain ⟨u,he⟩ := terminal_cleanup_execution accepted v S
  exact ⟨u,by simpa only [terminal_all_empty] using he⟩

theorem terminal_cleanup_cost_le (S : Store) (height : ℕ)
    (hS : ∀ b,(S b).length ≤ height) :
    terminalPrefixCost S finalCleanup.length ≤
      finalCleanup.length*(height^2+3*height+3) :=
  terminal_prefix_cost_le S height (fun b _ => hS b) finalCleanup.length

def terminalHaltConfiguration {n : ℕ} (accepted : Bool) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  {samplerConfig (if accepted then .accept else .reject) v S X with
    stop := if accepted then .success else .failure}

theorem terminal_halt_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B
      (samplerConfig (if accepted then .accept else .reject) v S X)=
      [⟨terminalHaltConfiguration accepted v S X,{classical := 1},[.halt accepted]⟩] := by
  have hc : lowered.code
      (Fintype.equivFin Label (if accepted then .accept else .reject))=.halt accepted := by
    cases accepted <;>
      simp only [Bool.false_eq_true,if_false,if_true,lowered,program,
        NativeControllerAssembly.Program.lower,Equiv.symm_apply_apply,code,
        NativeControllerAssembly.mapInstruction,NativeControllerAssembly.lowerInstruction]
  simp only [HybridController.step,samplerConfig,terminalHaltConfiguration,
    NativeControllerAssembly.mapConfig,sourceConfig,Option.map_some,
    ne_eq,not_true_eq_false,if_false,hc,HybridController.single]

/-- Actual terminal cleanup is followed by the actual halt instruction. No
remaining fuel is used to hide an unfinished live clearing computation. -/
theorem terminal_execution_with_clock {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    ∃ (ticks : ℕ) (u : Local) (price : ℕ),
      ticks ≤ price ∧ price ≤ terminalPrefixCost S finalCleanup.length ∧
      HybridController.run lowered B (ticks+1)
        (samplerConfig (terminalEntry accepted) v S X)=
        [⟨terminalHaltConfiguration accepted u (fun _ => []) X,
          {classical := price+1},List.replicate ticks .classical++[.halt accepted]⟩] := by
  obtain ⟨u,ticks,hr,hclock⟩ := terminal_cleanup_all accepted v S
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (terminalEntry accepted) v S)
  have he := sampler_classical_exact B ticks (terminalEntry accepted)
    (if accepted then .accept else .reject) v u S (fun _ => []) X hr
  refine ⟨ticks,u,price,sampler_ticks_le_clock ticks _ _ hr,hclock,?_⟩
  rw [HybridController.run_add,he]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (HybridController.run lowered B 1
    (samplerConfig (if accepted then .accept else .reject) u (fun _ => []) X)).map _ = _
  rw [controller_run_one,terminal_halt_step]
  simp [HybridController.classicalReceipt,HybridController.Charge.add,price]

/-- The actual terminal run, with its paid trace and unchanged operator. -/
theorem terminal_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    ∃ (ticks : ℕ) (u : Local) (price : ℕ),
      price ≤ terminalPrefixCost S finalCleanup.length ∧
      HybridController.run lowered B (ticks+1)
        (samplerConfig (terminalEntry accepted) v S X)=
        [⟨terminalHaltConfiguration accepted u (fun _ => []) X,
          {classical := price+1},List.replicate ticks .classical++[.halt accepted]⟩] := by
  obtain ⟨ticks,u,price,_hTicks,hPrice,hRun⟩ :=
    terminal_execution_with_clock B accepted v S X
  exact ⟨ticks,u,price,hPrice,hRun⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
