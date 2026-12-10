import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive

/-! Positivity of every ACTUAL execution leaf. Arbitrary hardware matrices
act by conjugation, so this statement needs neither unitarity nor legality.
It asserts no trace conservation and retains all zero-operator branches. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Positive
open Matrix Turing

open scoped Classical ComplexOrder

private theorem half_nonneg : (0 : ℂ) ≤ (1/2 : ℂ) := by
  have hr : (0 : ℝ) ≤ (1/2 : ℝ) := by norm_num
  have he : (1/2 : ℂ)=((1/2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [he]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hr

theorem step_positive {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n)
    (hX : c.quantum.PosSemidef) (e : Execution pc bankCount n) (he : e∈step P B c) :
    e.last.quantum.PosSemidef := by
  rcases c with ⟨⟨label,v,S⟩,X,status⟩
  by_cases hstop : status≠.running
  · have heq : e=⟨⟨⟨label,v,S⟩,X,status⟩,{},[]⟩ := by
      simpa only [step,if_pos hstop,List.mem_singleton] using he
    subst e
    exact hX
  · have hstatus : status=.running := not_ne_iff.mp hstop
    subst status
    cases label with
    | none =>
      simp only [step,ne_eq,not_true_eq_false,if_false,List.mem_singleton] at he
      subst e
      exact hX
    | some q =>
      cases hc : P.code q with
      | classical body =>
        rw [step_classical P B q v S X body hc,List.mem_singleton] at he
        subst e
        exact hX
      | coin destination next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        exact Matrix.PosSemidef.smul hX half_nonneg
      | forward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        exact (completelyPositive_conjBranch _).positive hX
      | backward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        exact (completelyPositive_conjBranch _).positive hX
      | known tag next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        exact (completelyPositive_conjBranch _).positive hX
      | measure zero one =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        exact (completelyPositive_conjBranch _).positive hX
      | note mark next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        exact hX
      | halt accepted =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        exact hX

theorem run_positive {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (hX : c.quantum.PosSemidef) (e : Execution pc bankCount n) (he : e∈run P B ticks c) :
    e.last.quantum.PosSemidef := by
  induction ticks generalizing c e with
  | zero =>
    simp only [run,List.mem_singleton] at he
    subst e
    exact hX
  | succ ticks ih =>
    simp only [run,List.mem_flatMap,List.mem_map] at he
    obtain ⟨first,hfirst,rest,hrest,rfl⟩ := he
    exact ih first.last (step_positive P B c hX first hfirst) rest hrest

theorem run_mass_nonneg {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (hX : c.quantum.PosSemidef) (e : Execution pc bankCount n) (he : e∈run P B ticks c) :
    0 ≤ (Matrix.trace e.last.quantum).re :=
  (RCLike.nonneg_iff.mp (run_positive P B ticks c hX e he).trace_nonneg).1

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Positive
