import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePhase
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! P11: all-N saturation for the same uncompressed interleaved word. The
full tensor phase grid handles winding; neither a small N*theta condition
nor monotonicity of the actual error in the step count is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
open Qatlib.Foundations.OperatorErrors.OperatorError
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterPauliResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nearExecutionError (N k r : ℕ) (ε t : ℝ) : ℝ :=
  ‖(recursiveSuzukiWord (nearInput N ε) k t r).prod -
    NormedSpace.exp (t • (nearInput N ε).sum)‖

def saturationScale (N k r : ℕ) (ε t : ℝ) : ℝ :=
  (N : ℝ)*|ε| * leadingConstant k/(2*Real.pi)*stepScale k t r

theorem nearExecutionError_tensor (N k r : ℕ) (ε t : ℝ) :
    nearExecutionError N k r ε t =
      ‖productMatrix (fun _ : Fin N =>
          (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod) -
        productMatrix (fun _ : Fin N =>
          NormedSpace.exp (t • (nearA ε+nearB ε)))‖ := by
  rw [nearExecutionError,nearInput,interleaved_word,interleaved_ideal]

theorem nearExecutionError_empty (k r : ℕ) (ε t : ℝ) :
    nearExecutionError 0 k r ε t=0 := by
  rw [nearExecutionError_tensor]
  have hp (M : LocalMatrix) : productMatrix (fun _ : Fin 0 => M) = (1 : Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℂ) := by
    ext x y
    simp [productMatrix,Matrix.one_apply,Subsingleton.elim x y]
  rw [hp,hp,sub_self,norm_zero]

theorem nearExecutionError_le_two (N k r : ℕ) (ε t : ℝ) :
    nearExecutionError N k r ε t ≤ 2 := by
  rw [nearExecutionError_tensor]
  have hu := l2_norm_unitary_le_one (productMatrix_unitary
    (fun _ : Fin N => NormedSpace.exp (t • (nearA ε+nearB ε)))
    (fun _ => (near_execution_unitaries k r ε t).1))
  have hw := l2_norm_unitary_le_one (productMatrix_unitary
    (fun _ : Fin N => (recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod)
    (fun _ => (near_execution_unitaries k r ε t).2))
  exact (norm_sub_le _ _).trans (by linarith)

/-- The exact all-N version of P11, including the empty register. The window
remains the original order-only P6 window, with signed epsilon and time. -/
theorem near_tensor_saturated_lower (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    min (saturationScale N k r ε t) 1 ≤ nearExecutionError N k r ε t := by
  by_cases hN : N=0
  · subst N
    simp [saturationScale,nearExecutionError_empty]
  have hn : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨θ,vp,vm,h0,hθ,hp,hm,hep,hem,hchord⟩ :=
    near_relative_small_paired_phase k r ε t hr hε ht
  have hd : |ε| * leadingConstant k/4*stepScale k t r ≤ 2*Real.sin (θ/2) := by
    rw [← hchord,near_relative_distance]
    exact (original_near_segmented_two_sided k r ε t hr hε ht).1
  have h := paired_relative_tensor_saturation_of_lower
    (NormedSpace.exp (t • (nearA ε+nearB ε)))
    ((recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod)
    (near_execution_unitaries k r ε t).1 vp vm θ
    (|ε| * leadingConstant k/4*stepScale k t r) hp hm hep hem N hn h0 hθ hd
  rw [← nearExecutionError_tensor] at h
  have hc : 2*(N : ℝ)*(|ε| * leadingConstant k/4*stepScale k t r)/Real.pi =
      saturationScale N k r ε t := by unfold saturationScale; ring
  rwa [hc] at h

theorem near_tensor_error_upper (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    nearExecutionError N k r ε t ≤
      (N : ℝ)*|ε| * simulationMassBound k*stepScale k t r := by
  rw [nearExecutionError_tensor]
  rw [productMatrix_relative_error _ _ (fun _ => (near_execution_unitaries k r ε t).1)]
  change ‖productMatrix (fun _ : Fin N => nearRelativeWord k r ε t)-1‖ ≤ _
  have h := TrotterPauliTensorResearch.two_level_tensor_distance_le N
    (nearRelativeWord k r ε t) (near_relative_unitary k r ε t)
  rw [near_relative_distance] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (original_near_segmented_two_sided k r ε t hr hε ht).2 (Nat.cast_nonneg N)).trans_eq
      (by ring))

theorem near_tensor_two_sided (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    min (saturationScale N k r ε t) 1 ≤ nearExecutionError N k r ε t ∧
    nearExecutionError N k r ε t ≤
      min ((N : ℝ)*|ε| * simulationMassBound k*stepScale k t r) 2 :=
  ⟨near_tensor_saturated_lower N k r ε t hr hε ht,
    le_min (near_tensor_error_upper N k r ε t hr hε ht) (nearExecutionError_le_two N k r ε t)⟩

/-- A necessary condition on every successful positive step count, not only
on one chosen implementation. No actual-error monotonicity is needed. -/
theorem near_tensor_steps_necessary (N k r : ℕ) (ε t δ : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k)
    (hδ : δ < 1) (herr : nearExecutionError N k r ε t ≤ δ) :
    (N : ℝ)*|ε| * leadingConstant k/(2*Real.pi)*|t|^(2*k+3) ≤
      δ*(r : ℝ)^(2*k+2) := by
  have h := (near_tensor_saturated_lower N k r ε t hr hε ht).trans herr
  have hs : saturationScale N k r ε t ≤ δ := by
    rcases (min_le_iff.mp h) with hx | hx
    · exact hx
    · exact (not_le_of_gt hδ hx).elim
  have hp : (0 : ℝ) < (r : ℝ)^(2*k+2) := by positivity
  apply (div_le_iff₀ hp).mp
  simpa only [saturationScale,stepScale,mul_div_assoc] using hs

theorem near_tensor_execution (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    let w := recursiveSuzukiWord (nearInput N ε) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length=r*(4*N*5^k) ∧
      min (saturationScale N k r ε t) 1 ≤
        ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ∧
      ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ≤
        min ((N : ℝ)*|ε| * simulationMassBound k*stepScale k t r) 2 := by
  obtain ⟨hu,hl,_⟩ := near_actual_ordered_upper_cost N k r ε t hr
  exact ⟨hu,hl,near_tensor_two_sided N k r ε t hr hε ht⟩

#print axioms nearExecutionError_tensor
#print axioms nearExecutionError_empty
#print axioms nearExecutionError_le_two
#print axioms near_tensor_saturated_lower
#print axioms near_tensor_error_upper
#print axioms near_tensor_two_sided
#print axioms near_tensor_steps_necessary
#print axioms near_tensor_execution
end TrotterNearOppositeResearch
