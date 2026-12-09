import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealActionLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Strict public consumers require no CFC, spectral, frame, or log certificate. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.ControlledLogTests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem real_log_full_type {n : ℕ} (E : SingleParticle n) (hE : Eᵀ*E=1)
    (hsmall : ‖E-1‖ ≤ 1/2) :
    ∃ K : SingleParticle n, IsSkew K ∧ NormedSpace.exp K = E ∧
      ‖K‖ ≤ (3/2 : ℝ)*‖E-1‖ ∧
      ‖K-(E-1)‖ ≤ ‖E-1‖^2 * (1-‖E-1‖)⁻¹ / 2 :=
  exists_controlled_real_skew_log E hE hsmall

theorem identity_producer_returns_zero (n : ℕ) :
    ∃ K : SingleParticle n, K=0 ∧ IsSkew K ∧ NormedSpace.exp K=1 := by
  obtain ⟨K,hK,he,hn,_⟩ := exists_controlled_real_skew_log (1 : SingleParticle n)
    (by simp) (by simp)
  have hz : K=0 := norm_eq_zero.mp (le_antisymm (by simpa using! hn) (norm_nonneg _))
  exact ⟨K,hz,hK,he⟩

theorem empty_producer (E : SingleParticle 0) :
    ∃ K : SingleParticle 0, IsSkew K ∧ NormedSpace.exp K = E ∧ ‖K‖=0 := by
  have he : E=1 := Subsingleton.elim _ _
  obtain ⟨K,hK,hx,hn,_⟩ := exists_controlled_real_skew_log E (by simp [he]) (by simp [he])
  exact ⟨K,hK,hx,le_antisymm (by simpa [he] using! hn) (norm_nonneg _)⟩

def reflection : SingleParticle 1 := Matrix.diagonal (fun p => if p.2 then 1 else -1)

theorem reflection_orthogonal : reflectionᵀ * reflection = 1 := by
  simp only [reflection, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have he : (fun p : MajoranaIndex 1 =>
      (if p.2 then (1 : ℝ) else -1) * (if p.2 then 1 else -1)) = fun _ => 1 := by
    funext p
    cases p.2 <;> norm_num
  rw [he]
  exact Matrix.diagonal_one

theorem reflection_excluded_by_neighborhood : ¬ ‖reflection-1‖ ≤ (1/2 : ℝ) := by
  have h := singleParticle_entry_abs_le_norm (reflection-1)
    ((0 : Fin 1),false) ((0 : Fin 1),false)
  norm_num [reflection, Matrix.diagonal_apply] at h
  intro hs
  change ‖(Matrix.diagonal (fun p : MajoranaIndex 1 => if p.2 then (1 : ℝ) else -1))-1‖ ≤ 1/2 at hs
  linarith

theorem original_word_without_supplied_log (n k : ℕ) (t : ℝ) (r : ℕ)
    (hsmall : ‖relativeRealWord n k t r - 1‖ ≤ 1/3) :
    min (((∑ j, |(relativeRealWord n k t r - 1) (j,false) (j,true)|) -
      (n : ℝ) * (‖relativeRealWord n k t r - 1‖^2 *
        (1-‖relativeRealWord n k t r - 1‖)⁻¹ / 2)) / Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_real_action_lower n k t r hsmall

#print axioms real_log_full_type
#print axioms identity_producer_returns_zero
#print axioms empty_producer
#print axioms reflection_orthogonal
#print axioms reflection_excluded_by_neighborhood
#print axioms original_word_without_supplied_log
end TrotterConnectedIsingResearch.ControlledLogTests
