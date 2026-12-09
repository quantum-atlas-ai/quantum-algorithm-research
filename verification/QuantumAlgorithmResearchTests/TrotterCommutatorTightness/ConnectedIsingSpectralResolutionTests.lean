import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingActualSpectrum
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Independent full types for resolution, exact norm and the actual-word
consumer; zero and repeated angles preserve their original multiplicities. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.Tests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem full_register_resolution (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1) :
    (∑ e : Fin n → Bool, jointSignProjector Q e) = 1 :=
  jointSignProjectors_sum_one Q hQ

theorem exact_normal_form_norm (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (angles : Fin n → ℝ) :
    ‖rho (frameNormal Q angles)‖ = (1/2 : ℝ) * ∑ j, |angles j| :=
  rho_frameNormal_norm Q hQ angles

theorem full_exponential_resolution (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (angles : Fin n → ℝ) :
    NormedSpace.exp (rho (frameNormal Q angles)) =
      ∑ e : Fin n → Bool,
        Complex.exp ((-Complex.I / 2 : ℂ) * (∑ j, signValue (e j)*angles j : ℝ)) •
          jointSignProjector Q e :=
  exp_rho_frameNormal_resolution Q hQ angles

theorem actual_original_word (n k : ℕ) (t : ℝ) (r : ℕ) (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ)
    (hE : relativeRealWord n k t r = NormedSpace.exp (frameNormal Q angles)) :
    ∃ sigma : Bool, ∀ e : Fin n → Bool,
      ‖(signValue sigma : ℂ) *
          Complex.exp ((-Complex.I / 2 : ℂ) * (∑ j, signValue (e j)*angles j : ℝ)) - 1‖ ≤
        ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
          NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_signed_phase_witnesses n k t r Q hQ angles hE

theorem zero_angles_norm (n : ℕ) (Q : SingleParticle n) (hQ : Qᵀ * Q = 1) :
    ‖rho (frameNormal Q (fun _ => 0))‖ = 0 := by
  rw [rho_frameNormal_norm Q hQ]
  simp

theorem empty_normal_form_norm (Q : SingleParticle 0) (hQ : Qᵀ * Q = 1)
    (angles : Fin 0 → ℝ) : ‖rho (frameNormal Q angles)‖ = 0 := by
  rw [rho_frameNormal_norm Q hQ]
  simp

/-- Equal signed angles can cancel; the corresponding actual projector stays nonzero. -/
theorem repeated_angle_zero_eigenprojector (Q : SingleParticle 2) (hQ : Qᵀ * Q = 1)
    (a : ℝ) :
    jointSignProjector Q (fun j => decide (j = 1)) ≠ 0 ∧
      rho (frameNormal Q (fun _ => a)) *
        jointSignProjector Q (fun j => decide (j = 1)) = 0 := by
  refine ⟨jointSignProjector_nonzero Q hQ _, ?_⟩
  rw [rho_frameNormal_projector Q hQ]
  norm_num [signedAngle, Fin.sum_univ_two, signValue]

#print axioms full_register_resolution
#print axioms exact_normal_form_norm
#print axioms full_exponential_resolution
#print axioms actual_original_word
#print axioms zero_angles_norm
#print axioms empty_normal_form_norm
#print axioms repeated_angle_zero_eigenprojector
end TrotterConnectedIsingResearch.Tests
