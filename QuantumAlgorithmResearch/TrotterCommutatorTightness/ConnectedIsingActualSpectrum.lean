import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpectralResolution
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinKernel
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Both lifts of an explicitly supplied real normal-form logarithm give
actual charged-word error witnesses. Constructing a controlled logarithm
and the extensive trace-norm witness remains outside these hypotheses. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem signed_lift_phase_error_le {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ) (sigma : Bool) (R : Register n)
    (hR : R = signValue sigma • NormedSpace.exp (rho (frameNormal Q angles)))
    (e : Fin n → Bool) :
    ‖(signValue sigma : ℂ) *
        Complex.exp ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) - 1‖ ≤ ‖R-1‖ := by
  apply eigenmatrix_scalar_norm_le (R-1) (jointSignProjector Q e) _
    (jointSignProjector_nonzero Q hQ e)
  rw [hR, sub_mul, Matrix.smul_mul, exp_rho_frameNormal_projector Q hQ, one_mul]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- This consumer retains the literal original Suzuki program and its error norm.
The supplied frame logarithm is an exact, visible remaining obligation. -/
theorem actual_ising_signed_phase_witnesses (n k : ℕ) (t : ℝ) (r : ℕ)
    (Q : SingleParticle n) (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ)
    (hE : relativeRealWord n k t r = NormedSpace.exp (frameNormal Q angles)) :
    ∃ sigma : Bool, ∀ e : Fin n → Bool,
      ‖(signValue sigma : ℂ) *
          Complex.exp ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) - 1‖ ≤
        ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
          NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  have hl := ising_relative_vs_quadratic_lift n k t r (frameNormal Q angles)
    (frameNormal_skew Q angles) hE
  have hsign : ∃ sigma : Bool,
      relativeSpinWord n k t r = signValue sigma •
        NormedSpace.exp (rho (frameNormal Q angles)) := by
    rcases hl with hp | hm
    · exact ⟨false, by simpa [signValue] using hp⟩
    · exact ⟨true, by simpa [signValue] using hm⟩
  obtain ⟨sigma,hsigma⟩ := hsign
  refine ⟨sigma, fun e => ?_⟩
  have he := signed_lift_phase_error_le Q hQ angles sigma _ hsigma e
  rw [ising_relative_error_norm] at he
  exact he

#print axioms signed_lift_phase_error_le
#print axioms actual_ising_signed_phase_witnesses
end TrotterConnectedIsingResearch
