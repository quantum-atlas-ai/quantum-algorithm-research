import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingDirectNorm
import Qatlib.Concepts.TrotterFormula.GeneralOrder.CommutatorTaylorTools
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError
/-! A norm bound for the actual skew quadratic exponential, with no n inflation. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator ContDiff

theorem norm_exp_rho_sub_one_le {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    ‖NormedSpace.exp (rho K)-(1 : Register n)‖ ≤ ‖rho K‖ := by
  have hd (u : ℝ) :
      iteratedDeriv 1 (fun s : ℝ => NormedSpace.exp (s • rho K)) u =
        rho K*NormedSpace.exp (u • rho K) := by
    rw [iteratedDeriv_one]
    exact (hasDerivAt_exp_smul_const' (rho K) u).deriv
  have hb (u : ℝ) (_ : u ∈ Set.uIcc (0 : ℝ) 1) :
      ‖iteratedDeriv 1 (fun s : ℝ => NormedSpace.exp (s • rho K)) u‖ ≤ ‖rho K‖ := by
    rw [hd]
    have hu := l2_norm_unitary_le_one (general_trotter_exp_unitary (rho K) u (rho_antiHermitian K hK))
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (rho K)])
  have h := pf_taylor_before_norm_bound (fun s : ℝ => NormedSpace.exp (s • rho K))
    (trotter_exp_contDiff (rho K)) 1 1 ‖rho K‖ (norm_nonneg _) hb
  simpa [pfTaylorBefore] using h

theorem norm_exp_rho_sub_one_le_sites {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    ‖NormedSpace.exp (rho K)-(1 : Register n)‖ ≤ (n : ℝ)/2*‖K‖ :=
  (norm_exp_rho_sub_one_le K hK).trans (rho_norm_le_half_sites K hK)

#print axioms norm_exp_rho_sub_one_le
#print axioms norm_exp_rho_sub_one_le_sites
end TrotterConnectedIsingResearch
