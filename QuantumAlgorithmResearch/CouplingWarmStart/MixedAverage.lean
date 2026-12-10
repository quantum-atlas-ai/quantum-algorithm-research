import QuantumAlgorithmResearch.CouplingWarmStart.MixedEnvironment
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Uniform vertex choice consumes the same mixed environment on the physical
register. The error consumer covers an arbitrary number of actual CPTP calls;
it does not assert a mixing time or a native factory implementation. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem hcUniformWeight_nonneg (n : ℕ) : 0 ≤ (1 / (n : ℂ)) := by
  have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hC : (0 : ℂ) ≤ ((1 / (n : ℝ) : ℝ) : ℂ) := RCLike.ofReal_nonneg.mpr h
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using hC

noncomputable def hcMixedAverageMap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (η : Matrix (Fin 2) (Fin 2) ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  (1 / (n : ℂ)) • ∑ v : Fin n, hcMixedEnvironmentStep G v η

theorem hcMixedAverageMap_cp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.PosSemidef) :
    (hcMixedAverageMap G η).IsCompletelyPositive :=
  (MatrixMap.IsCompletelyPositive.finset_sum
    (fun v => hcMixedEnvironmentStep_cp G v η hη)).smul (hcUniformWeight_nonneg n)

theorem hcMixedAverageMap_tp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : Matrix.trace η = 1) (hn : 0 < n) :
    (hcMixedAverageMap G η).IsTracePreserving := by
  intro X
  simp only [hcMixedAverageMap, LinearMap.smul_apply, LinearMap.sum_apply,
    Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [hcMixedEnvironmentStep_tp G _ η hη X]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [hnC, nsmul_eq_mul]

noncomputable def hcMixedAverageChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.PosSemidef)
    (htη : Matrix.trace η = 1) (hn : 0 < n) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcMixedAverageMap G η
  cp := hcMixedAverageMap_cp G η hη
  TP := hcMixedAverageMap_tp G η htη hn

theorem hcMixedAverageMap_pure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin 2 → ℂ) : hcMixedAverageMap G (outerProduct q) = hcFullAverageMap G q := by
  simp only [hcMixedAverageMap, hcMixedEnvironmentStep_pure, hcFullAverageMap]

/-- A positive TP response in the environment variable, with actual data fixed. -/
noncomputable def hcAverageEnvironmentResponse (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n) (Reg n) ℂ) : MatrixMap (Fin 2) (Reg n) ℂ :=
  (1 / (n : ℂ)) • ∑ v : Fin n, hcEnvironmentResponse X (hcFullSwap G v)

theorem hcAverageEnvironmentResponse_apply (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n) (Reg n) ℂ)
    (η : Matrix (Fin 2) (Fin 2) ℂ) :
    hcAverageEnvironmentResponse G X η = hcMixedAverageMap G η X := by
  simp only [hcAverageEnvironmentResponse, hcMixedAverageMap, LinearMap.smul_apply,
    LinearMap.sum_apply, hcEnvironmentResponse_apply, hcMixedEnvironmentStep_apply]

theorem hcAverageEnvironmentResponse_pos (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n) (Reg n) ℂ) (hX : X.PosSemidef) :
    (hcAverageEnvironmentResponse G X).IsPositive :=
  (MatrixMap.IsPositive_sum _ (fun v => hcEnvironmentResponse_pos X hX
    (hcFullSwap G v))).smul (hcUniformWeight_nonneg n)

theorem hcAverageEnvironmentResponse_tp (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Reg n) (Reg n) ℂ)
    (htX : Matrix.trace X = 1) (hn : 0 < n) :
    (hcAverageEnvironmentResponse G X).IsTracePreserving := by
  intro η
  simp only [hcAverageEnvironmentResponse, LinearMap.smul_apply, LinearMap.sum_apply,
    Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [hcEnvironmentResponse_tp X htX _
    (Matrix.mem_unitaryGroup_iff'.mp (hcFullSwap_unitary G _)) η]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [hnC, nsmul_eq_mul]

/-- Uniform averaging incurs no extra dimension or vertex-count factor. -/
theorem hcMixedAverageMap_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian)
    (q : Fin 2 → ℂ) (X : Matrix (Reg n) (Reg n) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    Matrix.traceNorm (hcMixedAverageMap G η X - hcFullAverageMap G q X) / 2 ≤
      Matrix.traceNorm (η - outerProduct q) / 2 := by
  have h := positive_trace_preserving_hermitian_trace_contraction
    (hcAverageEnvironmentResponse G X) (hcAverageEnvironmentResponse_pos G X hX)
    (hcAverageEnvironmentResponse_tp G X htX hn)
    (hη.sub (outerProduct_posSemidef q).isHermitian)
  rw [map_sub] at h
  simp only [hcAverageEnvironmentResponse_apply, hcMixedAverageMap_pure] at h
  linarith

/-- Actual repeated source calls consume the environment-density error bound.
No legal-support or separability premise is imposed on the executed input. -/
theorem hcMixedAverageRun_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (η : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hη : ∀ j, (η j).PosSemidef) (htη : ∀ j, Matrix.trace (η j) = 1)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (δ : ℝ) (m : ℕ)
    (henv : ∀ j < m, Matrix.traceNorm (η j - outerProduct q) / 2 ≤ δ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      ((hcFullRun (fun j => hcMixedAverageChannel G (η j) (hη j) (htη j) hn) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G q hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * δ := by
  apply hcFullRun_step_error (hcFullAverageChannel G q hq hn) _ δ m _ ρ hρ htρ
  intro j hj X hX htX
  exact (hcMixedAverageMap_error G hn (η j) (hη j).isHermitian q X hX htX).trans
    (henv j hj)

end QuantumAlgorithmResearch.CouplingWarmStart
