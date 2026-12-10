import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalDensityLeakage
import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelity
import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! # Arbitrary legal-density trace-distance convergence of the original lift

The pure-target fidelity calculation and proof-only finite reindexing are
explicit. No preparation, numerical ranking or arbitrary-reference mixing is
inferred from them. Physical repeated-program semantics remain separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder MatrixOrder
open General

private theorem target_sandwich {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    sourceTarget (augmentedGraphStationaryLaw G hn) * A * sourceTarget (augmentedGraphStationaryLaw G hn) =
      Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * A) •
        sourceTarget (augmentedGraphStationaryLaw G hn) := by
  let ψ := sourceAmplitude (augmentedGraphStationaryLaw G hn)
  change Matrix.vecMulVec ψ (star ψ) * A * Matrix.vecMulVec ψ (star ψ) =
    Matrix.trace (Matrix.vecMulVec ψ (star ψ) * A) • Matrix.vecMulVec ψ (star ψ)
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  ext x y
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem numbered_pure_distance {D : ℕ} (A Q : Operator D)
    (hA : IsDensityOperator A) (hQ : IsDensityOperator Q) (hsq : Q * Q = Q)
    (hsand : Q * A * Q = Matrix.trace (Q * A) • Q) :
    Matrix.traceNorm (A - Q) / 2 ≤ Real.sqrt (1 - (Matrix.trace (Q * A)).re) := by
  let r : ℝ := (Matrix.trace (Q * A)).re
  have hrC := hQ.1.trace_mul_nonneg hA.1
  have hr : 0 ≤ r := (Complex.nonneg_iff.mp hrC).1
  have hc : Matrix.trace (Q * A) = (r : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hrC).2.symm
  have hsqrtQ : CFC.sqrt Q = Q := CFC.sqrt_unique hsq hQ.1.nonneg
  have hS : (CFC.sqrt A).conjTranspose = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hSA : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.1.nonneg
  have hprod : (CFC.sqrt A * Q).conjTranspose * (CFC.sqrt A * Q) = (r : ℂ) • Q := by
    rw [Matrix.conjTranspose_mul, hQ.1.1, hS, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A), hSA, ← Matrix.mul_assoc, hsand, hc]
  have hroot : CFC.sqrt ((r : ℂ) • Q) = Real.sqrt r • Q := by
    apply CFC.sqrt_unique _ ((hQ.1.smul (Real.sqrt_nonneg r)).nonneg)
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, ← pow_two, Real.sq_sqrt hr]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hf : Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot A Q = Real.sqrt r := by
    unfold Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot
    rw [hsqrtQ]
    unfold Matrix.traceNorm
    rw [hprod, hroot, Matrix.trace_smul, hQ.2]
    simp
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.traceDistance_le_sqrt_one_sub_froot_sq hA hQ
  rw [hf, Real.sq_sqrt hr] at h
  exact h

/-- Pure-target trace distance on the actual finite legal state space. The
Fin D conversion is only a proof permutation; it supplies no executable rank. -/
theorem original_target_trace_distance_le_leakage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (A - sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤
      Real.sqrt (1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * A)).re) := by
  let Q := sourceTarget (augmentedGraphStationaryLaw G hn)
  let e := Fintype.equivFin (AugmentedConfig G)
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have ht (B : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) : Matrix.trace (f B) = Matrix.trace B :=
    e.symm.sum_comp (fun x => B x x)
  have hAf : IsDensityOperator (f A) := ⟨hA.submatrix e.symm, (ht A).trans htr⟩
  have hQf : IsDensityOperator (f Q) :=
    ⟨(sourceTarget_posSemidef _).submatrix e.symm, (ht Q).trans (sourceTarget_trace _)⟩
  have hsq : f Q * f Q = f Q := by rw [← map_mul, sourceTarget_idempotent]
  have hsand : f Q * f A * f Q = Matrix.trace (f Q * f A) • f Q := by
    rw [← map_mul, ← map_mul, target_sandwich, map_smul, ht]
  have h := numbered_pure_distance (f A) (f Q) hAf hQf hsq hsand
  have hnorm (B : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
      Matrix.traceNorm (f B) = Matrix.traceNorm B := diamond_traceNorm_reindex e B
  rw [← map_sub, hnorm, ← map_mul, ht] at h
  exact h

/-- A true arbitrary-initial-density convergence ceiling for the SAME ideal
original lift. All minimum-mass and classical contraction facts were derived. -/
theorem original_density_trace_distance_exp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (m + 1) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤
      Real.sqrt ((n : ℝ) ^ 2 * 16 ^ n * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ)))) := by
  have hp := originalLiftIterate_posSemidef G hn (m + 1) A hA
  have ht := (originalLiftIterate_trace G hn (m + 1) A).trans htr
  exact (original_target_trace_distance_le_leakage G hn _ hp ht).trans
    (Real.sqrt_le_sqrt (original_density_leakage_exp G hdeg hn m A hA htr).2)

/-- The existing pure-target distance estimate on arbitrary numbered densities. -/
theorem numbered_pure_distance_general {D : ℕ} (A Q : Operator D)
    (hA : IsDensityOperator A) (hQ : IsDensityOperator Q) (hsq : Q * Q = Q)
    (hsand : Q * A * Q = Matrix.trace (Q * A) • Q) :
    Matrix.traceNorm (A - Q) / 2 ≤ Real.sqrt (1 - (Matrix.trace (Q * A)).re) :=
  numbered_pure_distance A Q hA hQ hsq hsand

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
