module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterConnectedIsingResearch

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem singleParticle_entry_abs_le_norm {n : ℕ} (F : SingleParticle n)
    (p q : MajoranaIndex n) : |F p q| ≤ ‖F‖ := by
  let v := (EuclideanSpace.basisFun (MajoranaIndex n) ℝ) q
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (MajoranaIndex n) ℝ).orthonormal.1 q
  have he : F.mulVec (fun r => v r) = fun r => F r q := by
    funext r
    simp [v, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  have hm := Matrix.l2_opNorm_mulVec F v
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm
    (F.mulVec (fun r => v r))‖ ≤ ‖F‖*‖v‖ at hm
  rw [he, hv, mul_one] at hm
  have hc := PiLp.norm_apply_le
    ((EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (fun r => F r q)) p
  exact (show |F p q| ≤ _ by exact hc).trans hm

/-- Onsite pairing loses at most n times the same operator-norm remainder. -/
theorem onsite_absolute_sum_transfer {n : ℕ} (K F : SingleParticle n) (eta : ℝ)
    (hrem : ‖K-F‖ ≤ eta) :
    (∑ j, |F (j,false) (j,true)|) - (n : ℝ)*eta ≤
      ∑ j, |K (j,false) (j,true)| := by
  have he (j : Fin n) : |F (j,false) (j,true)| ≤ |K (j,false) (j,true)| + eta := by
    have hb := (singleParticle_entry_abs_le_norm (K-F) (j,false) (j,true)).trans hrem
    change |K (j,false) (j,true) - F (j,false) (j,true)| ≤ eta at hb
    have hh := abs_sub_abs_le_abs_sub (F (j,false) (j,true)) (K (j,false) (j,true))
    rw [abs_sub_comm] at hh
    linarith
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => he j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  linarith

end TrotterConnectedIsingResearch
