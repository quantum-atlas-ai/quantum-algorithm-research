import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasGreen
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrixData
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A nonconstant original fine-frequency column gives a uniform nonzero
mesh-squared scale for the original mass Ritz matrix. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private def mnIndex (N : ℕ) [NeZero N] : Fin (2*N) × Fin (2*N) :=
  (q1AliasIndex N 0 0,q1AliasIndex N 1 0)

private theorem mn_transfer_one_zero (N : ℕ) [NeZero N] (l : Fin N) :
    q1PeriodicMassTransfer N (q1AliasIndex N 1 0) l=0 := by
  rw [q1_periodic_mass_transfer_alias]
  by_cases hl : l=0
  · subst l
    norm_num [q1AliasCos,q1PMinus]
  · simp [Ne.symm hl]

private theorem mn_transfer_zero (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicMassTransfer2D N (mnIndex N) k=0 := by
  change q1PeriodicMassTransfer N (q1AliasIndex N 0 0) k.1*
    q1PeriodicMassTransfer N (q1AliasIndex N 1 0) k.2=0
  rw [mn_transfer_one_zero,mul_zero]

private theorem mn_index_ne_zero (N : ℕ) [NeZero N] : mnIndex N≠(0,0) := by
  intro h
  have hv := congrArg (fun j : Fin (2*N) × Fin (2*N) => j.2.val) h
  have hN : N=0 := by simpa [mnIndex,q1_alias_index_val] using hv
  exact NeZero.ne N hN

private theorem mn_energy (N : ℕ) [NeZero N] :
    q1PeriodicEnergySymbol2D (2*N) (mnIndex N)=12*((2*N:ℕ):ℝ)^2 := by
  simp only [q1PeriodicEnergySymbol2D,q1PeriodicEnergySymbol,mnIndex,
    q1_alias_cos_low,q1_alias_cos_high]
  norm_num [q1AliasCos,q1Lambda]
  ring

private theorem mn_column (N : ℕ) [NeZero N] (j : Fin (2*N) × Fin (2*N)) :
    q1PeriodicRitz2D N j (mnIndex N)=
      if j=mnIndex N then ((q1RitzMeshScale N/12:ℝ):ℂ) else 0 := by
  have hz : (q1PeriodicMassTransfer2D N*q1PeriodicEnergyGreen2D N*
      (q1PeriodicMassTransfer2D N)ᴴ) j (mnIndex N)=0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,mn_transfer_zero,star_zero,mul_zero,Finset.sum_const_zero]
  change q1PeriodicEnergyGreen2D (2*N) j (mnIndex N)-
    (q1PeriodicMassTransfer2D N*q1PeriodicEnergyGreen2D N*
      (q1PeriodicMassTransfer2D N)ᴴ) j (mnIndex N)=_
  rw [hz,sub_zero]
  simp only [q1PeriodicEnergyGreen2D,Matrix.diagonal_apply]
  by_cases hj : j=mnIndex N
  · subst j
    rw [if_pos rfl,if_pos rfl,if_neg (mn_index_ne_zero N),mn_energy]
    have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    push_cast
    simp only [q1RitzMeshScale]
    push_cast
    field_simp
  · simp only [if_neg hj]

private theorem mn_entry_le_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) : ‖A i j‖≤‖A‖ := by
  have hk : ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket j)‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket j)).mp (normalized_ket j)
  have hn := l2_norm_mulVec_fromVec_le A (Qatlib.Foundations.PureStateMath.Ket j)
  rw [hk,mul_one] at hn
  have hi := PiLp.norm_apply_le (toEuclidean_fromVec (A*ᵥQatlib.Foundations.PureStateMath.Ket j)) i
  have he : (A*ᵥQatlib.Foundations.PureStateMath.Ket j) i=A i j := by simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,mul_ite]
  change ‖(A*ᵥQatlib.Foundations.PureStateMath.Ket j) i‖≤‖toEuclidean_fromVec (A*ᵥQatlib.Foundations.PureStateMath.Ket j)‖ at hi
  rw [he] at hi
  exact hi.trans hn

/-- A complete nonconstant original mass-coordinate eigen-column and the
uniform two-sided mesh-squared scale, with no execution premise. -/
theorem q1_periodic_mass_ritz_nondegenerate :
∀ (N : ℕ) [NeZero N],
  let i : Fin (2*N) × Fin (2*N) := (q1AliasIndex N 0 0,q1AliasIndex N 1 0)
  i.1.val=0 ∧ i.2.val=N ∧
  (∀ j : Fin (2*N) × Fin (2*N),
    q1PeriodicRitz2D N j i =
      if j=i then ((q1RitzMeshScale N/12 : ℝ) : ℂ) else 0) ∧
  q1RitzMeshScale N/12≤‖q1PeriodicRitz2D N‖ ∧
  ‖q1PeriodicRitz2D N‖≤(4/3:ℝ)*q1RitzMeshScale N := by
  intro N _
  dsimp only
  have hc := mn_column N
  change (mnIndex N).1.val=0 ∧ (mnIndex N).2.val=N ∧
    (∀ j, q1PeriodicRitz2D N j (mnIndex N)=
      if j=mnIndex N then ((q1RitzMeshScale N/12:ℝ):ℂ) else 0) ∧
    q1RitzMeshScale N/12≤‖q1PeriodicRitz2D N‖ ∧
    ‖q1PeriodicRitz2D N‖≤(4/3:ℝ)*q1RitzMeshScale N
  refine ⟨?_,?_,hc,?_,?_⟩
  · simp [mnIndex,q1_alias_index_val]
  · simp [mnIndex,q1_alias_index_val]
  · have h := mn_entry_le_norm (q1PeriodicRitz2D N) (mnIndex N) (mnIndex N)
    rw [hc,if_pos rfl,Complex.norm_real,Real.norm_of_nonneg] at h
    · exact h
    · unfold q1RitzMeshScale
      positivity
  · exact q1_periodic_ritz_2d_norm N

end QuantumAlgorithmResearch.RitzQuantumAccess
