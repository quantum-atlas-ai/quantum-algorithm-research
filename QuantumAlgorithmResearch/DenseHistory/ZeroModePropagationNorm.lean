import QuantumAlgorithmResearch.DenseHistory.ZeroModeNorm
import QuantumAlgorithmResearch.DenseHistory.ZeroModeCanonical
import Qatlib.Concepts.OperatorErrors.Robustness
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding

/-!
# Exact norm of the actual augmented density propagator

The first theorem reuses the proved rectangular shear norm. The physical consumer derives the
unitarity of exp(tQ) from the actual Hermitian H and does not request an oracle
unitary, a spectral certificate, or a bound on the stationary readout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.DenseHistory

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
private theorem right_adjoint_unitary_norm (F : Matrix K I ℂ) (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : ‖F*Uᴴ‖=‖F‖ := by
  have hUstar := Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU
  have hleft : Uᴴ*U=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUnorm := Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one hU
  have hUstarNorm := Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one hUstar
  apply le_antisymm
  · calc
      ‖F*Uᴴ‖ ≤ ‖F‖*‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖F‖*1 := mul_le_mul_of_nonneg_left hUstarNorm (norm_nonneg _)
      _ = ‖F‖ := mul_one _
  · calc
      ‖F‖ = ‖(F*Uᴴ)*U‖ := by rw [Matrix.mul_assoc,hleft,Matrix.mul_one]
      _ ≤ ‖F*Uᴴ‖*‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖F*Uᴴ‖*1 := mul_le_mul_of_nonneg_left hUnorm (norm_nonneg _)
      _ = ‖F*Uᴴ‖ := mul_one _

/-- The unitary lower block does not change the sharp shear norm. Either
individual space may be zero; only the full augmented space must be nonzero. -/
theorem block_unitary_shear_norm [Nonempty (K ⊕ I)]
    (F : Matrix K I ℂ) (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖Matrix.fromBlocks (1 : Matrix K K ℂ) F 0 U‖ =
      (Real.sqrt (4+‖F‖^2)+‖F‖)/2 := by
  let M : Matrix (K ⊕ I) (K ⊕ I) ℂ := Matrix.fromBlocks 1 F 0 U
  let V : Matrix (K ⊕ I) (K ⊕ I) ℂ := Matrix.fromBlocks 1 0 0 Uᴴ
  have hright : U*Uᴴ=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hV : V ∈ Matrix.unitaryGroup (K ⊕ I) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    simp [V,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hright,Matrix.fromBlocks_one]
  have hMV : M*V=Matrix.fromBlocks (1 : Matrix K K ℂ) (F*Uᴴ) 0 (1 : Matrix I I ℂ) := by
    simp [M,V,Matrix.fromBlocks_multiply,hright]
  calc
    ‖Matrix.fromBlocks (1 : Matrix K K ℂ) F 0 U‖ = ‖M*V‖ :=
      (CStarRing.norm_mul_mem_unitary M hV).symm
    _ = ‖Matrix.fromBlocks (1 : Matrix K K ℂ) (F*Uᴴ) 0 (1 : Matrix I I ℂ)‖ := by rw [hMV]
    _ = (Real.sqrt (4+‖F*Uᴴ‖^2)+‖F*Uᴴ‖)/2 := block_shear_norm (F*Uᴴ)
    _ = (Real.sqrt (4+‖F‖^2)+‖F‖)/2 := by rw [right_adjoint_unitary_norm F U hU]

/-- The actual physical density evolution is unitary for every real time.
This also permits the empty physical index set. -/
theorem density_lift_evolution_unitary (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • densityLiftMatrix H) ∈ Matrix.unitaryGroup (I × I) ℂ := by
  apply Qatlib.Foundations.PureStateMath.exp_unitary_of_skewHermitian
  simp only [Matrix.conjTranspose_smul,density_lift_skewHermitian H hH,star_trivial,smul_neg]

/-- Sharp norm for the original augmented generator, using canonical data
constructed from H. The t P E0 term remains present, with no zero-mode premise. -/
theorem density_canonical_propagator_norm [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ =
      g6ShearFactor ‖t • (P*densityKernelProjection H hH)+
        (P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1)‖ := by
  rw [density_canonical_zero_aware_exponential H hH P t]
  exact block_unitary_shear_norm _ _ (density_lift_evolution_unitary H hH t)

end QuantumAlgorithmResearch.DenseHistory
