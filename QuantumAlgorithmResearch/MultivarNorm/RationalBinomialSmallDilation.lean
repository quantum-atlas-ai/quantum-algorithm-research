module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDilationPair

@[expose] public section

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Eight-dimensional transfer completion, with fixed address permutation -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem blocks_unitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix A A ℂ) (V : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup A ℂ) (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    Matrix.fromBlocks U 0 0 V ∈ Matrix.unitaryGroup (A ⊕ B) ℂ := by
  have hu : Uᴴ*U=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hv : Vᴴ*V=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hu, hv, Matrix.fromBlocks_one]

/-- All factors are explicit; the phase and zero scalar boundaries are included. -/
theorem binomial_small_unitary (t : ℝ) (d u : ℂ) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ 1) (hd : t^2+‖d‖ ≤ 1) :
    binomialSmallDilation t d u ∈ Matrix.unitaryGroup (QuadraticPort ⊕ QuadraticPort) ℂ := by
  apply Qatlib.Concepts.BlockEncoding.EncodingCore.relabelGate_mem_unitary
  exact blocks_unitary _ _ (binomial_scalar_dilation_unitary u hu)
    (blocks_unitary _ _ (binomial_pair_dilation t d ht hd).1
      (binomial_scalar_dilation_unitary 0 (by simp)))

/-- The selected block is the entire original transfer, not only its output coefficient. -/
theorem binomial_small_corner (t : ℝ) (d u : ℂ) (ht : 0 ≤ t) (hd : t^2+‖d‖ ≤ 1) :
    (binomialSmallDilation t d u).submatrix Sum.inl Sum.inl =
      packingTransfer (reenteredQuadraticA u) (reenteredQuadraticH t u [])
        (reenteredQuadraticC t) d := by
  have hp := (binomial_pair_dilation t d ht hd).2
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hp
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hp
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hp
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hp
  norm_num [Matrix.submatrix_apply] at h00 h01 h10 h11
  change binomialPairDilation t d 0 0 = 0 at h00
  change binomialPairDilation t d 0 1 = (t : ℂ) at h01
  change binomialPairDilation t d 1 0 = (t : ℂ) at h10
  change binomialPairDilation t d 1 1 = d at h11
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [binomialSmallDilation, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate, Matrix.reindex_apply,
        Matrix.submatrix_apply, binomialDilationEquiv, binomialDilationIndex,
        binomialScalarDilation, packingTransfer, Matrix.fromBlocks, reenteredQuadraticA,
        reenteredQuadraticH, reenteredQuadraticC, h00]
  · fin_cases i <;> cases j <;>
      simp [binomialSmallDilation, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate, Matrix.reindex_apply,
        Matrix.submatrix_apply, binomialDilationEquiv, binomialDilationIndex,
        packingTransfer, Matrix.fromBlocks, reenteredQuadraticH, h01]
  · cases i
    fin_cases j <;>
      simp [binomialSmallDilation, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate, Matrix.reindex_apply,
        Matrix.submatrix_apply, binomialDilationEquiv, binomialDilationIndex,
        packingTransfer, Matrix.fromBlocks, reenteredQuadraticC, h10]
  · cases i
    cases j
    simpa [binomialSmallDilation, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate, Matrix.reindex_apply,
      Matrix.submatrix_apply, binomialDilationEquiv, binomialDilationIndex,
      packingTransfer, Matrix.fromBlocks] using h11

end QuantumAlgorithmResearch.MultivarNorm
