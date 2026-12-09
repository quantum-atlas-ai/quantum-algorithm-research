import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurOriginalEnergy
set_option backward.isDefEq.respectTransparency false
/-! Exact original-fibre reference normalization. X contains the physical
reference mean, not its finite numerical proxy. The two inverse matrices
below are explicit diagonal matrices; no invertibility premise is supplied.
This file does not assert the Schur inverse or a new circuit corner. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootNormalizer
open Matrix
set_option autoImplicit false
open scoped Classical

abbrev Transverse (n : ℕ) := ShiftedSchurOriginalEnergy.Transverse n

noncomputable def sref (n : ℕ) (v : Transverse n) (k : Fin (2^n)) : ℝ :=
  ShiftedSchurFourierFactor.symbol (2^n)
    (ShiftedSchurEnergyEmbedding.endpointWeight n v.val.1 v.val.2)
    (ShiftedSchurEnergyEmbedding.edgeWeight n v.val.1 v.val.2) k

noncomputable def D (n : ℕ) (v : Transverse n) : Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  ShiftedSchurFourierFactor.normalizer (2^n)
    (ShiftedSchurEnergyEmbedding.endpointWeight n v.val.1 v.val.2)
    (ShiftedSchurEnergyEmbedding.edgeWeight n v.val.1 v.val.2)

noncomputable def A (n : ℕ) (v : Transverse n) : Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  Matrix.diagonal (fun k => (Real.sqrt (sref n v k) : ℂ))

noncomputable def X (n : ℕ) (v : Transverse n) : Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  Matrix.diagonal (fun k =>
    (ShiftedSchurReferenceRootPhysicalError.physicalMean n k v.val.1 v.val.2 : ℂ))

theorem scaled_tau_eq (n : ℕ) (v : Transverse n) :
    q1ShiftedSchurScaledTau 1
      (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) v.val.2 v.val.1)) =
      ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 := by
  simp only [q1ShiftedSchurScaledTau, ShiftedSchurEnergyEmbedding.transverseTau, mul_one]

/-- The physical root's reference symbol is the SAME actual energy symbol. -/
theorem symbol_eq_reference (n : ℕ) (v : Transverse n) (k : Fin (2^n)) :
    sref n v k = ShiftedSchurReferenceRootRatio.referenceSymbol 1
      (q1PeriodicCos (2^n) k)
      (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) v.val.2 v.val.1)) := by
  simp only [sref, ShiftedSchurFourierFactor.symbol,
    ShiftedSchurEnergyEmbedding.endpointWeight, ShiftedSchurEnergyEmbedding.edgeWeight,
    ShiftedSchurReferenceRootRatio.referenceSymbol, scaled_tau_eq, div_one]

theorem sref_pos (n : ℕ) (v : Transverse n) (k : Fin (2^n)) : 0 < sref n v k := by
  have ht := ShiftedSchurEnergyEmbedding.transverseTau_pos n v.val.1 v.val.2 v.property
  apply ShiftedSchurFourierFactor.symbol_pos
  · dsimp only [ShiftedSchurEnergyEmbedding.endpointWeight]
    positivity
  · dsimp only [ShiftedSchurEnergyEmbedding.edgeWeight]
    positivity

theorem D_adjoint (n : ℕ) (v : Transverse n) : (D n v)ᴴ = D n v := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [D, ShiftedSchurFourierFactor.normalizer]
  · simp [D, ShiftedSchurFourierFactor.normalizer, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem A_mul_D (n : ℕ) (v : Transverse n) : A n v * D n v = 1 := by
  change Matrix.diagonal (fun k => (Real.sqrt (sref n v k) : ℂ)) *
    Matrix.diagonal (fun k => (Real.sqrt (sref n v k) : ℂ)⁻¹) = 1
  rw [Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases h : i=j
  · subst j
    have hn : (Real.sqrt (sref n v i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (sref_pos n v i)).ne'
    simp only [Matrix.diagonal_apply, if_true, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hn
  · simp [h]

theorem D_mul_A (n : ℕ) (v : Transverse n) : D n v * A n v = 1 := by
  change Matrix.diagonal (fun k => (Real.sqrt (sref n v k) : ℂ)⁻¹) *
    Matrix.diagonal (fun k => (Real.sqrt (sref n v k) : ℂ)) = 1
  rw [Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases h : i=j
  · subst j
    have hn : (Real.sqrt (sref n v i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (sref_pos n v i)).ne'
    simp only [Matrix.diagonal_apply, if_true, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ hn
  · simp [h]

theorem physical_value (n : ℕ) (v : Transverse n) (k : Fin (2^n)) :
    (ShiftedSchurReferenceRootPhysicalError.physicalMean n k v.val.1 v.val.2 : ℂ) =
      ((Real.sqrt (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2) / 2 : ℝ) : ℂ) *
        (Real.sqrt (sref n v k) : ℂ)⁻¹ := by
  have ht := ShiftedSchurEnergyEmbedding.transverseTau_pos n v.val.1 v.val.2 v.property
  unfold ShiftedSchurReferenceRootPhysicalError.physicalMean
  dsimp only
  rw [←symbol_eq_reference n v k, scaled_tau_eq n v, Real.sqrt_div ht.le]
  push_cast
  ring

/-- Exact physical reference-root diagonal, with the original normalizer
on the original full longitudinal fibre, including k=0. -/
theorem X_eq_scaled_D (n : ℕ) (v : Transverse n) :
    X n v = ((Real.sqrt (ShiftedSchurEnergyEmbedding.transverseTau
      n v.val.1 v.val.2) / 2 : ℝ) : ℂ) • D n v := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [X, D, ShiftedSchurFourierFactor.normalizer,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, if_true]
    exact physical_value n v i
  · simp [X, D, ShiftedSchurFourierFactor.normalizer,
      Matrix.smul_apply, h]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootNormalizer
