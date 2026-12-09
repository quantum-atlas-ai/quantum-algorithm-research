import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellHarmonic
set_option backward.isDefEq.respectTransparency false
/-! Actual coarse Gram, its physical ordinary inverse,
and the ordered five-term identity for the original paired Ritz correction.
No inverse oracle or correct-coarse-matrix promise is supplied. The identity
uses full positive-shift inverses; the final Ritz subtraction can cancel
constants. The zero-shift Green, original
outer physical scale, native corners, masks, banks and fees remain separate. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped ComplexOrder
set_option autoImplicit false

/-- Original interpolation compresses the original assembled fine pencil. -/
noncomputable def q1PairedCellCoarseGram (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (q1PairedCellParityTransfer N)ᴴ * q1PairedCellParityPencil N a tau *
    q1PairedCellParityTransfer N

/-- Ordered coupling product. It is a Hermitian Gram for positive real
material; its generic complex definition does not assert positivity. -/
noncomputable def q1PairedCellCouplingGram (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  q1CoarseCellCoupling N a * (q1CoarseCellDiagonal N a)⁻¹ *
    (q1CoarseCellCoupling N a)ᴴ

/-- Real positive material and positive shift make the original coarse Gram
positive on the full coarse space; this is derived from actual Galerkin and
cell energy, not assumed from the word 'coarse'. -/
theorem q1_paired_cell_coarse_gram_posDef (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
    (ha : ∀ c, ell ≤ a c) :
    (q1PairedCellCoarseGram N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef := by
  unfold q1PairedCellCoarseGram
  rw [q1_paired_cell_parity_coarse]
  have hL := q1_weighted_cell_edge_posSemidef N a
    (fun c => hell.le.trans (ha c))
  have hM := q1_weighted_cell_mass_posDef N a ell hell ha
  have hhalf : (0 : ℂ) ≤ 1/2 := by
    have hh := Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1/2 by norm_num)
    push_cast at hh
    exact hh
  have htwo : (0 : ℂ) < 2*(tau : ℂ) := by
    exact_mod_cast (show (0 : ℝ) < 2*tau by positivity)
  exact Matrix.PosDef.posSemidef_add (hL.smul hhalf) (hM.smul htwo)

/-- The ordinary inverse of the actual coarse Gram exists. -/
theorem q1_paired_cell_coarse_gram_isUnit (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
    (ha : ∀ c, ell ≤ a c) :
    IsUnit (q1PairedCellCoarseGram N (fun c => (a c : ℂ)) (tau : ℂ)) :=
  (q1_paired_cell_coarse_gram_posDef N a ell tau hell htau ha).isUnit

/-- Resolvent in its true order. The inputs are physical inequalities,
and both inverse-unit facts come from the actual matrices. -/
theorem q1_paired_cell_coarse_schur_resolvent (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
    (ha : ∀ c, ell ≤ a c) :
    let ac : Fin N → ℂ := fun c => (a c : ℂ)
    let t : ℂ := (tau : ℂ)
    let S := q1PairedCellSchur N ac t
    let C := q1PairedCellCoarseGram N ac t
    S⁻¹-C⁻¹ = (t^2/(8*(1+t/3))) •
      (S⁻¹*q1PairedCellCouplingGram N ac*C⁻¹) := by
  let ac : Fin N → ℂ := fun c => (a c : ℂ)
  let t : ℂ := (tau : ℂ)
  let S := q1PairedCellSchur N ac t
  let C := q1PairedCellCoarseGram N ac t
  change S⁻¹-C⁻¹ = (t^2/(8*(1+t/3))) •
    (S⁻¹*q1PairedCellCouplingGram N ac*C⁻¹)
  have han (c : Fin N) : ac c ≠ 0 := by
    change (a c : ℂ) ≠ 0
    exact_mod_cast (hell.trans_le (ha c)).ne'
  have ht : 1+t/3 ≠ 0 := by
    change (1 : ℂ)+(tau : ℂ)/3 ≠ 0
    exact_mod_cast (show (1 : ℝ)+tau/3 ≠ 0 by positivity)
  have hC : C = S + (t^2/(8*(1+t/3))) • q1PairedCellCouplingGram N ac := by
    simpa only [C,S,ac,t,q1PairedCellCoarseGram,q1PairedCellCouplingGram,
      q1_coarse_cell_coupling_real_adjoint] using
      q1_paired_cell_coarse_schur_difference N ac t han ht
  have hdifference : C-S = (t^2/(8*(1+t/3))) • q1PairedCellCouplingGram N ac := by
    rw [hC]
    abel
  have hSunit : IsUnit S :=
    (q1_paired_cell_schur_posDef N a ell tau hell htau ha).isUnit
  have hCunit : IsUnit C := q1_paired_cell_coarse_gram_isUnit N a ell tau hell htau ha
  have hiff : IsUnit S ↔ IsUnit C := ⟨fun _ => hCunit,fun _ => hSunit⟩
  rw [Matrix.inv_sub_inv hiff,hdifference]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

/-- Original paired coarse Ritz correction in positive-shift ordinary
inverse coordinates. This definition does not identify a tau-zero Green. -/
noncomputable def q1PairedCellRitzCorrection (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (q1PairedCellParityPencil N a tau)⁻¹ -
    q1PairedCellParityTransfer N * (q1PairedCellCoarseGram N a tau)⁻¹ *
      (q1PairedCellParityTransfer N)ᴴ

/-- Ordered five terms for the original correction. The true coarse Gram,
original X, explicit K/Z and actual odd block are retained. This theorem
does not exchange any material diagonal, inverse, or coupling factors. -/
theorem q1_paired_cell_ritz_ordered_five_terms (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
    (ha : ∀ c, ell ≤ a c) :
    let ac : Fin N → ℂ := fun c => (a c : ℂ)
    let t : ℂ := (tau : ℂ)
    let K := q1PairedCellHarmonic N ac t
    let Z := q1PairedCellHarmonicCorrection N ac t
    let Q := q1PairedCellOddInjection N
    let S := q1PairedCellSchur N ac t
    let C := q1PairedCellCoarseGram N ac t
    let O := q1PairedCellOddBlock N ac t
    let G := q1PairedCellCouplingGram N ac
    q1PairedCellRitzCorrection N ac t =
      Q*O⁻¹*Qᴴ + (t^2/(8*(1+t/3))) • (K*S⁻¹*G*C⁻¹*Kᴴ) -
        t • (K*C⁻¹*Zᴴ*Qᴴ) - t • (Q*Z*C⁻¹*Kᴴ) -
        t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ) := by
  let ac : Fin N → ℂ := fun c => (a c : ℂ)
  let t : ℂ := (tau : ℂ)
  let F := q1PairedCellParityPencil N ac t
  let X := q1PairedCellParityTransfer N
  let K := q1PairedCellHarmonic N ac t
  let Z := q1PairedCellHarmonicCorrection N ac t
  let Q := q1PairedCellOddInjection N
  let S := q1PairedCellSchur N ac t
  let C := q1PairedCellCoarseGram N ac t
  let O := q1PairedCellOddBlock N ac t
  let G := q1PairedCellCouplingGram N ac
  let alpha := t^2/(8*(1+t/3))
  change F⁻¹-X*C⁻¹*Xᴴ =
    Q*O⁻¹*Qᴴ + alpha • (K*S⁻¹*G*C⁻¹*Kᴴ) -
      t • (K*C⁻¹*Zᴴ*Qᴴ) - t • (Q*Z*C⁻¹*Kᴴ) -
      t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ)
  have han (c : Fin N) : ac c ≠ 0 := by
    change (a c : ℂ) ≠ 0
    exact_mod_cast (hell.trans_le (ha c)).ne'
  have ht : 1+t/3 ≠ 0 := by
    change (1 : ℂ)+(tau : ℂ)/3 ≠ 0
    exact_mod_cast (show (1 : ℝ)+tau/3 ≠ 0 by positivity)
  have htstar : star t = t := by dsimp [t]; simp
  have hX : X = K+t • (Q*Z) := q1_paired_cell_transfer_harmonic N ac t han ht
  have hF : F⁻¹ = K*S⁻¹*Kᴴ+Q*O⁻¹*Qᴴ :=
    q1_paired_cell_physical_harmonic_inverse N a ell tau hell htau ha
  have hR : S⁻¹-C⁻¹ = alpha • (S⁻¹*G*C⁻¹) :=
    q1_paired_cell_coarse_schur_resolvent N a ell tau hell htau ha
  have hKS : K*S⁻¹*Kᴴ-K*C⁻¹*Kᴴ = alpha • (K*S⁻¹*G*C⁻¹*Kᴴ) := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub,hR]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hexpand : X*C⁻¹*Xᴴ = K*C⁻¹*Kᴴ +
      t • (K*C⁻¹*Zᴴ*Qᴴ) + t • (Q*Z*C⁻¹*Kᴴ) +
      t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ) := by
    rw [hX]
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,htstar,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,Matrix.mul_assoc,pow_two]
    abel
  rw [hF,hexpand]
  calc
    (K*S⁻¹*Kᴴ+Q*O⁻¹*Qᴴ) -
        (K*C⁻¹*Kᴴ+t • (K*C⁻¹*Zᴴ*Qᴴ)+t • (Q*Z*C⁻¹*Kᴴ)+
          t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ)) =
        Q*O⁻¹*Qᴴ+(K*S⁻¹*Kᴴ-K*C⁻¹*Kᴴ)-t • (K*C⁻¹*Zᴴ*Qᴴ)-
          t • (Q*Z*C⁻¹*Kᴴ)-t^2 • (Q*Z*C⁻¹*Zᴴ*Qᴴ) := by abel
    _ = _ := by rw [hKS]

end QuantumAlgorithmResearch.RitzQuantumAccess
