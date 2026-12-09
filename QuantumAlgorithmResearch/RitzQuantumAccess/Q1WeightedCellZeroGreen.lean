import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellEnergy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Mean-zero Green matrix of the actual periodic weighted edge assembly

The regularization is by the Euclidean constant projector. Positivity of
the regularized original matrix follows from its cell assembly and the
existing unit-material Fourier theorem. No correct Green, inverse, kernel
or positive-definiteness promise is supplied as input.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.WeightedCellZeroGreen
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

noncomputable def constantProjector (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun _ _ => 1/(N : ℂ)

noncomputable def meanZeroProjector (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  1-constantProjector N

noncomputable def edge (N : ℕ) [NeZero N] (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  q1WeightedCellEdge N (fun c => (a c : ℂ))

noncomputable def green (N : ℕ) [NeZero N] (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (edge N a+constantProjector N)⁻¹-constantProjector N

theorem constantProjector_hermitian (N : ℕ) : (constantProjector N).IsHermitian := by
  ext i j
  simp [constantProjector,Matrix.conjTranspose_apply]

theorem constantProjector_idempotent (N : ℕ) [NeZero N] :
    constantProjector N*constantProjector N=constantProjector N := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  ext i j
  simp only [constantProjector,Matrix.mul_apply,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [hN]

theorem constantProjector_apply (N : ℕ) (v : Fin N → ℂ) :
    constantProjector N *ᵥ v=(fun _ => (1/(N : ℂ))*(∑ j, v j)) := by
  funext i
  simp only [constantProjector,Matrix.mulVec,dotProduct,Finset.mul_sum]

private theorem zero_fourier_entry (N : ℕ) [NeZero N] (i : Fin N) :
    QFTMatrix N i 0=(Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
  simp [q1_qft_character_entry]

/-- The projector is derived from the actual constant Fourier column. -/
theorem constantProjector_fourier (N : ℕ) [NeZero N] :
    QFTMatrix N * Matrix.diagonal (fun k : Fin N => if k=0 then (1 : ℂ) else 0) *
      (QFTMatrix N)ᴴ=constantProjector N := by
  have hsq : (Real.sqrt (N : ℝ) : ℂ)^2=(N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,constantProjector]
  rw [Finset.sum_eq_single (0 : Fin N)]
  · simp only [if_true,mul_one,zero_fourier_entry,Complex.star_def,map_inv₀,
      Complex.conj_ofReal]
    rw [←mul_inv,←pow_two,hsq]
    simp only [one_div]
  · intro k _ hk
    simp [hk]
  · simp

private theorem stiffness_pos (N : ℕ) [NeZero N] (k : Fin N) (hk : k≠0) :
    0<q1PeriodicStiffnessSymbol N k := by
  have hN : (0 : ℝ)<N := by exact_mod_cast NeZero.pos N
  have hcos := q1_alias_cos_sq_lt_one N k hk
  have hdiff : 0<1-q1PeriodicCos N k := by
    rw [q1_alias_cos_coarse]
    linarith
  exact mul_pos (mul_pos (by norm_num) hN) hdiff

private theorem reference_posDef (N : ℕ) [NeZero N] (ell : ℝ) (hell : 0<ell) :
    ((ell : ℂ) • q1WeightedCellEdge N (fun _ => 1)+constantProjector N).PosDef := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNr : (0 : ℝ)<N := by exact_mod_cast NeZero.pos N
  let d : Fin N → ℂ := fun k =>
    ((ell : ℂ)/(N : ℂ))*(q1PeriodicStiffnessSymbol N k : ℂ)+(if k=0 then 1 else 0)
  have hd : (Matrix.diagonal d).PosDef := by
    apply Matrix.PosDef.diagonal
    intro k
    by_cases hk : k=0
    · subst k
      simp [d,q1PeriodicStiffnessSymbol,q1PeriodicCos,q1PeriodicAngle]
    · have hp : 0<ell/(N : ℝ)*q1PeriodicStiffnessSymbol N k :=
        mul_pos (div_pos hell hNr) (stiffness_pos N k hk)
      have hpC : (0 : ℂ)<((ell : ℂ)/(N : ℂ))*(q1PeriodicStiffnessSymbol N k : ℂ) := by
        exact_mod_cast hp
      simpa only [d,if_neg hk,add_zero] using hpC
  have hunit : IsUnit (QFTMatrix N) :=
    ⟨⟨QFTMatrix N,(QFTMatrix N)ᴴ,(q1_grid_fourier_unitary N).2,
      (q1_grid_fourier_unitary N).1⟩,rfl⟩
  have hp := hd.mul_mul_conjTranspose_same
    (B := QFTMatrix N) (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
  have hdEq : Matrix.diagonal d=
      ((ell : ℂ)/(N : ℂ)) • Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ))+
        Matrix.diagonal (fun k : Fin N => if k=0 then (1 : ℂ) else 0) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [d]
    · simp [d,h]
  rw [hdEq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    ←(q1_grid_fourier_diagonal N).2.2.2,constantProjector_fourier,
    ←q1_weighted_cell_edge_unit N,smul_smul,div_mul_cancel₀ _ hN] at hp
  exact hp

private theorem edge_difference (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ) :
    q1WeightedCellEdge N (fun c => ((a c-ell : ℝ) : ℂ))=
      edge N a-(ell : ℂ) • q1WeightedCellEdge N (fun _ => 1) := by
  simp [edge,q1WeightedCellEdge,Complex.ofReal_sub,sub_smul,
    Finset.sum_sub_distrib,Finset.smul_sum]

/-- Actual positive cell values make the constant-regularized edge matrix
positive definite on the entire original register, including N=1. -/
theorem regularized_posDef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    (edge N a+constantProjector N).PosDef := by
  have hr := reference_posDef N ell hell
  have hd := q1_weighted_cell_edge_posSemidef N (fun c => a c-ell)
    (fun c => sub_nonneg.mpr (ha c))
  rw [edge_difference] at hd
  have h := hr.add_posSemidef hd
  convert h using 1
  abel

theorem regularized_isUnit (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    IsUnit (edge N a+constantProjector N) :=
  (regularized_posDef N a ell hell ha).isUnit

/-- This constant annihilation is inherited from the independently assembled
edge stencil, not postulated as a Green input. -/
theorem edge_mul_constantProjector (N : ℕ) [NeZero N] (a : Fin N → ℝ) :
    edge N a*constantProjector N=0 := by
  ext i j
  have h := congrFun (q1_weighted_cell_edge_constant (fun c => (a c : ℂ))) i
  simp only [Matrix.mulVec,dotProduct,mul_one,Pi.zero_apply] at h
  change (∑ k, q1WeightedCellEdge N (fun c => (a c : ℂ)) i k*(1/(N : ℂ)))=0
  rw [←Finset.sum_mul,h,zero_mul]

theorem constantProjector_mul_edge (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ha : ∀ c, 0≤a c) : constantProjector N*edge N a=0 := by
  have h := congrArg Matrix.conjTranspose (edge_mul_constantProjector N a)
  have he : (edge N a)ᴴ=edge N a := (q1_weighted_cell_edge_posSemidef N a ha).isHermitian.eq
  simpa only [Matrix.conjTranspose_mul,(constantProjector_hermitian N).eq,he,
    Matrix.conjTranspose_zero] using h

theorem regularized_inverse (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    (edge N a+constantProjector N)*(edge N a+constantProjector N)⁻¹=1 ∧
      (edge N a+constantProjector N)⁻¹*(edge N a+constantProjector N)=1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (regularized_isUnit N a ell hell ha)
  exact ⟨Matrix.mul_nonsing_inv _ hd,Matrix.nonsing_inv_mul _ hd⟩

theorem inverse_constantProjector (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    (edge N a+constantProjector N)⁻¹*constantProjector N=constantProjector N ∧
      constantProjector N*(edge N a+constantProjector N)⁻¹=constantProjector N := by
  have hinv := regularized_inverse N a ell hell ha
  have hAJ := edge_mul_constantProjector N a
  have hJA := constantProjector_mul_edge N a (fun c => hell.le.trans (ha c))
  have hJJ := constantProjector_idempotent N
  have hRJ : (edge N a+constantProjector N)*constantProjector N=constantProjector N := by
    rw [Matrix.add_mul,hAJ,hJJ,zero_add]
  have hJR : constantProjector N*(edge N a+constantProjector N)=constantProjector N := by
    rw [Matrix.mul_add,hJA,hJJ,zero_add]
  constructor
  · calc
      _ = (edge N a+constantProjector N)⁻¹*
          ((edge N a+constantProjector N)*constantProjector N) := by rw [hRJ]
      _ = constantProjector N := by rw [←Matrix.mul_assoc,hinv.2,Matrix.one_mul]
  · calc
      _ = (constantProjector N*(edge N a+constantProjector N))*
          (edge N a+constantProjector N)⁻¹ := by rw [hJR]
      _ = constantProjector N := by rw [Matrix.mul_assoc,hinv.1,Matrix.mul_one]

/-- The literal regularized inverse gives both mean-zero inverse identities
and kills constants on both sides. Ordinary inversion is used only on A+J. -/
theorem identities (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    edge N a*green N a=meanZeroProjector N ∧
      green N a*edge N a=meanZeroProjector N ∧
      green N a*constantProjector N=0 ∧ constantProjector N*green N a=0 := by
  have hinv := regularized_inverse N a ell hell ha
  have hJ := inverse_constantProjector N a ell hell ha
  have hAJ := edge_mul_constantProjector N a
  have hJA := constantProjector_mul_edge N a (fun c => hell.le.trans (ha c))
  have hJJ := constantProjector_idempotent N
  have hAR : edge N a*(edge N a+constantProjector N)⁻¹=1-constantProjector N := by
    apply (eq_sub_iff_add_eq).mpr
    simpa only [Matrix.add_mul,hJ.2] using hinv.1
  have hRA : (edge N a+constantProjector N)⁻¹*edge N a=1-constantProjector N := by
    apply (eq_sub_iff_add_eq).mpr
    simpa only [Matrix.mul_add,hJ.1] using hinv.2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [green,Matrix.mul_sub,hAJ,hAR,sub_zero,meanZeroProjector]
  · simp only [green,Matrix.sub_mul,hJA,hRA,sub_zero,meanZeroProjector]
  · simp only [green,Matrix.sub_mul,hJ.1,hJJ,sub_self]
  · simp only [green,Matrix.mul_sub,hJ.2,hJJ,sub_self]

theorem green_hermitian (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : (green N a).IsHermitian :=
  (regularized_posDef N a ell hell ha).isHermitian.inv.sub (constantProjector_hermitian N)

/-- The same concrete G satisfies all four Moore-Penrose identities. This
does not identify the singular ordinary inverse with a Green matrix. -/
theorem moore_penrose_identities (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    edge N a*green N a*edge N a=edge N a ∧
      green N a*edge N a*green N a=green N a ∧
      (edge N a*green N a).IsHermitian ∧ (green N a*edge N a).IsHermitian := by
  have h := identities N a ell hell ha
  have hJA := constantProjector_mul_edge N a (fun c => hell.le.trans (ha c))
  have hP : (meanZeroProjector N).IsHermitian :=
    Matrix.isHermitian_one.sub (constantProjector_hermitian N)
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.1]
    simp only [meanZeroProjector,Matrix.sub_mul,Matrix.one_mul,hJA,sub_zero]
  · rw [h.2.1]
    simp only [meanZeroProjector,Matrix.sub_mul,Matrix.one_mul,h.2.2.2,sub_zero]
  · rw [h.1]
    exact hP
  · rw [h.2.1]
    exact hP

/-- The actual positive weighted periodic edge kernel is precisely the
constant vectors, for every positive size and without a supplied kernel law. -/
theorem edge_kernel (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) (v : Fin N → ℂ) :
    edge N a *ᵥ v=0 ↔ ∃ c : ℂ, v=(fun _ => c) := by
  constructor
  · intro hv
    have hp : meanZeroProjector N *ᵥ v=0 := by
      rw [←(identities N a ell hell ha).2.1,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
    have hvJ : v=constantProjector N *ᵥ v := by
      apply sub_eq_zero.mp
      simpa only [meanZeroProjector,Matrix.sub_mulVec,Matrix.one_mulVec] using hp
    exact ⟨(1/(N : ℂ))*(∑ j, v j),hvJ.trans (constantProjector_apply N v)⟩
  · rintro ⟨c,rfl⟩
    have hc : (fun _ : Fin N => c)=c • (fun _ : Fin N => (1 : ℂ)) := by
      funext i
      simp
    rw [hc,Matrix.mulVec_smul]
    simp only [edge,q1_weighted_cell_edge_constant,smul_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess.WeightedCellZeroGreen
