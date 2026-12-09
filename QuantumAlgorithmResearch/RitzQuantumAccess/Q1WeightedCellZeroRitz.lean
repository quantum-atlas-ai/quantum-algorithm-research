import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellZeroGreen
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellRitzCorrection
set_option backward.isDefEq.respectTransparency false
/-!
# Original paired zero-shift Ritz correction

The fine Green matrix comes from the actual natural-order weighted edge
assembly. Parity is only an explicit reindexing used in the proof. The coarse
Green is twice the Green of the original coarse edge assembly. This file
does not reinterpret the positive-shift ordinary-inverse Ritz definition.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.WeightedCellZeroRitz
open Matrix
open scoped Classical BigOperators ComplexOrder
set_option autoImplicit false

abbrev Parity (N : ℕ) := Fin N ⊕ Fin N
def paired {N : ℕ} (a : Fin N → ℝ) : Fin (2*N) → ℝ := fun t => a (q1CoarseFloor t)
noncomputable def F (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  q1PairedCellParityPencil N (fun c => (a c : ℂ)) 0
noncomputable def X (N : ℕ) := q1PairedCellParityTransfer N
noncomputable def C (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  q1PairedCellCoarseGram N (fun c => (a c : ℂ)) 0
noncomputable def Gf (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  (WeightedCellZeroGreen.green (2*N) (paired a)).submatrix
    (q1CellParityEquiv N) (q1CellParityEquiv N)
noncomputable def Gc (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  (2 : ℂ) • WeightedCellZeroGreen.green N a
noncomputable def Jf (N : ℕ) :=
  (WeightedCellZeroGreen.constantProjector (2*N)).submatrix
    (q1CellParityEquiv N) (q1CellParityEquiv N)
noncomputable def Pf (N : ℕ) :=
  (WeightedCellZeroGreen.meanZeroProjector (2*N)).submatrix
    (q1CellParityEquiv N) (q1CellParityEquiv N)
noncomputable def E (N : ℕ) : Matrix (Parity N) (Fin N) ℂ := Matrix.fromRows 1 0
noncomputable def O (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  q1PairedCellOddBlock N (fun c => (a c : ℂ)) 0

/-- Original natural-order odd-node injection, transported by the actual
child/parity equivalence rather than defined from the desired correction. -/
noncomputable def naturalOdd (N : ℕ) : Matrix (Fin (2*N)) (Fin N) ℂ :=
  (q1PairedCellOddInjection N).submatrix (q1CellParityEquiv N).symm id

theorem naturalOdd_even (N : ℕ) (c j : Fin N) :
    naturalOdd N (q1CellChildEquiv N (c,0)) j=0 := by
  change naturalOdd N (q1CellParityEquiv N (Sum.inl c)) j=0
  simp [naturalOdd,q1PairedCellOddInjection]

theorem naturalOdd_odd (N : ℕ) (c j : Fin N) :
    naturalOdd N (q1CellChildEquiv N (c,1)) j=if c=j then 1 else 0 := by
  change naturalOdd N (q1CellParityEquiv N (Sum.inr c)) j=_
  simp [naturalOdd,q1PairedCellOddInjection,Matrix.one_apply]

theorem fine_source (N : ℕ) [NeZero N] (a : Fin N → ℝ) :
    F N a=(WeightedCellZeroGreen.edge (2*N) (paired a)).submatrix
      (q1CellParityEquiv N) (q1CellParityEquiv N) := by
  simp [F,q1PairedCellParityPencil,q1PairedCellPencil,WeightedCellZeroGreen.edge,paired]

theorem coarse_source (N : ℕ) [NeZero N] (a : Fin N → ℝ) :
    C N a=(1/2 : ℂ) • WeightedCellZeroGreen.edge N a := by
  unfold C q1PairedCellCoarseGram
  rw [q1_paired_cell_parity_coarse]
  simp [WeightedCellZeroGreen.edge]

/-- The same coarse operator is obtained directly in natural nodal order. -/
theorem natural_coarse_source (N : ℕ) [NeZero N] (a : Fin N → ℝ) :
    (q1GridInterpolation N)ᴴ*WeightedCellZeroGreen.edge (2*N) (paired a)*
      q1GridInterpolation N=(1/2 : ℂ) • WeightedCellZeroGreen.edge N a := by
  have h := q1_weighted_cell_pencil_galerkin N (fun c => (a c : ℂ)) 0
  simpa only [zero_smul,add_zero,mul_zero,WeightedCellZeroGreen.edge,paired] using h

theorem fine_identities (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    F N a*Gf N a=Pf N ∧ Gf N a*F N a=Pf N ∧
      Gf N a*Jf N=0 ∧ Jf N*Gf N a=0 ∧ Gf N a*F N a*Gf N a=Gf N a := by
  have h := WeightedCellZeroGreen.identities (2*N) (paired a) ell hell
    (fun t => ha (q1CoarseFloor t))
  have hm := WeightedCellZeroGreen.moore_penrose_identities (2*N) (paired a) ell hell
    (fun t => ha (q1CoarseFloor t))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fine_source,Gf,Matrix.submatrix_mul_equiv,h.1]
    rfl
  · rw [fine_source,Gf,Matrix.submatrix_mul_equiv,h.2.1]
    rfl
  · rw [Gf,Jf,Matrix.submatrix_mul_equiv,h.2.2.1]
    rfl
  · rw [Gf,Jf,Matrix.submatrix_mul_equiv,h.2.2.2]
    rfl
  · rw [fine_source,Gf,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,hm.2.1]

theorem coarse_identities (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    C N a*Gc N a=WeightedCellZeroGreen.meanZeroProjector N ∧
      Gc N a*C N a=WeightedCellZeroGreen.meanZeroProjector N ∧
      Gc N a*WeightedCellZeroGreen.constantProjector N=0 ∧
      WeightedCellZeroGreen.constantProjector N*Gc N a=0 ∧
      C N a*Gc N a*C N a=C N a := by
  have h := WeightedCellZeroGreen.identities N a ell hell ha
  have hm := WeightedCellZeroGreen.moore_penrose_identities N a ell hell ha
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [coarse_source,Gc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.1]
  · norm_num [coarse_source,Gc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.2.1]
  · simp only [Gc,Matrix.smul_mul,h.2.2.1,smul_zero]
  · simp only [Gc,Matrix.mul_smul,h.2.2.2,smul_zero]
  · norm_num [coarse_source,Gc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hm.1]

private theorem a_ne (N : ℕ) (a : Fin N → ℝ) (ell : ℝ)
    (hell : 0<ell) (ha : ∀ c, ell≤a c) : ∀ c, (a c : ℂ)≠0 := by
  intro c
  exact_mod_cast (hell.trans_le (ha c)).ne'

private theorem fine_hermitian (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : (F N a).IsHermitian := by
  rw [fine_source]
  exact (q1_weighted_cell_edge_posSemidef (2*N) (paired a)
    (fun t => hell.le.trans (ha (q1CoarseFloor t)))).isHermitian.submatrix _

private theorem coarse_hermitian (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : (C N a).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul (X N) (fine_hermitian N a ell hell ha)

private theorem coarse_schur (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    C N a=q1PairedCellSchur N (fun c => (a c : ℂ)) 0 := by
  have h := q1_paired_cell_coarse_schur_difference N (fun c => (a c : ℂ)) 0
    (a_ne N a ell hell ha) (by norm_num)
  simpa only [C,q1PairedCellCoarseGram,zero_pow (by decide : (2 : ℕ)≠0),
    zero_div,zero_smul,add_zero] using h

private theorem fine_transfer (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : F N a*X N=E N*C N a := by
  have hx := q1_paired_cell_transfer_harmonic N (fun c => (a c : ℂ)) 0
    (a_ne N a ell hell ha) (by norm_num)
  simp only [zero_smul,add_zero] at hx
  have h := q1_paired_cell_harmonic_action N (fun c => (a c : ℂ)) 0
    (a_ne N a ell hell ha) (by norm_num)
  rw [←hx,←coarse_schur N a ell hell ha] at h
  simpa only [F,X,E,Matrix.fromRows_mul,Matrix.one_mul,Matrix.zero_mul] using h

private theorem odd_inverse (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    (O N a)⁻¹=Matrix.diagonal (fun c => (1/(2*(a c : ℂ)))) := by
  have hO : O N a=Matrix.diagonal (fun c => 2*(a c : ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [O,q1_paired_cell_odd_block,q1CoarseCellDiagonal]
    · simp [O,q1_paired_cell_odd_block,q1CoarseCellDiagonal,h]
  apply Matrix.inv_eq_right_inv
  rw [hO,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext c
  field_simp [a_ne N a ell hell ha c]

/-- Actual Schur square completion needs only the odd-block inverse; the
coarse block may be singular. -/
private theorem schur_completion (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    F N a=E N*C N a*(E N)ᴴ+
      (F N a*q1PairedCellOddInjection N)*(O N a)⁻¹*
        ((q1PairedCellOddInjection N)ᴴ*F N a) := by
  let A := (F N a).toBlocks₁₁
  let B := (F N a).toBlocks₁₂
  let D := (F N a).toBlocks₂₁
  have hF : Matrix.fromBlocks A B D (O N a)=F N a := Matrix.fromBlocks_toBlocks _
  have hC : C N a=A-B*(O N a)⁻¹*D := coarse_schur N a ell hell ha
  have hunit := q1_paired_cell_odd_block_isUnit N (fun c => (a c : ℂ)) 0
    (a_ne N a ell hell ha) (by norm_num)
  have hd := (Matrix.isUnit_iff_isUnit_det (O N a)).mp hunit
  have hOO : O N a*(O N a)⁻¹=1 := Matrix.mul_nonsing_inv _ hd
  have hOiO : (O N a)⁻¹*O N a=1 := Matrix.nonsing_inv_mul _ hd
  rw [hC,←hF]
  simp only [E,q1PairedCellOddInjection,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.fromBlocks_mul_fromRows,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromRows_mul,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    zero_add,hOO,Matrix.mul_assoc]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks,Matrix.add_apply,Matrix.sub_apply,sub_add_cancel,hOiO]

noncomputable def Z (N : ℕ) [NeZero N] (a : Fin N → ℝ) :=
  X N*Gc N a*(X N)ᴴ+
    q1PairedCellOddInjection N*(O N a)⁻¹*(q1PairedCellOddInjection N)ᴴ

/-- The generalized-inverse equation for the actual singular F, derived from the actual
Schur blocks and the independently constructed coarse Green. -/
theorem actual_reflexive (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : F N a*Z N a*F N a=F N a := by
  have hFX := fine_transfer N a ell hell ha
  have hXF : (X N)ᴴ*F N a=C N a*(E N)ᴴ := by
    have h := congrArg Matrix.conjTranspose hFX
    simpa only [Matrix.conjTranspose_mul,(fine_hermitian N a ell hell ha).eq,
      (coarse_hermitian N a ell hell ha).eq] using h
  have hfirst : F N a*(X N*Gc N a*(X N)ᴴ)*F N a=E N*C N a*(E N)ᴴ := by
    calc
      _ = (F N a*X N)*Gc N a*((X N)ᴴ*F N a) := by simp only [Matrix.mul_assoc]
      _ = (E N*C N a)*Gc N a*(C N a*(E N)ᴴ) := by rw [hFX,hXF]
      _ = E N*(C N a*Gc N a*C N a)*(E N)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(coarse_identities N a ell hell ha).2.2.2.2]
  rw [Z,Matrix.mul_add,Matrix.add_mul,hfirst]
  simpa only [Matrix.mul_assoc] using (schur_completion N a ell hell ha).symm

theorem projected_reflexive (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) : Pf N*Z N a*Pf N=Gf N a := by
  have h := fine_identities N a ell hell ha
  calc
    _ = (Gf N a*F N a)*Z N a*(F N a*Gf N a) := by rw [h.1,h.2.1]
    _ = Gf N a*(F N a*Z N a*F N a)*Gf N a := by simp only [Matrix.mul_assoc]
    _ = Gf N a*F N a*Gf N a := by rw [actual_reflexive N a ell hell ha]
    _ = Gf N a := h.2.2.2.2

private theorem transfer_row_sum (N : ℕ) [NeZero N] (i : Parity N) :
    ∑ j, X N i j=1 := by
  change (∑ j, q1GridInterpolation N (q1CellParityEquiv N i) j)=1
  have h := q1_grid_interpolation_apply (fun _ : Fin N => (1 : ℂ)) (q1CellParityEquiv N i)
  simp only [Matrix.mulVec,dotProduct,mul_one] at h
  split_ifs at h <;> simpa using h

private theorem transfer_column_sum (N : ℕ) [NeZero N] (j : Fin N) :
    ∑ i, X N i j=2 := by
  have hX := q1_paired_cell_transfer_blocks N (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)
  simp only [q1CoarseCellDiagonal,Matrix.diagonal_one,inv_one,Matrix.one_mul] at hX
  have hB : ∑ c, q1CoarseCellCoupling N (fun _ => (1 : ℂ)) j c=2 := by
    norm_num [q1CoarseCellCoupling,Finset.sum_add_distrib]
  rw [X,hX,Fintype.sum_sum_type]
  simp only [Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,
    Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
  rw [←Finset.mul_sum,hB]
  norm_num [Matrix.one_apply]

theorem transfer_projector (N : ℕ) [NeZero N] :
    Pf N*X N=X N*WeightedCellZeroGreen.meanZeroProjector N := by
  have hN : (N : ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hJ : Jf N*X N=X N*WeightedCellZeroGreen.constantProjector N := by
    ext i j
    change (∑ k, (1/((2*N : ℕ) : ℂ))*X N k j)=
      (∑ k, X N i k*(1/(N : ℂ)))
    rw [←Finset.mul_sum,←Finset.sum_mul,transfer_column_sum,transfer_row_sum]
    push_cast
    field_simp [hN]
  have hP : Pf N=1-Jf N := by
    simp only [Pf,Jf,WeightedCellZeroGreen.meanZeroProjector,
      Matrix.submatrix_sub,Pi.sub_apply,Matrix.submatrix_one_equiv]
  rw [hP,WeightedCellZeroGreen.meanZeroProjector,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,hJ]

private theorem projected_coarse (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    Pf N*(X N*Gc N a*(X N)ᴴ)*Pf N=X N*Gc N a*(X N)ᴴ := by
  let Pc := WeightedCellZeroGreen.meanZeroProjector N
  have hc := coarse_identities N a ell hell ha
  have hPc : Pc.IsHermitian := Matrix.isHermitian_one.sub
    (WeightedCellZeroGreen.constantProjector_hermitian N)
  have hPf : (Pf N).IsHermitian :=
    (Matrix.isHermitian_one.sub (WeightedCellZeroGreen.constantProjector_hermitian (2*N))).submatrix _
  have hX : Pf N*X N=X N*Pc := transfer_projector N
  have hXt : (X N)ᴴ*Pf N=Pc*(X N)ᴴ := by
    have h := congrArg Matrix.conjTranspose hX
    simpa only [Matrix.conjTranspose_mul,hPc.eq,hPf.eq] using h
  have hcg : Pc*Gc N a*Pc=Gc N a := by
    simp only [Pc,WeightedCellZeroGreen.meanZeroProjector,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hc.2.2.1,hc.2.2.2.1,
      sub_zero]
  calc
    _ = (Pf N*X N)*Gc N a*((X N)ᴴ*Pf N) := by simp only [Matrix.mul_assoc]
    _ = (X N*Pc)*Gc N a*(Pc*(X N)ᴴ) := by rw [hX,hXt]
    _ = X N*(Pc*Gc N a*Pc)*(X N)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcg]

/-- Complete original paired zero-shift Ritz difference in actual parity
coordinates. Neither fine nor coarse singular ordinary inverse is used. -/
theorem parity_correction (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    Gf N a-X N*Gc N a*(X N)ᴴ=
      Pf N*(q1PairedCellOddInjection N*
        Matrix.diagonal (fun c => (1/(2*(a c : ℂ))))*(q1PairedCellOddInjection N)ᴴ)*Pf N := by
  have h := projected_reflexive N a ell hell ha
  rw [Z,Matrix.mul_add,Matrix.add_mul,projected_coarse N a ell hell ha] at h
  rw [odd_inverse N a ell hell ha] at h
  rw [←h]
  abel

private theorem transport_sandwich (N : ℕ) (T : Matrix (Fin (2*N)) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    (T*D*Tᴴ).submatrix (q1CellParityEquiv N) (q1CellParityEquiv N)=
      T.submatrix (q1CellParityEquiv N) id*D*
        (T.submatrix (q1CellParityEquiv N) id)ᴴ := by
  rw [Matrix.submatrix_mul _ _ (q1CellParityEquiv N) id (q1CellParityEquiv N)
    Function.bijective_id,
    Matrix.submatrix_mul _ _ (q1CellParityEquiv N) id id Function.bijective_id]
  simp only [Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]

/-- The same identity back on the original natural-order nodal register.
The left side is built from the actual assembled fine/coarse Green matrices
and the original geometric interpolation, independently of the right side. -/
theorem natural_correction (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell : ℝ) (hell : 0<ell) (ha : ∀ c, ell≤a c) :
    WeightedCellZeroGreen.green (2*N) (paired a)-
        q1GridInterpolation N*Gc N a*(q1GridInterpolation N)ᴴ=
      WeightedCellZeroGreen.meanZeroProjector (2*N)*
        (naturalOdd N*Matrix.diagonal (fun c => (1/(2*(a c : ℂ))))*(naturalOdd N)ᴴ)*
          WeightedCellZeroGreen.meanZeroProjector (2*N) := by
  have hQ : (naturalOdd N).submatrix (q1CellParityEquiv N) id=q1PairedCellOddInjection N := by
    ext i j
    simp [naturalOdd]
  have h := parity_correction N a ell hell ha
  have ht :
      (WeightedCellZeroGreen.green (2*N) (paired a)-
        q1GridInterpolation N*Gc N a*(q1GridInterpolation N)ᴴ).submatrix
          (q1CellParityEquiv N) (q1CellParityEquiv N)=
      (WeightedCellZeroGreen.meanZeroProjector (2*N)*
        (naturalOdd N*Matrix.diagonal (fun c => (1/(2*(a c : ℂ))))*(naturalOdd N)ᴴ)*
          WeightedCellZeroGreen.meanZeroProjector (2*N)).submatrix
            (q1CellParityEquiv N) (q1CellParityEquiv N) := by
    simp only [Matrix.submatrix_sub,Pi.sub_apply]
    rw [transport_sandwich,
      Matrix.submatrix_mul _ _ (q1CellParityEquiv N) (q1CellParityEquiv N)
        (q1CellParityEquiv N) (q1CellParityEquiv N).bijective,
      Matrix.submatrix_mul _ _ (q1CellParityEquiv N) (q1CellParityEquiv N)
        (q1CellParityEquiv N) (q1CellParityEquiv N).bijective,
      transport_sandwich,hQ]
    exact h
  ext i j
  obtain ⟨s,rfl⟩ := (q1CellParityEquiv N).surjective i
  obtain ⟨t,rfl⟩ := (q1CellParityEquiv N).surjective j
  exact congrFun (congrFun ht s) t

end QuantumAlgorithmResearch.RitzQuantumAccess.WeightedCellZeroRitz
