module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSource
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! # Population invariance of the actual complete monomial source

The complete thermal factor of a diagonal matrix unit is supported only at
the transition's output coordinate.  For a row/column one-sparse proposal,
an off-diagonal input cannot reach that same active output.  This proves
both population/coherence cross blocks vanish before the source weights
are summed.  The statement therefore allows arbitrary real kernels,
complex amplitudes, repeated frequencies and non-Hermitian proposals.

When the kernel is one at zero, diagonal embedding intertwines the complete
parent with the existing common population compression.  Its eigenvectors
are consequently genuine complete-space eigenvectors; no comparison with
the slowest coherence mode is asserted here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- Two active entries in the same row have the same column. -/
theorem fullMatrixOneSparse_row_unique {A : Operator D}
    (hA : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A) {i j k : Fin D}
    (hj : A i j ≠ 0) (hk : A i k ≠ 0) : j = k := by
  obtain ⟨t, ht⟩ := hA.1 i
  have hjt : j = t := by
    by_contra h
    exact hj (ht j h)
  have hkt : k = t := by
    by_contra h
    exact hk (ht k h)
  exact hjt.trans hkt.symm

/-- Two active entries in the same column have the same row. -/
theorem fullMatrixOneSparse_col_unique {A : Operator D}
    (hA : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A) {i j k : Fin D}
    (hi : A i k ≠ 0) (hj : A j k ≠ 0) : i = j := by
  obtain ⟨t, ht⟩ := hA.2 k
  have hit : i = t := by
    by_contra h
    exact hi (ht i h)
  have hjt : j = t := by
    by_contra h
    exact hj (ht j h)
  exact hit.trans hjt.symm

/-- A diagonal input column of a single actual factor only has the
transition coordinate in its output support. -/
theorem fullFactorMatrix_diagonal_output_support (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (a r : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (i : Fin D) (hra : r ≠ a) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a r (i, i) = 0 := by
  by_cases hr : r.1 = a.1
  · have hc : r.2 ≠ a.2 := fun h => hra (Prod.ext hr h)
    have hleft : ¬(a.2 = i ∧ r.2 = i) := by
      rintro ⟨ha, hri⟩
      exact hc (hri.trans ha.symm)
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hr, hc, hleft]
  · have hright : ¬(r.1 = i ∧ a.1 = i) := by
      rintro ⟨hri, ha⟩
      exact hr (hri.trans ha.symm)
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hr, hright]

/-- The output equal to the transition itself cannot receive a coherence
input, irrespective of its scalar amplitude. -/
theorem fullFactorMatrix_transition_coherence (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (a q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hq : q.1 ≠ q.2) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a a q = 0 := by
  have hleft : ¬(a.2 = q.1 ∧ a.2 = q.2) := by
    rintro ⟨h1, h2⟩
    exact hq (h1.symm.trans h2)
  have hright : ¬(a.1 = q.1 ∧ a.1 = q.2) := by
    rintro ⟨h1, h2⟩
    exact hq (h1.symm.trans h2)
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hleft, hright]

/-- In a one-sparse proposal, any coherence input is excluded from every
active transition output.  No adjoint closure of the proposal is needed. -/
theorem fullFactorMatrix_monomial_active_coherence (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (hA : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A)
    (a b q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (ha : A a.1 a.2 ≠ 0) (hq : q.1 ≠ q.2) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b a q = 0 := by
  by_cases hb : A b.1 b.2 = 0
  · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hb]
  by_cases hab : a = b
  · subst b
    exact fullFactorMatrix_transition_coherence lam β A a q hq
  have hrow : a.1 ≠ b.1 := by
    intro he
    have ha' : A b.1 a.2 ≠ 0 := by simpa only [he] using ha
    exact hab (Prod.ext he (fullMatrixOneSparse_row_unique hA ha' hb))
  have hcol : a.2 ≠ b.2 := by
    intro he
    have ha' : A a.1 b.2 ≠ 0 := by simpa only [he] using ha
    exact hab (Prod.ext (fullMatrixOneSparse_col_unique hA ha' hb) he)
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hrow, hcol]

/-- A single complete Gram summand has no population-to-coherence cross
entry.  In particular, cancellation or frequency separation is not used. -/
theorem fullFactorGram_monomial_population_coherence
    (lam : Fin D → ℝ) (β : ℝ) (A : Operator D)
    (hA : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D)
    (i : Fin D) (q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hq : q.1 ≠ q.2) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) (i, i) q = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [Matrix.conjTranspose_apply]
  by_cases hra : r = a
  · subst r
    by_cases ha : A a.1 a.2 = 0
    · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, ha]
    · rw [fullFactorMatrix_monomial_active_coherence lam β A hA a b q ha hq]
      simp
  · rw [fullFactorMatrix_diagonal_output_support lam β A a r i hra]
    simp

/-- The reverse cross entry vanishes term by term as well, for weights
which need not be symmetric. -/
theorem fullFactorGram_monomial_coherence_population
    (lam : Fin D → ℝ) (β : ℝ) (A : Operator D)
    (hA : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse A) (a b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hp : p.1 ≠ p.2) (i : Fin D) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) p (i, i) = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [Matrix.conjTranspose_apply]
  by_cases hrb : r = b
  · subst r
    by_cases hb : A b.1 b.2 = 0
    · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix, hb]
    · rw [fullFactorMatrix_monomial_active_coherence lam β A hA b a p hb hp]
      simp
  · rw [fullFactorMatrix_diagonal_output_support lam β A b r i hrb]
    simp

theorem fullGramMatrix_monomial_population_coherence (lam : Fin D → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (A : ι → Operator D)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (i : Fin D) (q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hq : q.1 ≠ q.2) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (i, i) q = 0 := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  rw [fullFactorGram_monomial_population_coherence lam β (A P) (hA P) a b i q hq]
  simp

theorem fullGramMatrix_monomial_coherence_population (lam : Fin D → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (A : ι → Operator D)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hp : p.1 ≠ p.2) (i : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A p (i, i) = 0 := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  rw [fullFactorGram_monomial_coherence_population lam β (A P) (hA P) a b p hp i]
  simp

/-- Multiplication by a diagonal embedding is the actual sum of its
diagonal columns, for every output coordinate. -/
theorem fullMatrix_mulVec_fullDiagonalVec
    (M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ) (z : Fin D → ℂ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    (M *ᵥ fullDiagonalVec z) p = ∑ i, M p (i, i) * z i := by
  classical
  simp [Matrix.mulVec, dotProduct, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Matrix.diagonal_apply, Fintype.sum_prod_type, mul_ite]

theorem fullDiagonalVec_smul (c : ℂ) (z : Fin D → ℂ) :
    fullDiagonalVec (c • z) = c • fullDiagonalVec z := by
  funext p
  simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply, mul_ite]

theorem fullDiagonalVec_ne_zero {z : Fin D → ℂ} (hz : z ≠ 0) :
    fullDiagonalVec z ≠ 0 := by
  intro he
  apply hz
  funext i
  have hi := congrFun he (i, i)
  simpa [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply] using hi

/-- Actual invariant-subspace intertwining.  The common compression is
used only after its previously proved zero-frequency identity. -/
theorem fullGramMatrix_monomial_diagonal_mulVec (lam : Fin D → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) (A : ι → Operator D)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) (z : Fin D → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A *ᵥ fullDiagonalVec z =
      fullDiagonalVec (fullPopulationMatrix lam β A *ᵥ z) := by
  classical
  funext p
  rw [fullMatrix_mulVec_fullDiagonalVec]
  by_cases hp : p.1 = p.2
  · have hpair : p = (p.1, p.1) := Prod.ext rfl hp.symm
    rw [hpair]
    have he := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M *ᵥ z) p.1)
      (fullPopulationMatrix_kernel lam β kern hkern A)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix, fullDiagonalVec,
      Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply] using he
  · have hzero : (∑ i, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A p (i, i) * z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [fullGramMatrix_monomial_coherence_population lam β kern A hA p hp i]
      simp
    rw [hzero]
    simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, hp]

/-- The complementary off-diagonal space is invariant as well. -/
theorem fullGramMatrix_monomial_coherence_mulVec (lam : Fin D → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (A : ι → Operator D)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (hz : ∀ i, z (i, i) = 0) (i : Fin D) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A *ᵥ z) (i, i) = 0 := by
  classical
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : q.1 = q.2
  · have he : q = (q.1, q.1) := Prod.ext rfl hq.symm
    rw [he, hz]
    simp
  · rw [fullGramMatrix_monomial_population_coherence lam β kern A hA i q hq]
    simp

/-- Every population eigenvector lifts to the actual complete parent,
with the same eigenvalue and no assumed block representation. -/
theorem fullGramMatrix_monomial_population_eigenvector
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ) (hkern : kern 0 = 1)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (μ : ℂ) (z : Fin D → ℂ)
    (hz : fullPopulationMatrix lam β A *ᵥ z = μ • z) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A *ᵥ fullDiagonalVec z = μ • fullDiagonalVec z := by
  rw [fullGramMatrix_monomial_diagonal_mulVec lam β kern hkern A hA z,
    hz, fullDiagonalVec_smul]

/-- In the actual computational-basis full Pauli family, sparsity is
proved from the Pauli matrices and is not an additional user premise. -/
theorem fullDiagonalPauli_population_mulVec (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ fullDiagonalVec z =
      fullDiagonalVec (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z) :=
  fullGramMatrix_monomial_diagonal_mulVec lam β kern hkern
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) z

/-- Population eigenvectors are simultaneous eigenvectors of both
complete physical Pauli parents. -/
theorem fullDiagonalPauli_population_common_eigenvector (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (μ : ℂ) (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z = μ • z) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ fullDiagonalVec z =
        μ • fullDiagonalVec z ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ
        fullDiagonalVec z = μ • fullDiagonalVec z := by
  constructor
  · exact fullGramMatrix_monomial_population_eigenvector lam β (fun _ => 1) rfl
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) μ z hz
  · apply fullGramMatrix_monomial_population_eigenvector lam β
      (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) μ z hz
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
