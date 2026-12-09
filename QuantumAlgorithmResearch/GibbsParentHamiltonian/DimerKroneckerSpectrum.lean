module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-! Spectral sum of two finite Hermitian blocks. No nonzero-gap, positivity,
simple-spectrum, or dimension assumption on the matrices is needed. -/
open Matrix Polynomial Set
open scoped Kronecker BigOperators Matrix
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

def dimerKronSum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B

theorem dimerKronSum_isHermitian {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (dimerKronSum A B).IsHermitian := by
  simp only [IsHermitian, dimerKronSum, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, hB.eq]

/-- Characteristic polynomial of a genuine Kronecker sum. The product counts
all eigenvalue multiplicities, including ties and zero sectors. -/
theorem dimerKronSum_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (dimerKronSum A B).charpoly = ∏ i : ι × κ, (X - C
      ((hA.eigenvalues i.1 : ℂ) + (hB.eigenvalues i.2 : ℂ))) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix κ κ ℂ := hB.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => (hA.eigenvalues i : ℂ))
  let E : Matrix κ κ ℂ := diagonal (fun j => (hB.eigenvalues j : ℂ))
  have hAU : A = U*D*Uᴴ := hA.spectral_theorem
  have hBV : B = V*E*Vᴴ := hB.spectral_theorem
  have hu : U*Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hv : V*Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hu' : Uᴴ*U = 1 := Unitary.coe_star_mul_self _
  have hv' : Vᴴ*V = 1 := Unitary.coe_star_mul_self _
  let W := U ⊗ₖ V
  have hw : Wᴴ*W=1 := by
    simp only [W, conjTranspose_kronecker, ← mul_kronecker_mul, hu', hv', one_kronecker_one]
  have hs : dimerKronSum A B = W * dimerKronSum D E * Wᴴ := by
    simp only [dimerKronSum, W, conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, Matrix.mul_one, hu, hv, ← hAU, ← hBV]
  have hd : dimerKronSum D E = Matrix.diagonal (fun i : ι × κ =>
      (hA.eigenvalues i.1 : ℂ) + (hB.eigenvalues i.2 : ℂ)) := by
    unfold dimerKronSum D E
    change diagonal _ ⊗ₖ diagonal (fun _ : κ => (1:ℂ)) +
      diagonal (fun _ : ι => (1:ℂ)) ⊗ₖ diagonal _ = _
    rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, ← diagonal_add]
    simp
  rw [hs, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hw, Matrix.one_mul, hd, charpoly_diagonal]

/-- Complex spectral-set equality as a sum of independent block eigenvalues. -/
theorem dimerKronSum_mem_spectrum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (z : ℂ) :
    z ∈ spectrum ℂ (dimerKronSum A B) ↔
      ∃ x ∈ spectrum ℂ A, ∃ y ∈ spectrum ℂ B, x+y=z := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, dimerKronSum_charpoly hA hB]
  simp only [Polynomial.IsRoot.def, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero, hA.spectrum_eq_image_range, hB.spectrum_eq_image_range]
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨i,rfl⟩,rfl⟩, _, ⟨_, ⟨j,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_, ⟨_, ⟨i,rfl⟩, rfl⟩, _, ⟨_, ⟨j,rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨i,j⟩,rfl⟩

#print axioms dimerKronSum_mem_spectrum
end QuantumAlgorithmResearch.GibbsParentHamiltonian
