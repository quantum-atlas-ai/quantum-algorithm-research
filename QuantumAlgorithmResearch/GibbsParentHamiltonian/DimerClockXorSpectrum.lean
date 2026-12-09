import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockGapFloor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

set_option backward.isDefEq.respectTransparency false

/-! The full explicit 16-dimensional single-dimer XOR matrix in block basis.
The matrix here is specified by entries. The upstream physical-source-to-XOR
coordinate identity is a separate obligation. -/
open Matrix Polynomial Set
open scoped ComplexConjugate BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Population and diagonal sectors have four indices each; the two
single-flip sectors each consist of two two-dimensional pairs. -/
abbrev DimerXorIndex := (Fin 4 ⊕ Fin 4) ⊕ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))

theorem dimerXorIndex_card : Fintype.card DimerXorIndex = 16 := by simp [DimerXorIndex]

private def blockSum {α γ : Type*} (A : Matrix α α ℂ) (B : Matrix γ γ ℂ) :
    Matrix (α ⊕ γ) (α ⊕ γ) ℂ := Matrix.fromBlocks A 0 0 B

/-- Real-output population sector evaluated correctly at complex arguments. -/
private theorem pop_eval_complex (a : ℝ) (x : ℂ) :
    let g := Real.exp (-(a^2))
    let A := 8*g*Real.exp a
    let B := 8*g*Real.exp (-a)
    ((dimerPopulationMatrix A B (4*g)).map Complex.ofRealHom).charpoly.eval x =
      (x-(A:ℂ))*(x-(B:ℂ))*x*(x-((16*g*Real.cosh a:ℝ):ℂ)) := by
  dsimp only
  let g := Real.exp (-(a^2))
  let A := 8*g*Real.exp a
  let B := 8*g*Real.exp (-a)
  have hp : (dimerPopulationMatrix A B (4*g)).charpoly =
      (X-C A)*(X-C B)*X*(X-C (16*g*Real.cosh a)) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using dimerPopulation_physical_roots a x
  rw [Matrix.charpoly_map, hp]
  simp [A,B,g]

/-- Index order: population (d=0), double flip (d=3), then the two
conjugate-symmetric pairs of each of d=1 and d=2, with even parity first in
each pair. This stores every matrix entry; z may be any complex number. -/
noncomputable def dimerXorMatrix (a : ℝ) (z : ℂ) : Matrix DimerXorIndex DimerXorIndex ℂ :=
  let g := Real.exp (-(a^2))
  let A := 8*g*Real.exp a
  let B := 8*g*Real.exp (-a)
  let c := Real.cosh a
  let P := (dimerPopulationMatrix A B (4*g)).map Complex.ofRealHom
  let V := Matrix.diagonal (fun i : Fin 4 => ((![8+A,8+B,8+B,8+A] i : ℝ) : ℂ))
  let L := dimerCoherenceMatrix (4+8*g*c) (4*g*c) z
  blockSum (blockSum P V) (blockSum (blockSum L L) (blockSum L L))

private theorem combined_char_eval (P V : Matrix (Fin 4) (Fin 4) ℂ)
    (L : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) :
    (blockSum (blockSum P V) (blockSum (blockSum L L) (blockSum L L))).charpoly.eval x =
      P.charpoly.eval x * V.charpoly.eval x * (L.charpoly.eval x)^4 := by
  simp only [blockSum, Matrix.charpoly_fromBlocks_zero₁₂, eval_mul]
  ring

private theorem diag_eval (A B : ℝ) (x : ℂ) :
    (Matrix.diagonal (fun i : Fin 4 => ((![8+A,8+B,8+B,8+A] i : ℝ):ℂ))).charpoly.eval x =
      (x-((8+A:ℝ):ℂ))*(x-((8+B:ℝ):ℂ))*(x-((8+B:ℝ):ℂ))*(x-((8+A:ℝ):ℂ)) := by
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_four]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rfl

theorem dimerXor_charpoly_factor (a : ℝ) (z x : ℂ) :
    let g := Real.exp (-(a^2))
    let A := 8*g*Real.exp a
    let B := 8*g*Real.exp (-a)
    let c := Real.cosh a
    let D := 4+8*g*c
    let κ := 4*g*c
    (dimerXorMatrix a z).charpoly.eval x =
      ((x-(A:ℂ))*(x-(B:ℂ))*x*(x-((16*g*c:ℝ):ℂ))) *
      ((x-((8+A:ℝ):ℂ))*(x-((8+B:ℝ):ℂ))*(x-((8+B:ℝ):ℂ))*(x-((8+A:ℝ):ℂ))) *
      (((x-((D+κ*‖z‖:ℝ):ℂ))*(x-((D-κ*‖z‖:ℝ):ℂ)))^4) := by
  dsimp only
  unfold dimerXorMatrix
  rw [combined_char_eval, diag_eval, pop_eval_complex, dimerCoherence_charpoly_eval]
  push_cast
  rfl

/-- Exact spectrum in all of ℂ; in particular there are no non-real points.
Candidate multiplicities are encoded in the characteristic polynomial factorization. -/
theorem dimerXorMatrix_spectrum (a : ℝ) (z : ℂ) :
    spectrum ℂ (dimerXorMatrix a z) = Complex.ofReal '' dimerRawSpectrum a ‖z‖ := by
  ext x
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, dimerXor_charpoly_factor]
  simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 4 ≠ 0), sub_eq_zero]
  change _ ↔ ∃ v : ℝ, v ∈ dimerRawSpectrum a ‖z‖ ∧ (v:ℂ) = x
  simp only [dimerRawSpectrum, Set.mem_setOf_eq]
  constructor
  · intro H
    rcases H with (((((h|h)|h)|h)|(((h|h)|h)|h))|(h|h)) <;> subst x <;>
      exact ⟨_, by tauto, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Complex.ofReal_zero] <;> tauto

/-- The raw positive gap of the full explicit 16×16 matrix for every
normalized positive clock, using the actual matrix spectrum. -/
theorem dimerXorMatrix_positive_gap (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    IsLeast {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerXorMatrix a z) ∧ 0<x} (dimerRawGap a) := by
  rw [dimerXorMatrix_spectrum]
  simpa using dimerRawGap_isLeast a ‖z‖ (norm_nonneg _) hz

/-- The explicit matrix is Hermitian even for a nonsymmetric clock. -/
theorem dimerXorMatrix_isHermitian (a : ℝ) (z : ℂ) : (dimerXorMatrix a z).IsHermitian := by
  have hpop (A B r : ℝ) : ((dimerPopulationMatrix A B r).map Complex.ofRealHom).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dimerPopulationMatrix]
  have hcoh (D κ : ℝ) : (dimerCoherenceMatrix D κ z).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dimerCoherenceMatrix, mul_comm]
  have hdiag (A B : ℝ) : (Matrix.diagonal
      (fun i : Fin 4 => ((![8+A,8+B,8+B,8+A] i : ℝ):ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)
  simp only [dimerXorMatrix, blockSum, Matrix.isHermitian_fromBlocks_iff,
    Matrix.conjTranspose_zero, hpop, hdiag, hcoh, and_self]

/-- Explicit mapping of XOR block coordinates to the source convention
column-major index a+4b for |a⟩⟨b|. In each coherence pair the even row comes first. -/
def dimerXorToColumn (i : DimerXorIndex) : Fin 16 :=
  match i with
  | .inl (.inl k) => ![0,5,10,15] k
  | .inl (.inr k) => ![12,9,6,3] k
  | .inr (.inl (.inl k)) => ![4,14] k
  | .inr (.inl (.inr k)) => ![11,1] k
  | .inr (.inr (.inl k)) => ![8,13] k
  | .inr (.inr (.inr k)) => ![7,2] k

/-- This is a literal basis permutation, not a projection. -/
noncomputable def dimerXorColumnEquiv : DimerXorIndex ≃ Fin 16 :=
  Equiv.ofBijective dimerXorToColumn (by decide +kernel)

/-- Matrix in the column-major coordinates used by the finite original-source
Gram check. This change of basis is verified; agreement with the entire
abstract physical Lean parent is not assumed or claimed. -/
noncomputable def dimerColumnMatrix (a : ℝ) (z : ℂ) : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.reindex dimerXorColumnEquiv dimerXorColumnEquiv (dimerXorMatrix a z)

theorem dimerColumnMatrix_spectrum (a : ℝ) (z : ℂ) :
    spectrum ℂ (dimerColumnMatrix a z) = Complex.ofReal '' dimerRawSpectrum a ‖z‖ := by
  rw [← dimerXorMatrix_spectrum]
  ext x
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, dimerColumnMatrix, Matrix.charpoly_reindex]

theorem dimerColumnMatrix_positive_gap (a : ℝ) (z : ℂ) (hz : ‖z‖≤1) :
    IsLeast {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerColumnMatrix a z) ∧ 0<x} (dimerRawGap a) := by
  rw [dimerColumnMatrix_spectrum]
  simpa using dimerRawGap_isLeast a ‖z‖ (norm_nonneg _) hz

#print axioms dimerXorMatrix_isHermitian
#print axioms dimerColumnMatrix_positive_gap
#print axioms dimerXorMatrix_spectrum
#print axioms dimerXorMatrix_positive_gap
end QuantumAlgorithmResearch.GibbsParentHamiltonian
