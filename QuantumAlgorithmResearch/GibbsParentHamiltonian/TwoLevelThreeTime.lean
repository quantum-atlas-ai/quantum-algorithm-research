import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeTimeHarmonicParent
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-! # Every Hermitian two-level Hamiltonian admits an explicit three-time clock
No commutation or support bound is imposed on its proposals. Four eigenvalue
labels completely determine each difference of two physical Bohr frequencies. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*} [Fintype P]

theorem physicalTwoLevel_harmonics (H : Operator D) (hH : H.IsHermitian) {lo hi : ℝ}
    (h : ∀ i, hH.eigenvalues i = lo ∨ hH.eigenvalues i = hi) (i j : Fin D × Fin D) :
    InTwoHarmonics (hi-lo) (hermPhysicalBohrFrequencies H hH j-hermPhysicalBohrFrequencies H hH i) := by
  unfold hermPhysicalBohrFrequencies matrixUnitBohrFrequencies InTwoHarmonics
  rcases h j.1 with h1 | h1 <;> rcases h j.2 with h2 | h2 <;>
    rcases h i.1 with h3 | h3 <;> rcases h i.2 with h4 | h4 <;> rw [h1,h2,h3,h4] <;>
    first | (left; ring_nf; done) | (right; left; ring_nf; done) |
      (right; right; left; ring_nf; done) | (right; right; right; left; ring_nf; done) |
      (right; right; right; right; ring_nf)

theorem physicalTwoLevel_threeTime_exact (H : Operator D) (hH : H.IsHermitian)
    {lo hi β : ℝ} (hl : lo < hi) (hb : 0 < β)
    (h : ∀ i, hH.eigenvalues i = lo ∨ hH.eigenvalues i = hi)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeClockWeight β (hi-lo) k)
        (threeClockTime β (hi-lo)) X :=
  physicalCkgDampedEnergy_eq_threeDllTimes H hH hb (sub_pos.mpr hl) A
    (fun _ i j _ _ => physicalTwoLevel_harmonics H hH h i j) X

/-- A scalar-square identity suffices; no diagonalizing basis is an input. -/
theorem hermitian_eigenvalues_of_scalar_square (H : Operator D) (hH : H.IsHermitian)
    (g : ℝ) (hsq : H*H = ((g:ℂ)^2) • (1:Operator D)) (i : Fin D) :
    hH.eigenvalues i = -g ∨ hH.eigenvalues i = g := by
  let F := Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary)
  have hh := congrArg F hsq
  change F (H*H) = F (((g:ℂ)^2) • (1:Operator D)) at hh
  rw [map_mul, map_smul, map_one] at hh
  dsimp only [F] at hh
  rw [hH.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_mul_diagonal] at hh
  have entry := congrArg (fun M : Operator D => M i i) hh
  simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at entry
  have eqsq : (hH.eigenvalues i:ℝ)^2 = g^2 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [pow_two] using entry
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqsq with he | he
  · exact Or.inr he
  · exact Or.inl he

theorem physicalScalarSquare_threeTime_exact (H : Operator D) (hH : H.IsHermitian)
    {g β : ℝ} (hg : 0 < g) (hb : 0 < β) (hsq : H*H = ((g:ℂ)^2) • (1:Operator D))
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeClockWeight β (2*g) k)
        (threeClockTime β (2*g)) X := by
  have h := physicalTwoLevel_threeTime_exact H hH (lo := -g) (hi := g) (by linarith)
    hb (hermitian_eigenvalues_of_scalar_square H hH g hsq) A X
  simpa only [show g- -g = 2*g by ring] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
