module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePlainEntry
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceComparison
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! # Exact fine sectors of the complete computational-basis Pauli source

A site contributes either a matched pair of bits or one of the two oriented
mismatches. Actual X/Y amplitudes cancel on a mismatched site. Together with
the exact sparse source entry formula, this proves that the complete parent
preserves every fine sector, for any real multiplier kernel and energy table.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem fullPauliPhase_flip (n : ℕ) (i : Fin n) (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x)) =
      -phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x) := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, phaseOfBit_add, phaseOfBit_one, mul_neg_one]

theorem fullPauliPhase_pair (a b : ZMod 2) :
    (1 : ℂ) + phaseOfBit a * phaseOfBit b = if a = b then 2 else 0 := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;>
      norm_num [phaseOfBit]

/-- The actual X/Y cross coefficient vanishes on an oriented mismatch.
The complex Y phases are multiplied before the cancellation is used. -/
theorem fullPauliXY_entry_cross (n : ℕ) (i : Fin n)
    (a b c d : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i a c * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i d b +
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i a c * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i d b =
      if a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i c ∧ d = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i b then
        (if Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b then 2 else 0) else 0 := by
  classical
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_apply]
  by_cases ha : a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i c <;>
    by_cases hd : d = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i b
  · simp only [if_pos ha, if_pos hd, if_pos (And.intro ha hd), one_mul]
    have hc : c = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i a := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_eq_iff n i a c).mp ha
    rw [hc, fullPauliPhase_flip]
    have he (x y : ℂ) : (Complex.I * -x) * (Complex.I * y) = x * y := by
      calc
        _ = -(Complex.I * Complex.I) * (x * y) := by ring
        _ = x * y := by rw [Complex.I_mul_I]; ring
    rw [he]
    exact fullPauliPhase_pair _ _
  · simp [ha, hd]
  · simp [ha, hd]
  · simp [ha, hd]

theorem fullPauliZ_entry_cross (n : ℕ) (i : Fin n)
    (a b c d : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i a c * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i d b =
      if a = c ∧ d = b then
        phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a) * phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b)
      else 0 := by
  classical
  by_cases ha : a = c <;> by_cases hd : d = b <;>
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, ha, hd]

/-- Cross coefficient of all actual `3n` proposals, with no cross-proposal
terms introduced. -/
theorem fullPauliFamily_entry_cross (n : ℕ)
    (a b c d : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P a c * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P d b) =
      ∑ i : Fin n,
        ((if a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i c ∧ d = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i b then
          (if Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b then 2 else 0) else 0) +
        (if a = c ∧ d = b then
          phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a) * phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b)
        else 0)) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_y, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_z]
  rw [fullPauliXY_entry_cross, fullPauliZ_entry_cross]

/-- At a site, `none` denotes matched bits, while `some b` records the
orientation of a mismatch. This labels every complete matrix-unit coordinate. -/
noncomputable def fullPauliSector (n : ℕ) (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Fin n → Option (ZMod 2) := fun i =>
  if Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 then none
  else some (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1)

theorem fullPauliSector_flip_of_eq (n : ℕ) (i : Fin n)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (h : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2) :
    fullPauliSector n (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i p.1, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i p.2) =
      fullPauliSector n p := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [fullPauliSector, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, h]
  · simp [fullPauliSector, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n i j hj]

/-- The all-matched fine sector is exactly the population coordinates. -/
theorem fullPauliSector_population_iff (n : ℕ) (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPauliSector n p = (fun _ => none) ↔ p.1 = p.2 := by
  constructor
  · intro h
    apply (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)).symm.injective
    funext i
    change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2
    by_contra hi
    have he := congrFun h i
    simp [fullPauliSector, hi] at he
  · intro h
    funext i
    simp [fullPauliSector, h]

theorem fullPauliFamily_cross_off_sector (n : ℕ)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hpq : fullPauliSector n p ≠ fullPauliSector n q) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P p.1 q.1 * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P q.2 p.2) = 0 := by
  classical
  rw [fullPauliFamily_entry_cross]
  apply Finset.sum_eq_zero
  intro i _
  have hdiag : ¬(p.1 = q.1 ∧ q.2 = p.2) := by
    rintro ⟨h1, h2⟩
    exact hpq (congrArg (fullPauliSector n) (Prod.ext h1 h2.symm))
  rw [if_neg hdiag, add_zero]
  by_cases hflip : p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i q.1 ∧ q.2 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i p.2
  · rw [if_pos hflip]
    by_cases hbit : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2
    · exfalso
      apply hpq
      have he : q = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i p.1, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i p.2) :=
        Prod.ext ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_eq_iff n i p.1 q.1).mp hflip.1) hflip.2
      rw [he]
      exact (fullPauliSector_flip_of_eq n i p hbit).symm
    · rw [if_neg hbit]
  · rw [if_neg hflip]

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The actual left/right self-contraction is diagonal for Hermitian
row/column one-sparse proposals. No energy separation is used. -/
theorem fullPlainTheta_monomial_offdiag (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (hH : ∀ P, (A P).IsHermitian)
    (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) (i k : Fin D) (hik : i ≠ k) :
    fullPlainTheta lam β A i k = 0 := by
  classical
  unfold fullPlainTheta
  refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun r _ => ?_
  obtain ⟨t, ht⟩ := (hA P).2 r
  have hprod : A P i r * A P r k = 0 := by
    by_cases hi : i = t
    · have hk : k ≠ t := fun h => hik (hi.trans h.symm)
      have he : A P r k = 0 := by
        have h := (hH P).apply r k
        simpa [ht k hk] using h.symm
      rw [he, mul_zero]
    · rw [ht i hi, zero_mul]
  rw [mul_assoc, hprod, mul_zero]

/-- Every actual complete Pauli parent has zero entries between distinct
fine sectors. This includes plain, damped, and arbitrary multiplier kernels. -/
theorem fullDiagonalPauli_off_sector (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hpq : fullPauliSector n p ≠ fullPauliSector n q) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) p q = 0 := by
  classical
  have hne : p ≠ q := fun h => hpq (congrArg (fullPauliSector n) h)
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_entry, fullGramMatrix_plain_entry lam β _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n)]
  have hleft : (if p.2 = q.2 then
      fullPlainTheta lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) p.1 q.1 else 0) = 0 := by
    by_cases h : p.2 = q.2
    · rw [if_pos h]
      apply fullPlainTheta_monomial_offdiag lam β _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)
      exact fun he => hne (Prod.ext he h)
    · rw [if_neg h]
  have hright : (if p.1 = q.1 then
      fullPlainTheta lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) q.2 p.2 else 0) = 0 := by
    by_cases h : p.1 = q.1
    · rw [if_pos h]
      apply fullPlainTheta_monomial_offdiag lam β _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)
      exact fun he => hne (Prod.ext h he.symm)
    · rw [if_neg h]
  rw [hleft, hright, fullPauliFamily_cross_off_sector n p q hpq]
  simp

/-- The full matrix action preserves each fine sector on arbitrary complex
vectors. The support premise concerns only the input vector. -/
theorem fullDiagonalPauli_sector_mulVec (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (s : Fin n → Option (ZMod 2)) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ q, fullPauliSector n q ≠ s → z q = 0)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hp : fullPauliSector n p ≠ s) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z) p = 0 := by
  classical
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : fullPauliSector n q = s
  · rw [fullDiagonalPauli_off_sector n lam β kern p q
      (fun he => hp (he.trans hq)), zero_mul]
  · rw [hz q hq, mul_zero]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
