module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination

@[expose] public section

/-! # Diagonal involutions of the complete physical parent

The hypotheses concern a symmetry of the original proposal family. The
conclusion is an identity of the actual full matrix through `FullSpaceAssembly`.
Neither a frequency-injectivity condition nor a block-support conclusion is
assumed. The TFIM consumer supplies parity and qubit swap explicitly.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- The sign of a matrix unit under a diagonal involution. -/
def fullSign (s : Fin D → ℂ) (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) : ℂ := s p.1 * s p.2

def fullSignMatrix (s : Fin D → ℂ) : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ :=
  Matrix.diagonal (fullSign s)

theorem fullSign_sq (s : Fin D → ℂ) (hs : ∀ i, s i * s i = 1)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) : fullSign s p * fullSign s p = 1 := by
  calc
    _ = (s p.1 * s p.1) * (s p.2 * s p.2) := by unfold fullSign; ring
    _ = 1 := by rw [hs, hs]; ring

theorem fullSignMatrix_sq (s : Fin D → ℂ) (hs : ∀ i, s i * s i = 1) :
    fullSignMatrix s * fullSignMatrix s = 1 := by
  classical
  rw [fullSignMatrix, Matrix.diagonal_mul_diagonal]
  simp only [fullSign_sq s hs]
  exact Matrix.diagonal_one

theorem fullSignMatrix_conjTranspose (s : Fin D → ℂ)
    (hs : ∀ i, star (s i) = s i) : (fullSignMatrix s)ᴴ = fullSignMatrix s := by
  classical
  ext p q
  by_cases hpq : p = q
  · subst q
    simp only [fullSignMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
      fullSign]
    simp only [star_mul, hs]
    exact mul_comm _ _
  · simp [fullSignMatrix, Matrix.conjTranspose_apply, hpq, Ne.symm hpq]

/-- Covariance of every retained transition factor under a diagonal sign
symmetry of its proposal. This is proved from the explicit physical factor. -/
theorem fullFactorMatrix_sign_conj (lam : Fin D → ℝ) (β : ℝ)
    (s : Fin D → ℂ) (hs : ∀ i, s i * s i = 1)
    (A B : Operator D) (e : ℂ)
    (hA : ∀ i j, s i * A i j * s j = e * B i j) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    fullSignMatrix s * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a * fullSignMatrix s =
      e • Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β B a := by
  classical
  ext p q
  simp only [fullSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  let L : ℂ := if p.1 = a.1 then
    (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ)
      * (if a.2 = q.1 ∧ p.2 = q.2 then 1 else 0) else 0
  let R : ℂ := if p.2 = a.2 then
    (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ)
      * (if p.1 = q.1 ∧ a.1 = q.2 then 1 else 0) else 0
  have hL : fullSign s p * (A a.1 a.2 * L) * fullSign s q =
      e * (B a.1 a.2 * L) := by
    by_cases h₁ : p.1 = a.1
    · by_cases h₂ : a.2 = q.1 ∧ p.2 = q.2
      · simp only [L, if_pos h₁, if_pos h₂, mul_one]
        simp only [fullSign, h₁, h₂.1.symm, h₂.2]
        calc
          _ = (s a.1 * A a.1 a.2 * s a.2)
              * (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ)
              * (s q.2 * s q.2) := by ring
          _ = _ := by rw [hA, hs]; ring
      · simp [L, h₁, h₂]
    · simp [L, h₁]
  have hR : fullSign s p * (A a.1 a.2 * R) * fullSign s q =
      e * (B a.1 a.2 * R) := by
    by_cases h₁ : p.2 = a.2
    · by_cases h₂ : p.1 = q.1 ∧ a.1 = q.2
      · simp only [R, if_pos h₁, if_pos h₂, mul_one]
        simp only [fullSign, h₁, h₂.1, h₂.2.symm]
        calc
          _ = (s a.1 * A a.1 a.2 * s a.2)
              * (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ)
              * (s q.1 * s q.1) := by ring
          _ = _ := by rw [hA, hs]; ring
      · simp [R, h₁, h₂]
    · simp [R, h₁]
  change fullSign s p * (A a.1 a.2 * (L - R)) * fullSign s q =
    e * (B a.1 a.2 * (L - R))
  calc
    _ = fullSign s p * (A a.1 a.2 * L) * fullSign s q
        - fullSign s p * (A a.1 a.2 * R) * fullSign s q := by ring
    _ = e * (B a.1 a.2 * L) - e * (B a.1 a.2 * R) := by rw [hL, hR]
    _ = _ := by ring

/-- A symmetry permuting the complete equal-weight proposal family is a
symmetry of its complete parent. Scalar signs are permitted per proposal. -/
theorem fullGramMatrix_sign_conj (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (A : ι → Operator D) (s : Fin D → ℂ)
    (hs : ∀ i, s i * s i = 1) (hsr : ∀ i, star (s i) = s i)
    (perm : ι ≃ ι) (e : ι → ℂ)
    (he : ∀ P, e P * e P = 1) (her : ∀ P, star (e P) = e P)
    (hA : ∀ P i j, s i * A P i j * s j = e P * A (perm P) i j) :
    fullSignMatrix s * Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A * fullSignMatrix s =
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A := by
  classical
  let S := fullSignMatrix s
  have hSS : S * S = 1 := fullSignMatrix_sq s hs
  have hSH : Sᴴ = S := fullSignMatrix_conjTranspose s hsr
  have hSSM : ∀ M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ, S * (S * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
  have hF : ∀ P a, S * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a * S =
      e P • Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) a := by
    intro P a
    exact fullFactorMatrix_sign_conj lam β s hs (A P) (A (perm P)) (e P) (hA P) a
  have hpair : ∀ P a b,
      S * ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b) * S =
        (Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) b := by
    intro P a b
    calc
      _ = (S * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a * S)ᴴ
          * (S * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b * S) := by
        simp only [Matrix.conjTranspose_mul, hSH, Matrix.mul_assoc, hSSM]
      _ = (e P • Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) a)ᴴ
          * (e P • Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) b) := by rw [hF, hF]
      _ = _ := by
        rw [Matrix.conjTranspose_smul, her, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, he, one_smul]
  change S * Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A * S = Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A
  calc
    _ = ∑ P, ∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b / 2 : ℝ) : ℂ) •
        (S * ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b) * S) := by
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ P, ∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b / 2 : ℝ) : ℂ) •
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A (perm P)) b) := by
      simp only [hpair]
    _ = Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A := by
      exact Equiv.sum_comp perm (fun P => ∑ a, ∑ b,
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β kern a b / 2 : ℝ) : ℂ) •
          ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b))

/-- Distinct diagonal-involution eigenvalues force a full parent entry to
vanish. The hypothesis is the proved covariance identity, not block support. -/
theorem fullMatrix_entry_zero_of_sign {M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ}
    (s : Fin D → ℂ) (hs : ∀ i, s i * s i = 1)
    (hM : fullSignMatrix s * M * fullSignMatrix s = M)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (hne : fullSign s p ≠ fullSign s q) : M p q = 0 := by
  have h := congrArg (fun N : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ => N p q) hM
  simp only [fullSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hcomm : fullSign s p * M p q = fullSign s q * M p q := by
    have hq := fullSign_sq s hs q
    calc
      _ = (fullSign s p * M p q * fullSign s q) * fullSign s q := by
        rw [mul_assoc, hq, mul_one]
      _ = _ := by rw [h]; ring
  exact (mul_eq_mul_right_iff.mp hcomm).resolve_left hne

end QuantumAlgorithmResearch.GibbsParentHamiltonian
