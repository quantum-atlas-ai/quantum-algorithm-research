module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Complete source entry formula

Sparse left and right multiplication are contracted before any energy or
proposal specialization. Every transition label and every output coordinate
remains in the defining sums; no distinct-frequency premise is needed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ}

/-- The complete left-multiplication coefficient of the physical plain
parent. This is a sum over actual proposals and all intermediate levels. -/
noncomputable def fullPlainTheta {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D) : Operator D := fun i k =>
  ∑ P, ∑ r : Fin D,
    ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam i) (lam r - lam k) / 2 *
      Real.exp (-(β * (2 * lam r - lam i - lam k)) / 4) : ℝ) : ℂ) *
      A P i r * A P r k

/-- The two sparse multiplication channels, with arbitrary complex coefficients. -/
def fullSparseFactor (L R : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) ℂ := fun r p =>
  (if r.2 = p.2 then if a = (r.1, p.1) then L a else 0 else 0) -
    (if r.1 = p.1 then if a = (p.2, r.2) then R a else 0 else 0)

theorem fullFactorMatrix_eq_sparse (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (a r p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a r p =
      fullSparseFactor
        (fun b => A b.1 b.2 * (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b) / 4) : ℂ))
        (fun b => A b.1 b.2 * (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b / 4) : ℂ)) a r p := by
  have hL : (if r.1 = a.1 then (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) *
      (if a.2 = p.1 ∧ r.2 = p.2 then 1 else 0) else 0) =
      (if r.2 = p.2 then if a = (r.1, p.1) then
        (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ) else 0 else 0) := by
    rcases a with ⟨a₁, a₂⟩
    by_cases h₁ : r.1 = a₁ <;> by_cases h₂ : a₂ = p.1 <;>
      by_cases h₃ : r.2 = p.2 <;> simp_all [Prod.ext_iff, eq_comm]
  have hR : (if r.2 = a.2 then (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) *
      (if r.1 = p.1 ∧ a.1 = p.2 then 1 else 0) else 0) =
      (if r.1 = p.1 then if a = (p.2, r.2) then
        (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ) else 0 else 0) := by
    rcases a with ⟨a₁, a₂⟩
    by_cases h₁ : r.2 = a₂ <;> by_cases h₂ : r.1 = p.1 <;>
      by_cases h₃ : a₁ = p.2 <;> simp_all [Prod.ext_iff, eq_comm]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix
  rw [hL, hR]
  simp only [fullSparseFactor, mul_sub, mul_ite, mul_zero]

/-- At one full output coordinate the two transition sums contract to
four genuine left/right contributions. The first factor is conjugated. -/
theorem fullSparseGram_at_output (w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ)
    (L R : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (r p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    (∑ a, ∑ b, w a b * star (fullSparseFactor L R a r p) * fullSparseFactor L R b r q) =
      (if r.2 = p.2 ∧ r.2 = q.2 then
        w (r.1, p.1) (r.1, q.1) * star (L (r.1, p.1)) * L (r.1, q.1) else 0) -
      (if r.2 = p.2 ∧ r.1 = q.1 then
        w (r.1, p.1) (q.2, r.2) * star (L (r.1, p.1)) * R (q.2, r.2) else 0) -
      (if r.1 = p.1 ∧ r.2 = q.2 then
        w (p.2, r.2) (r.1, q.1) * star (R (p.2, r.2)) * L (r.1, q.1) else 0) +
      (if r.1 = p.1 ∧ r.1 = q.1 then
        w (p.2, r.2) (q.2, r.2) * star (R (p.2, r.2)) * R (q.2, r.2) else 0) := by
  classical
  have hs (c : Prop) [Decidable c] (x y : ℂ) :
      star (if c then x else y) = if c then star x else star y := by
    split <;> rfl
  by_cases h₁ : r.2 = p.2 <;> by_cases h₂ : r.2 = q.2 <;>
    by_cases h₃ : r.1 = p.1 <;> by_cases h₄ : r.1 = q.1 <;>
    simp [fullSparseFactor, h₁, h₂, h₃, h₄, star_sub, hs,
      mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib] <;> simp_all <;> ring

private theorem fullSum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  classical
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The complete weighted Gram entry of two sparse multiplication channels.
No output, diagonal transition, or repeated-frequency term is discarded. -/
theorem fullSparseGram_entry (w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ)
    (L R : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    (∑ a, ∑ b, w a b * ((fullSparseFactor L R a)ᴴ * fullSparseFactor L R b) p q) =
      (if p.2 = q.2 then ∑ r : Fin D,
        w (r, p.1) (r, q.1) * star (L (r, p.1)) * L (r, q.1) else 0) +
      (if p.1 = q.1 then ∑ r : Fin D,
        w (p.2, r) (q.2, r) * star (R (p.2, r)) * R (q.2, r) else 0) -
      w (q.1, p.1) (q.2, p.2) * star (L (q.1, p.1)) * R (q.2, p.2) -
      w (p.2, q.2) (p.1, q.1) * star (R (p.2, q.2)) * L (p.1, q.1) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, ← mul_assoc]
  rw [fullSum_rotate]
  simp_rw [fullSparseGram_at_output]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [ite_and, h₁, h₂] <;> ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
