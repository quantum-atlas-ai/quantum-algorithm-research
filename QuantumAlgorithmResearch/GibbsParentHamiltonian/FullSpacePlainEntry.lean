module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceEntryFormula
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Physical plain-parent entry formula

The sparse factor contraction is specialized to Hermitian proposals and the
actual CKG weight. The physical half is retained throughout the derivation.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ}

private theorem plain_exp_mul (a b : ℝ) :
    (Real.exp a : ℂ) * (Real.exp b : ℂ) = (Real.exp (a + b) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]

private theorem plain_cross_exp (w β a b : ℝ) :
    ((w / 2 : ℝ) : ℂ) * (Real.exp (-(β * a) / 4) : ℂ) *
        (Real.exp (β * b / 4) : ℂ) +
      ((w / 2 : ℝ) : ℂ) * (Real.exp (-(β * b) / 4) : ℂ) *
        (Real.exp (β * a / 4) : ℂ) =
      ((w * Real.cosh (β * (a - b) / 4) : ℝ) : ℂ) := by
  have h : w / 2 * Real.exp (-(β * a) / 4) * Real.exp (β * b / 4) +
      w / 2 * Real.exp (-(β * b) / 4) * Real.exp (β * a / 4) =
      w * Real.cosh (β * (a - b) / 4) := by
    calc
      _ = w / 2 * (Real.exp (-(β * a) / 4) * Real.exp (β * b / 4) +
          Real.exp (-(β * b) / 4) * Real.exp (β * a / 4)) := by ring
      _ = w / 2 * (Real.exp (-(β * (a - b) / 4)) +
          Real.exp (β * (a - b) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring
      _ = _ := by rw [Real.cosh_eq]; ring
  exact_mod_cast h

private theorem plain_single_entry (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    (∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun _ => 1) a b / 2 : ℝ) : ℂ) *
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) p q) =
      (if p.2 = q.2 then ∑ r : Fin D,
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam p.1) (lam r - lam q.1) / 2 *
          Real.exp (-(β * (2 * lam r - lam p.1 - lam q.1)) / 4) : ℝ) : ℂ) *
          A p.1 r * A r q.1 else 0) +
      (if p.1 = q.1 then ∑ r : Fin D,
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam q.2) (lam r - lam p.2) / 2 *
          Real.exp (-(β * (2 * lam r - lam q.2 - lam p.2)) / 4) : ℝ) : ℂ) *
          A q.2 r * A r p.2 else 0) -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam q.1 - lam p.1) (lam q.2 - lam p.2) *
        Real.cosh (β * ((lam q.1 - lam p.1) - (lam q.2 - lam p.2)) / 4) : ℝ) : ℂ) *
        (A p.1 q.1 * A q.2 p.2) := by
  classical
  have hHerm (i j : Fin D) : (starRingEnd ℂ) (A j i) = A i j := by
    simpa only [Complex.star_def] using hA.apply i j
  let L : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ := fun a =>
    A a.1 a.2 * (Real.exp (-(β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 4) : ℂ)
  let R : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ := fun a =>
    A a.1 a.2 * (Real.exp (β * Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a / 4) : ℂ)
  let w : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ := fun a b =>
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullWeight lam β (fun _ => 1) a b / 2 : ℝ) : ℂ)
  have hF (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) : Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a = fullSparseFactor L R a := by
    ext r s
    exact fullFactorMatrix_eq_sparse lam β A a r s
  change (∑ a, ∑ b, w a b *
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β A b) p q) = _
  simp_rw [hF]
  rw [fullSparseGram_entry]
  have hLL (i k : Fin D) : (∑ r : Fin D,
      w (r, i) (r, k) * star (L (r, i)) * L (r, k)) =
      ∑ r : Fin D,
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam i) (lam r - lam k) / 2 *
          Real.exp (-(β * (2 * lam r - lam i - lam k)) / 4) : ℝ) : ℂ) *
          A i r * A r k := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [w, L, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, mul_one, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [hHerm i r]
    have he : (Real.exp (-(β * (lam r - lam i)) / 4) : ℂ) *
        (Real.exp (-(β * (lam r - lam k)) / 4) : ℂ) =
        (Real.exp (-(β * (2 * lam r - lam i - lam k)) / 4) : ℂ) := by
      rw [plain_exp_mul]
      congr 2
      ring
    rw [Complex.ofReal_mul]
    linear_combination
      (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam i) (lam r - lam k) / 2 : ℝ) : ℂ) *
        A i r * A r k) * he
  have hRR (j l : Fin D) : (∑ r : Fin D,
      w (j, r) (l, r) * star (R (j, r)) * R (l, r)) =
      ∑ r : Fin D,
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam l) (lam r - lam j) / 2 *
          Real.exp (-(β * (2 * lam r - lam l - lam j)) / 4) : ℝ) : ℂ) *
          A l r * A r j := by
    apply Finset.sum_congr rfl
    intro r _
    have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam j - lam r) (lam l - lam r) =
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam l) (lam r - lam j) := by
      rw [show lam j - lam r = -(lam r - lam j) by ring,
        show lam l - lam r = -(lam r - lam l) by ring,
        ckgSourceWeight_neg_neg, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm]
    simp only [w, R, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, mul_one, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [hHerm r j, hw]
    have he : (Real.exp (β * (lam j - lam r) / 4) : ℂ) *
        (Real.exp (β * (lam l - lam r) / 4) : ℂ) =
        (Real.exp (-(β * (2 * lam r - lam l - lam j)) / 4) : ℂ) := by
      rw [plain_exp_mul]
      congr 2
      ring
    rw [Complex.ofReal_mul]
    linear_combination
      (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam l) (lam r - lam j) / 2 : ℝ) : ℂ) *
        A l r * A r j) * he
  rw [hLL, hRR]
  have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam p.2 - lam q.2) (lam p.1 - lam q.1) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam q.1 - lam p.1) (lam q.2 - lam p.2) := by
    rw [show lam p.2 - lam q.2 = -(lam q.2 - lam p.2) by ring,
      show lam p.1 - lam q.1 = -(lam q.1 - lam p.1) by ring,
      ckgSourceWeight_neg_neg, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm]
  have hc := plain_cross_exp
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam q.1 - lam p.1) (lam q.2 - lam p.2)) β
    (lam q.1 - lam p.1) (lam q.2 - lam p.2)
  simp only [w, L, R, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, mul_one, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [hHerm p.1 q.1, hHerm q.2 p.2, hw]
  have he₁ : β * (lam p.2 - lam q.2) / 4 = -(β * (lam q.2 - lam p.2)) / 4 := by ring
  have he₂ : -(β * (lam p.1 - lam q.1)) / 4 = β * (lam q.1 - lam p.1) / 4 := by ring
  rw [he₁, he₂]
  linear_combination -(A p.1 q.1 * A q.2 p.2) * hc

/-- Every entry of the complete physical plain parent, including repeated
frequencies, complex proposals, and all intermediate levels. -/
theorem fullGramMatrix_plain_entry {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) (β : ℝ) (A : ι → Operator D)
    (hA : ∀ P, (A P).IsHermitian) (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A p q =
      (if p.2 = q.2 then fullPlainTheta lam β A p.1 q.1 else 0) +
      (if p.1 = q.1 then fullPlainTheta lam β A q.2 p.2 else 0) -
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam q.1 - lam p.1) (lam q.2 - lam p.2) *
        Real.cosh (β * ((lam q.1 - lam p.1) - (lam q.2 - lam p.2)) / 4) : ℝ) : ℂ) *
        (∑ P, A P p.1 q.1 * A P q.2 p.2) := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [plain_single_entry lam β _ (hA _) p q]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
    fullPlainTheta]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [h₁, h₂]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
