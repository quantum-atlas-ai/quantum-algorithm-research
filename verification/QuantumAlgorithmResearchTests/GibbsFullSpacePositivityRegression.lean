import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePositivity
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity


/-! Strict consumers for complete plain-parent positivity.

These assertions independently spell out the source Gram, complete transition
family, physical half, and actual six-Pauli TFIM matrix. Frequencies may repeat;
the zero-frequency example deliberately has two different labels. The tests
assert nonnegativity and positive semidefiniteness, not a positive gap or kernel
uniqueness, and do not certify the analytic `3/2` comparison.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsFullSpacePositivityRegression

/-- The source thermal transport consumes the arbitrary finite Gaussian Gram
theorem. No frequency injectivity or input positivity premise is supplied. -/
example {D : ℕ} {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (ν : ι → ℝ) (B : ι → Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ ∑ a : ι, ∑ b : ι,
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (B a) (B b)).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullSourceWeightedGram_nonneg hβ ν B

/-- Repeated frequencies are an actual permitted input, including the cross
terms between two distinct labels carrying the same zero frequency. -/
example {D : ℕ} {β : ℝ} (hβ : 0 < β) (ρ X : Matrix (Fin D) (Fin D) ℂ)
    (A : Fin 2 → Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ (fun _ : Fin 2 => 0) A X).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainForm_nonneg hβ ρ (fun _ : Fin 2 => 0) A X

set_option maxRecDepth 4096 in
/-- Literal complete parent: every one of the sixteen matrix-unit labels is
used in each of the six actual Pauli proposal families. The physical half is
the one inside the imported `parentGramFamOp`, not an extra normalization. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (∑ P : Fin 6,
      Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin 4 × Fin 4 =>
          Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
            (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
            (tfim2FullLam J h b.1 - tfim2FullLam J h b.2))
        (gibbsDiag (tfim2FullLam J h) β)
        (fun a : Fin 4 × Fin 4 => matUnit a.1 a.2 (tfim2FullProposal J h P a.1 a.2))
        X)).re := by
  have hpos := tfim2FullParent_plain_nonneg J h hβ X
  rw [tfim2FullParent, Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp_apply] at hpos
  have hw : Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (tfim2FullLam J h) β (fun _ => 1) =
      fun a b : Fin 4 × Fin 4 =>
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
          (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
          (tfim2FullLam J h b.1 - tfim2FullLam J h b.2) := by
    funext a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, mul_one]
  rw [hw] at hpos
  exact hpos

/-- The independently expanded physical matrix is PSD on all sixteen complex
coordinates. Its literal coefficient is `W/2`, and proposals are summed outside
their individual transition Grams so no cross-proposal terms appear. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ P : Fin 6, ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
          (tfim2FullLam J h a.1 - tfim2FullLam J h a.2)
          (tfim2FullLam J h b.1 - tfim2FullLam J h b.2) / 2 : ℝ) : ℂ) •
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β (tfim2FullProposal J h P) a)ᴴ *
          Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (tfim2FullLam J h) β (tfim2FullProposal J h P) b)).PosSemidef := by
  simpa only [tfim2FullPlainMatrix, tfim2FullMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight,
    mul_one, Qatlib.Concepts.GibbsSource.SourceForms.fullNu] using tfim2FullPlainMatrix_posSemidef J h hβ

/-- Hermiticity is obtained independently of positive temperature and is not
supplied as a hypothesis when proving the complete plain matrix PSD. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).IsHermitian :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_isHermitian lam β A

/-- The actual PSD consumer gives a nonnegative complex quadratic form for
every complex vector, including all coherences and all population directions. -/
example (J h : ℝ) {β : ℝ} (hβ : 0 < β) (z : Fin 4 × Fin 4 → ℂ) :
    (0 : ℂ) ≤ ∑ p : Fin 4 × Fin 4, star (z p) *
      (∑ q : Fin 4 × Fin 4, tfim2FullPlainMatrix J h β p q * z q) :=
  (tfim2FullPlainMatrix_posSemidef J h hβ).dotProduct_mulVec_nonneg z

end GibbsFullSpacePositivityRegression
