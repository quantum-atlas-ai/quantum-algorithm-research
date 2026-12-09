import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliDephasing
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity


/-! Strict actual-source consumers of the local-Z mass and full-complex
coherence estimate. The exact matrix identity is exercised before the
operator and quadratic-form consumers; no assembly identity is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPauliDephasingRegression

/-- All physical Z proposals and all matrix-unit coordinates occur in
the actual source. The mass is the literal number of disagreeing bits. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) =
      Matrix.diagonal (fun p : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) =>
        ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC *
          ((Finset.univ.filter fun i : Fin n =>
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2).card : ℝ) : ℝ) : ℂ)) := by
  simpa only [fullPauliMismatchCount] using
    fullPauliZ_gram_eq_diagonal lam β kern hkern

/-- The exact source operator is tested on an arbitrary complex matrix;
its input is not required to be Hermitian, real, or a coherence vector. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) X)).re =
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ p : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        (fullPauliMismatchCount n p.1 p.2 : ℝ) * Complex.normSq (X p.1 p.2) := by
  calc
    _ = Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) :=
      (congrArg Complex.re
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_rayleigh_eq_hsInner lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X))).symm
    _ = _ := by
      simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullVec] using
        fullPauliZ_gram_rayleigh lam β kern hkern (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)

/-- Actual diagonal inputs receive exactly zero Z mass at any real β. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) *ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) = 0 := by
  funext p
  rw [fullPauliZ_gram_mulVec lam β kern hkern]
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst b
    simp [fullPauliMismatchCount]
  · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullVec, hab]

/-- The complete plain XYZ source controls every complex off-diagonal
operator, with the physical normalization `2 C` and no register-size factor. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hX : ∀ a, X a a = 0) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ a, ∑ b, Complex.normSq (X a b) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) X)).re := by
  have h := fullPauliXYZ_plain_coherence_lowerBound lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) hX
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_rayleigh_eq_hsInner] using h

/-- The same all-complex operator bound holds for the actual damped
source. Neither frequency injectivity nor an energy bound is needed. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hX : ∀ a, X a a = 0) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ a, ∑ b, Complex.normSq (X a b) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.SourceForms.fullParentOp lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) X)).re := by
  have h := fullPauliXYZ_damped_coherence_lowerBound lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) hX
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_rayleigh_eq_hsInner] using h

/-- Every sector with at least two disagreements has the full `4 C`
coercive mass, directly from the actual damped XYZ source. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, fullPauliMismatchCount n p.1 p.2 < 2 → z p = 0) :
    4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hs : ∀ p, z p ≠ 0 → 2 ≤ fullPauliMismatchCount n p.1 p.2 := by
    intro p hp
    by_contra hc
    exact hp (hz p (Nat.lt_of_not_ge hc))
  calc
    _ = 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by ring
    _ ≤ _ := fullPauliXYZ_damped_mismatch_lowerBound lam hβ 2 z hs

/-- Fixed disagreement support yields an exact eigenvalue mass for the
actual Z quadratic form, even when the temperature parameter is negative. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (hkern : kern 0 = 1) (k : ℕ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, fullPauliMismatchCount n p.1 p.2 ≠ k → z p = 0) :
    (star z ⬝ᵥ (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) *ᵥ z)).re =
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (k : ℝ) * ∑ p, Complex.normSq (z p) := by
  have hs : ∀ p, z p ≠ 0 → fullPauliMismatchCount n p.1 p.2 = k := by
    intro p hp
    by_contra hc
    exact hp (hz p hc)
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum] using
    fullPauliZ_fixedMismatch_rayleigh lam β kern hkern k z hs

end GibbsPauliDephasingRegression
