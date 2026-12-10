import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.ExponentialStability
import QuantumAlgorithmResearch.TrotterDissipation.Stability
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-!
Independent complete expected types for the G41 sufficient direction and its
spectral prerequisites. Literal finite-register consumers distinguish a loss
kernel from a dark eigenvector, retain the empty-register case, and test a
non-real eigenvector of a nonnormal dissipative generator.
-/

set_option autoImplicit false

namespace Qatlib.Tests.TrotterStabilityRegression

open Matrix QuantumAlgorithmResearch.TrotterDissipation
open scoped ComplexOrder

-- The generic analytic bridge has no finite-dimensional or normality premise.
example : ∀ {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [Nontrivial B] (A : B),
    (∀ z ∈ spectrum ℂ A, z.re < 0) →
      ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ C * Real.exp (-μ * t) :=
  @Qatlib.Concepts.SpectralSketch.SpectrumPerturb.exponential_stability_of_negative_spectrum

-- The imaginary-axis characterization does not require a nonzero vector.
example : ∀ {n : Type*} [Fintype n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ∀ (v : n → ℂ) (ω : ℝ),
      ((Complex.I • H - L) *ᵥ v = (Complex.I * (ω : ℂ)) • v) ↔
        (L *ᵥ v = 0 ∧ H *ᵥ v = (ω : ℂ) • v) :=
  @imaginary_eigenvector_iff

-- Spectral negativity needs a nonzero eigenvector, with an arbitrary complex eigenvalue.
example : ∀ {n : Type*} [Fintype n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ∀ (v : n → ℂ) (z : ℂ),
      v ≠ 0 → (Complex.I • H - L) *ᵥ v = z • v → z.re ≤ 0 :=
  @dissipative_eigenvalue_re_nonpos

example : ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ¬ HasDarkState H L →
      ∀ z ∈ spectrum ℂ (Complex.I • H - L), z.re < 0 :=
  @spectrum_re_neg_of_no_darkState

-- No Nonempty-register hypothesis may be added to either G41 direction.
example : ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ¬ HasDarkState H L →
      ExponentiallyStable H L :=
  @no_darkState_exponentiallyStable

example : ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef →
      (ExponentiallyStable H L ↔ ¬ HasDarkState H L) :=
  @exponentiallyStable_iff_no_darkState

example {n : Type*} [Fintype n] (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) (ω : ℝ) :
    ((Complex.I • H - L) *ᵥ (0 : n → ℂ) =
        (Complex.I * (ω : ℂ)) • (0 : n → ℂ)) ↔
      (L *ᵥ (0 : n → ℂ) = 0 ∧ H *ᵥ (0 : n → ℂ) = (ω : ℂ) • (0 : n → ℂ)) :=
  imaginary_eigenvector_iff H L hH hL 0 ω

section EmptyRegister

example (H L : Matrix (Fin 0) (Fin 0) ℂ) :
    spectrum ℂ (Complex.I • H - L) = ∅ :=
  spectrum.of_subsingleton _

private theorem empty_no_dark (H L : Matrix (Fin 0) (Fin 0) ℂ) :
    ¬ HasDarkState H L := by
  rintro ⟨v, _, hv, _, _⟩
  exact hv (Subsingleton.elim _ _)

-- This exercises the sufficient theorem, not only a direct zero-norm proof.
example (H L : Matrix (Fin 0) (Fin 0) ℂ) : ExponentiallyStable H L := by
  have hH : H.IsHermitian := by
    change H.conjTranspose = H
    exact Subsingleton.elim _ _
  have hL : L.PosSemidef := by
    have hz : L = 0 := Subsingleton.elim _ _
    rw [hz]
    exact Matrix.PosSemidef.zero
  exact no_darkState_exponentiallyStable H L hH hL (empty_no_dark H L)

end EmptyRegister

section ZeroOneDimensional

private theorem zero_one_dark :
    HasDarkState (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  refine ⟨fun _ => 1, 0, ?_, ?_, ?_⟩
  · intro h
    have hz := congrFun h (0 : Fin 1)
    norm_num at hz
  · simp
  · simp

example : HasDarkState (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 := zero_one_dark

example : ¬ ExponentiallyStable (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 :=
  not_exponentiallyStable_of_darkState _ _ zero_one_dark

example (t : ℝ) :
    1 ≤ ‖dissipativeEvolution (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 t‖ :=
  one_le_norm_dissipativeEvolution_of_darkState _ _ zero_one_dark t

end ZeroOneDimensional

section CoupledTwoDimensional

private def coupledH : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def coupledL : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 2]
private def decayingVector : Fin 2 → ℂ := ![1, Complex.I]

private theorem coupledH_hermitian : coupledH.IsHermitian := by
  change coupledH.conjTranspose = coupledH
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coupledH, Matrix.conjTranspose_apply]

private theorem coupledL_psd : coupledL.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem coupled_noncommuting : coupledH * coupledL ≠ coupledL * coupledH := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [coupledH, coupledL, Matrix.mul_apply, Fin.sum_univ_succ] at he

private theorem coupled_kernel_nonzero :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ coupledL *ᵥ v = 0 := by
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h
    have he := congrFun h (0 : Fin 2)
    norm_num at he
  · ext i
    fin_cases i <;> norm_num [coupledL, Matrix.mulVec_diagonal]

private theorem coupled_no_dark : ¬ HasDarkState coupledH coupledL := by
  rintro ⟨v, ω, hv, hH, hL⟩
  have hL1 : (2 : ℂ) * v 1 = 0 := by
    simpa [coupledL, Matrix.mulVec_diagonal] using congrFun hL (1 : Fin 2)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hL1).resolve_left (by norm_num)
  have hv0 : v 0 = 0 := by
    simpa [coupledH, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv1] using
      congrFun hH (1 : Fin 2)
  apply hv
  funext i
  fin_cases i <;> simp [hv0, hv1]

private theorem decayingVector_ne_zero : decayingVector ≠ 0 := by
  intro h
  have he := congrFun h (0 : Fin 2)
  norm_num [decayingVector] at he

private theorem coupled_eigenvector :
    (Complex.I • coupledH - coupledL) *ᵥ decayingVector =
      (-1 : ℂ) • decayingVector := by
  ext i
  fin_cases i <;>
    norm_num [coupledH, coupledL, decayingVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.diagonal_apply, Complex.I_mul_I]
  ring

-- The complex eigenvector has strictly decaying eigenvalue -1.
example : decayingVector ≠ 0 ∧
    (Complex.I • coupledH - coupledL) *ᵥ decayingVector =
      (-1 : ℂ) • decayingVector :=
  ⟨decayingVector_ne_zero, coupled_eigenvector⟩

-- This is an actual spectral point, so the negative-spectrum consumer is not vacuous.
example : (-1 : ℂ) ∈ spectrum ℂ (Complex.I • coupledH - coupledL) := by
  have hv : Module.End.HasEigenvector (Complex.I • coupledH - coupledL).toLin'
      (-1) decayingVector := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, decayingVector_ne_zero⟩
    simpa only [Matrix.toLin'_apply] using coupled_eigenvector
  rw [← Matrix.spectrum_toLin']
  exact Module.End.hasEigenvalue_iff_mem_spectrum.mp
    (Module.End.hasEigenvalue_of_hasEigenvector hv)

example : (-1 : ℂ).re ≤ 0 :=
  dissipative_eigenvalue_re_nonpos coupledH coupledL coupledH_hermitian coupledL_psd
    decayingVector (-1) decayingVector_ne_zero coupled_eigenvector

example : ∀ z ∈ spectrum ℂ (Complex.I • coupledH - coupledL), z.re < 0 :=
  spectrum_re_neg_of_no_darkState coupledH coupledL coupledH_hermitian coupledL_psd
    coupled_no_dark

-- Noncommuting loss with a genuine kernel is nevertheless exponentially stable.
example : coupledH.IsHermitian ∧ coupledL.PosSemidef ∧
    coupledH * coupledL ≠ coupledL * coupledH ∧
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ coupledL *ᵥ v = 0) ∧
    ¬ HasDarkState coupledH coupledL ∧ ExponentiallyStable coupledH coupledL :=
  ⟨coupledH_hermitian, coupledL_psd, coupled_noncommuting, coupled_kernel_nonzero,
    coupled_no_dark,
    no_darkState_exponentiallyStable coupledH coupledL coupledH_hermitian coupledL_psd
      coupled_no_dark⟩

end CoupledTwoDimensional

section DarkThreeDimensional

private def darkH : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]
private def darkL : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 2, 0]
private def darkV : Fin 3 → ℂ := ![0, 0, 1]

private theorem darkH_hermitian : darkH.IsHermitian := by
  change darkH.conjTranspose = darkH
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [darkH, Matrix.conjTranspose_apply]

private theorem darkL_psd : darkL.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem dark_noncommuting : darkH * darkL ≠ darkL * darkH := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 0 1) h
  norm_num [darkH, darkL, Matrix.mul_apply, Fin.sum_univ_succ] at he

private theorem physical_dark : HasDarkState darkH darkL := by
  refine ⟨darkV, 1, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h (2 : Fin 3)
    change (1 : ℂ) = 0 at he
    exact one_ne_zero he
  · ext i
    fin_cases i <;>
      norm_num [darkH, darkV, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [darkL, darkV, Matrix.mulVec_diagonal]

example : darkH.IsHermitian ∧ darkL.PosSemidef ∧
    darkH * darkL ≠ darkL * darkH ∧ HasDarkState darkH darkL ∧
    ¬ ExponentiallyStable darkH darkL :=
  ⟨darkH_hermitian, darkL_psd, dark_noncommuting, physical_dark,
    not_exponentiallyStable_of_darkState _ _ physical_dark⟩

-- Also exercise the necessity half of the new iff on the same literal matrices.
example : ¬ ExponentiallyStable darkH darkL := by
  intro hstable
  exact ((exponentiallyStable_iff_no_darkState darkH darkL darkH_hermitian darkL_psd).mp
    hstable) physical_dark

end DarkThreeDimensional

#print axioms Qatlib.Concepts.SpectralSketch.SpectrumPerturb.exponential_stability_of_negative_spectrum
#print axioms QuantumAlgorithmResearch.TrotterDissipation.imaginary_eigenvector_iff
#print axioms QuantumAlgorithmResearch.TrotterDissipation.dissipative_eigenvalue_re_nonpos
#print axioms QuantumAlgorithmResearch.TrotterDissipation.spectrum_re_neg_of_no_darkState
#print axioms QuantumAlgorithmResearch.TrotterDissipation.no_darkState_exponentiallyStable
#print axioms QuantumAlgorithmResearch.TrotterDissipation.exponentiallyStable_iff_no_darkState

end Qatlib.Tests.TrotterStabilityRegression
