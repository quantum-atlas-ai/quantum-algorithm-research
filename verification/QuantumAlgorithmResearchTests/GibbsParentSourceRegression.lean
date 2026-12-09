import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliGradient
import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedCommutatorLipschitz
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutant
import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

/- Round 3: complete physical spectral sources and actual local Pauli consumers. -/

/- The pinned Frozen source-weight transport is already proved. -/
example (β ν μ : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β ν μ * Real.exp (β * (ν + μ) / 4) :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_eq β ν μ

#print axioms Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_eq


example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    (∑ a : Fin D × Fin D, hermPhysicalBohrFamily H hH A a) = A :=
  sum_hermPhysicalBohrFamily H hH A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (i j : Fin D) :
    H * hermPhysicalBohrFamily H hH A (i, j) -
        hermPhysicalBohrFamily H hH A (i, j) * H =
      ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) •
        hermPhysicalBohrFamily H hH A (i, j) :=
  hermPhysicalBohrFamily_commutator H hH A (i, j)

example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A X : Operator D) :
    dllGaussianPlainForm β (hermGibbs H hH β)
        (fun a : Fin D × Fin D => hH.eigenvalues a.1 - hH.eigenvalues a.2)
        (hermPhysicalBohrFamily H hH A) X =
      dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (fun a : Fin D × Fin D => hH.eigenvalues a.1 - hH.eigenvalues a.2)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A a.1 a.2))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) :=
  dllGaussianPlainForm_hermPhysicalBohrFamily H hH β A X

example (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n (i, 1) =
      (((1 / Real.sqrt (3 * (n : ℝ))) : ℝ) : ℂ) •
        (Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)))
          (Complex.I • (cssPauliX (Pi.single i 1) * cssPauliZ (Pi.single i 1))) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  simp only [localPauliMatrix_y, Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale,
    one_div, localPauliY_eq_reindex_css]

example (n : ℕ) : Fintype.card (Fin n × Fin 3) = 3 * n := Qatlib.Concepts.GibbsSource.SourceForms.card_localPauliLabels n

example (n : ℕ) (hn : 0 < n)
    (Z : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hcomm : ∀ p : Fin n × Fin 3,
      Z * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p = Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * Z) :
    ∃ c : ℂ, Z = c • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
  Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Z hcomm

example (n : ℕ) (H : Operator (Fintype.card (Fin n → ZMod 2)))
    (hH : H.IsHermitian) (β c : ℝ)
    (hcmp : ∀ Y : Operator (Fintype.card (Fin n → ZMod 2)),
      (∑ p : Fin n × Fin 3,
        (dllGaussianDampedForm β (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH)
          (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) Y).re) ≤
      c * ∑ p : Fin n × Fin 3,
        (dllGaussianPlainForm β (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH)
          (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) Y).re)
    (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) X).re) ≤
    c * ∑ p : Fin n × Fin 3,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) X).re :=
  localPauliCkg_comparison_of_dll n H hH β c hcmp X

#print axioms hermPhysicalBohrFamily_commutator
#print axioms physicalCkg_comparison_of_physicalDll_comparison
#print axioms Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar
#print axioms localPauliCkg_comparison_of_dll

/- The actual physical proposal normalization, with its original factor. -/

example (n : ℕ) (p : Fin n × Fin 3) :
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)ᴴ = Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p :=
  Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_isHermitian n p

example (n : ℕ) (hn : 0 < n) :
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n * Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n = (((3 * (n : ℝ))⁻¹ : ℝ) : ℂ) :=
  Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self hn

example (n : ℕ) (hn : 0 < n) :
    ∑ p : Fin n × Fin 3, (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p =
      (1 : Operator (Fintype.card (Fin n → ZMod 2))) :=
  Qatlib.Concepts.GibbsSource.SourceForms.sum_normalizedLocalPauli_adjoint_mul hn

#print axioms Qatlib.Concepts.GibbsSource.SourceForms.sum_normalizedLocalPauli_adjoint_mul



/- A literal consumer with unrelated Gibbs and observable spectra. -/
example {D : ℕ} (lam tau : Fin D → ℝ) (β L : ℝ) (f : ℝ → ℂ)
    (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (tau i) - f (tau j)‖ ≤ L * |tau i - tau j|)
    (Y : Operator D) :
    let R := fourthRoot (gibbsDiag lam β)
    let A := Matrix.diagonal (fun i => f (tau i))
    let T := Matrix.diagonal (fun i => (tau i : ℂ))
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * (A * Y - Y * A) * R)
      (R * (A * Y - Y * A) * R)).re ≤
      L ^ 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * (T * Y - Y * T) * R)
        (R * (T * Y - Y * T) * R)).re := by
  exact gibbsDiag_scalar_lipschitz_commutator lam tau β f L hL hf Y

/- Complex-valued linear functional calculus, without Hermiticity of f(T). -/
example {D : ℕ} (lam tau : Fin D → ℝ) (β : ℝ) (z : ℂ)
    (Y : Operator D) :
    let R := fourthRoot (gibbsDiag lam β)
    let A := Matrix.diagonal (fun i => z * (tau i : ℂ))
    let T := Matrix.diagonal (fun i => (tau i : ℂ))
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * (A * Y - Y * A) * R)
      (R * (A * Y - Y * A) * R)).re ≤
      ‖z‖ ^ 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (R * (T * Y - Y * T) * R)
        (R * (T * Y - Y * T) * R)).re := by
  apply gibbsDiag_scalar_lipschitz_commutator lam tau β
    (fun x => z * (x : ℂ)) ‖z‖ (norm_nonneg _) _ Y
  intro i j
  simp only [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, le_refl]

/- The physical symbol has negative frequency -2 tau and an exact factor 2. -/
example {D : ℕ} (lam tau : Fin D → ℝ) (β : ℝ) (q : ℝ → ℝ)
    (Lq M : ℝ) (hLq : 0 ≤ Lq) (hM : 0 ≤ M)
    (hq : ∀ i j, |q (2 * tau i) - q (2 * tau j)| ≤
      Lq * |2 * tau i - 2 * tau j|)
    (hbound : ∀ i, |q (2 * tau i)| ≤ M) (t : ℝ) (Y : Operator D) :
    let A := Matrix.diagonal (fun i =>
      (q (2 * tau i) : ℂ) * Complex.exp ((-2 * tau i * t : ℝ) * Complex.I))
    let T := Matrix.diagonal (fun i => (tau i : ℂ))
    kmsNorm (gibbsDiag lam β) (A * Y - Y * A) ≤
      (2 * (Lq + M * |t|)) * kmsNorm (gibbsDiag lam β) (T * Y - Y * T) := by
  exact gibbsDiag_kmsNorm_dllLocalTimeSymbol_commutator
    lam tau β q Lq M hLq hM hq hbound t Y

#print axioms gibbsDiag_scalar_lipschitz_commutator
#print axioms gibbsDiag_kmsNorm_dllLocalTimeSymbol_commutator



/-
An independent physical-basis consumer: the Y-axis proposal flips the selected
bit and contributes i*(-1)^(input bit), with the original 1/sqrt(3n) scale.
Pulling back the fixed reindexing avoids assuming a numerical endian order.
-/
example (n : ℕ) (i : Fin n) (a b : Fin n → ZMod 2) :
    ((Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n))).symm
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n (i, 1))) a b =
      if a = b + Pi.single i 1 then
        (((1 / Real.sqrt (3 * (n : ℝ))) : ℝ) : ℂ) *
          Complex.I * phaseOfBit (b i)
      else 0 := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  simp only [localPauliMatrix_y,
    localPauliY_eq_reindex_css, map_smul, AlgEquiv.symm_apply_apply,
    Matrix.smul_apply, smul_eq_mul, cssPauliXZ_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.bitDot_single_left]
  split_ifs <;> simp [Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale, one_div, mul_assoc]


/- The actual quarter-Gibbs source factor on the full input matrix space. -/
example {D : ℕ} (ρ B Y : Operator D) (hρ : ρ.PosDef) :
    parentFactor ρ B (fourthRoot ρ * Y * fourthRoot ρ) =
      fourthRoot ρ * (B * Y - Y * B) * fourthRoot ρ :=
  parentFactor_thermalSandwich hρ B Y

/- The original proposals and time mass give exactly 1/(6n). -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β : ℝ) (Y : Operator (Fintype.card (Fin n → ZMod 2))) :
    let ρ := hermGibbs H hH β
    let R := fourthRoot ρ
    let ν := fun a : Fin (Fintype.card (Fin n → ZMod 2)) ×
      Fin (Fintype.card (Fin n → ZMod 2)) => hH.eigenvalues a.1 - hH.eigenvalues a.2
    let Q := fun p : Fin n × Fin 3 => ∑ a,
      (Real.exp (-(β ^ 2 * (ν a) ^ 2) / 8) : ℂ) •
        hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) a
    (∑ p : Fin n × Fin 3,
      (dllGaussianPlainForm β ρ ν
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))
        (R * Y * R)).re) =
      (1 / (6 * (n : ℝ))) * ∑ p : Fin n × Fin 3,
        (kmsInner ρ (Q p * Y - Y * Q p) (Q p * Y - Y * Q p)).re :=
  physicalDllPlainEnergy_eq_filteredGradient hn H hH β Y

#print axioms physicalDllPlainEnergy_eq_filteredGradient
#print axioms localPauliCkg_comparison_of_weightedDll_comparison
