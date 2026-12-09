import QuantumAlgorithmResearch.GibbsParentHamiltonian.BohrSectorEnergy
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-!
# Strict consumers for the actual homogeneous input sector

The source still has its complete proposal/Bohr sums. The hypothesis is on the
input commutator in the original coordinates, not on the proposal frequencies.
The repeated-difference example below tests a coherent two-entry input with
arbitrary complex coefficients and an arbitrary (possibly degenerate) spectrum.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

section CompleteSource

variable {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β ω t : ℝ) (A : P → Operator D)
    (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X)

/-- Pointwise real-time covariance is checked directly at all times including negative t. -/
example : physicalRealTimeEvolution H hH t X = Complex.exp ((ω * t : ℝ) * Complex.I) • X :=
  physicalRealTimeEvolution_eq_bohrPhase_smul H hH X hX t

/-- The original finite phased proposal sum, rather than an assumed orbit model. -/
example : (∑ p, (dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t (hermPhysicalBohrFamily H hH (A p)))
    X).re) = physicalDllPlainEnergy H hH β A X :=
  physicalDllTimePlainEnergy_eq_plain_of_bohr H hH β t A X hX

example {ι : Type*} [Fintype ι] (w ts : ι → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * physicalDllTimePlainEnergy H hH β (ts i) A X) =
      physicalDllPlainEnergy H hH β A X :=
  physicalDllNodeEnergy_eq_plain_of_bohr H hH β A w ts hw X hX

/-- All four energies keep the source's actual cross-family normalization. -/
example (hβ : 0 < β) :
    physicalDllDampedEnergy H hH β A X = physicalDllPlainEnergy H hH β A X ∧
    physicalCkgDampedEnergy H hH β A X = physicalCkgPlainEnergy H hH β A X ∧
    physicalCkgPlainEnergy H hH β A X =
      (Real.exp (-(1 : ℝ) / 4) / (2 * Real.sqrt 2)) * physicalDllPlainEnergy H hH β A X :=
  ⟨physicalDllDampedEnergy_eq_plain_of_bohr H hH hβ A X hX,
    physicalCkgDampedEnergy_eq_plain_of_bohr H hH hβ A X hX,
    physicalCkgPlainEnergy_eq_ckgC_mul_dll_of_bohr H hH β A X hX⟩

/-- In the zero Hamiltonian all inputs (including non-Hermitian ones) belong to frequency zero. -/
example (hβ : 0 < β) :
    physicalDllDampedEnergy (0 : Operator D) Matrix.isHermitian_zero β A X =
      physicalDllPlainEnergy 0 Matrix.isHermitian_zero β A X := by
  apply physicalDllDampedEnergy_eq_plain_of_bohr _ _ hβ _ _ (ω := 0)
  simp

end CompleteSource

section CompletePauli

variable {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {ω : ℝ} (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : H * X - X * H = (ω : ℂ) • X)

example :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ z : ℂ, X = z • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_bohr hn H hH hβ X hX

example :
    physicalLocalPauliDllDampedPositiveGap n H hH β * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDllPlainEnergy_ge_dampedGap_of_bohr hn H hH hβ X hX

example (hω : ω ≠ 0) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
    physicalLocalPauliDllDampedPositiveGap n H hH β * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  ⟨hsInner_gibbsRoot_eq_zero_of_ne_zero_bohr H hH β hω X hX,
    physicalLocalPauliDllPlainEnergy_ge_dampedGap_hs_of_ne_zero_bohr hn H hH hβ hω X hX⟩

end CompletePauli

/-- Non-exact-sector checks use arbitrary X: no commutator equation is available here. -/
example {D : ℕ} (H X : Operator D) (hH : H.IsHermitian) (β ω t : ℝ) :
    sourceHSNorm (physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) ≤
        |t| * sourceHSNorm (H * X - X * H - (ω : ℂ) • X) ∧
    kmsNorm (hermGibbs H hH β) (physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) ≤
        |t| * kmsNorm (hermGibbs H hH β) (H * X - X * H - (ω : ℂ) • X) :=
  ⟨physicalRealTimeEvolution_bohrResidual_hsNorm_le H hH ω t X,
    physicalRealTimeEvolution_bohrResidual_kmsNorm_le H hH β ω t X⟩

/-- A coherent superposition of two energy transitions with the same difference.
Neither the transition pairs nor the individual real eigenvalues need be distinct. -/
example {D : ℕ} [NeZero D] {P : Type*} [Fintype P] (A : P → Operator D)
    (lam : Fin D → ℝ) (i j k l : Fin D) (z w : ℂ)
    (hf : lam i - lam j = lam k - lam l) (β t : ℝ) :
    let H := Matrix.diagonal (fun a => (lam a : ℂ))
    let hH : H.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun a => Complex.conj_ofReal (lam a)
    let X := matUnit i j z + matUnit k l w
    physicalDllTimePlainEnergy H hH β t A X = physicalDllPlainEnergy H hH β A X := by
  dsimp only
  apply physicalDllTimePlainEnergy_eq_plain_of_bohr _ _ _ _ _ _ (ω := lam i - lam j)
  have h (a b : Fin D) (c : ℂ) :
      Matrix.diagonal (fun x => (lam x : ℂ)) * matUnit a b c -
        matUnit a b c * Matrix.diagonal (fun x => (lam x : ℂ)) =
        ((lam a - lam b : ℝ) : ℂ) • matUnit a b c := by
    rw [diagonal_mul_matUnit, matUnit_mul_diagonal, ← sub_smul, Complex.ofReal_sub]
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, h, h, ← hf, smul_add]
