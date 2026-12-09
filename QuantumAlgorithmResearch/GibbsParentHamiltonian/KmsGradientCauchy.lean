module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliCoercivity
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgSpectralGap

@[expose] public section

/-!
# Complete finite-gradient Cauchy bounds in the actual KMS inner product

The original thermal sandwich is embedded isometrically in the complete
matrix-unit Euclidean space. No compression, Hermitian-observable restriction,
Gibbs comparison assumption, or dimension factor is introduced. The final
lemma turns a separately proved squared interaction estimate into the pairing
bound needed for the physical real-time gradient derivative.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

theorem norm_sourceEuclideanVector_thermalSandwich (ρ X : Operator D) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (thermalSandwich ρ X)‖ = kmsNorm ρ X := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector_inner,
    hsInner_thermalSandwich]
  rfl

theorem norm_kmsInner_le_source (ρ X Y : Operator D) :
    ‖kmsInner ρ X Y‖ ≤ kmsNorm ρ X * kmsNorm ρ Y := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (thermalSandwich ρ X))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (thermalSandwich ρ Y))
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector_inner, hsInner_thermalSandwich,
    norm_sourceEuclideanVector_thermalSandwich] using h

theorem abs_re_kmsInner_le_source (ρ X Y : Operator D) :
    |(kmsInner ρ X Y).re| ≤ kmsNorm ρ X * kmsNorm ρ Y :=
  (Complex.abs_re_le_norm _).trans (norm_kmsInner_le_source ρ X Y)

theorem abs_sum_re_kmsInner_sq_le_source {ι : Type*} [Fintype ι]
    (ρ : Operator D) (X Y : ι → Operator D) :
    |∑ i, (kmsInner ρ (X i) (Y i)).re| ^ 2 ≤
      (∑ i, kmsNorm ρ (X i) ^ 2) * ∑ i, kmsNorm ρ (Y i) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset ι)
    (r := fun i => (kmsInner ρ (X i) (Y i)).re)
    (f := fun i => kmsNorm ρ (X i) ^ 2)
    (g := fun i => kmsNorm ρ (Y i) ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun i _ => by
      have ha := abs_re_kmsInner_le_source ρ (X i) (Y i)
      have hb : 0 ≤ kmsNorm ρ (X i) * kmsNorm ρ (Y i) := by
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc := mul_self_le_mul_self (abs_nonneg _) ha
      nlinarith only [hc, sq_abs (kmsInner ρ (X i) (Y i)).re])
  simpa only [sq_abs] using h

/-- A proved squared interaction bound yields a logarithmic energy pairing bound. -/
theorem abs_sum_re_kmsInner_le_sqrt_bound_source {ι : Type*} [Fintype ι]
    (ρ : Operator D) (X Y : ι → Operator D) (L : ℝ) (hL : 0 ≤ L)
    (hbound : (∑ i, kmsNorm ρ (Y i) ^ 2) ≤
      L * ∑ i, kmsNorm ρ (X i) ^ 2) :
    |∑ i, (kmsInner ρ (X i) (Y i)).re| ≤
      Real.sqrt L * ∑ i, kmsNorm ρ (X i) ^ 2 := by
  let S := ∑ i, kmsNorm ρ (X i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs := abs_sum_re_kmsInner_sq_le_source ρ X Y
  have hs' : |∑ i, (kmsInner ρ (X i) (Y i)).re| ^ 2 ≤ L * S ^ 2 := by
    calc
      _ ≤ S * ∑ i, kmsNorm ρ (Y i) ^ 2 := hs
      _ ≤ S * (L * S) := mul_le_mul_of_nonneg_left hbound hS
      _ = _ := by ring
  have hroot := Real.sq_sqrt hL
  have hprod : 0 ≤ Real.sqrt L * S := mul_nonneg (Real.sqrt_nonneg _) hS
  change |∑ i, (kmsInner ρ (X i) (Y i)).re| ≤ Real.sqrt L * S
  nlinarith only [hs', hroot, hprod, abs_nonneg (∑ i, (kmsInner ρ (X i) (Y i)).re),
    sq_nonneg (|∑ i, (kmsInner ρ (X i) (Y i)).re| - Real.sqrt L * S)]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
