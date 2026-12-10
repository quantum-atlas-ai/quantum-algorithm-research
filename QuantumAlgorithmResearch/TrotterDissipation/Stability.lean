module

public import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.ExponentialStability
public import QuantumAlgorithmResearch.TrotterDissipation.DissipativeSpectrum
public import QuantumAlgorithmResearch.TrotterDissipation.DarkState
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-! # Complete finite-dimensional dissipative stability criterion

For Hermitian H and PSD L, the actual Euclidean matrix-exponential evolution is
uniformly exponentially stable exactly when there is no dark H eigenvector in
the kernel of L. The sufficient direction uses a small Euler step and Gelfand's
formula, with no normality, commutation, positive-definiteness, or nonempty-dimension
assumption added to the public result.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation
open Matrix NormedSpace
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sufficient direction of the original G41, including zero-dimensional spaces. -/
theorem no_darkState_exponentiallyStable (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) (hno : ¬ HasDarkState H L) :
    ExponentiallyStable H L := by
  classical
  by_cases hne : Nonempty n
  · letI := hne
    let φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
    let a := φ (Complex.I • H - L)
    have hspec : spectrum ℂ a = spectrum ℂ (Complex.I • H - L) :=
      AlgEquiv.spectrum_eq φ.toAlgEquiv _
    have hneg : ∀ z ∈ spectrum ℂ a, z.re < 0 := by
      intro z hz
      rw [hspec] at hz
      exact spectrum_re_neg_of_no_darkState H L hH hL hno z hz
    obtain ⟨C, μ, hC, hμ, hbound⟩ :=
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.exponential_stability_of_negative_spectrum a hneg
    refine ⟨C, μ, hC, hμ, ?_⟩
    intro t ht
    have hφ : Continuous φ :=
      φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have he : dissipativeEvolution H L t = exp ((t : ℂ) • a) := by
      change φ (exp (t • (Complex.I • H - L))) = _
      have hmap : φ (exp (t • (Complex.I • H - L))) =
          exp (φ (t • (Complex.I • H - L))) :=
        map_exp_of_mem_ball (𝕂 := ℂ) φ hφ (t • (Complex.I • H - L)) (by
          rw [expSeries_radius_eq_top]
          exact edist_lt_top _ _)
      rw [hmap]
      congr 1
      rw [← IsScalarTower.algebraMap_smul ℂ t (Complex.I • H - L), map_smul]
      rfl
    rw [he]
    exact hbound t ht
  · letI : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, 1, le_rfl, by norm_num, ?_⟩
    intro t _
    have hz : dissipativeEvolution H L t = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity

/-- The full original G41 criterion in the actual Euclidean operator norm. -/
theorem exponentiallyStable_iff_no_darkState (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) :
    ExponentiallyStable H L ↔ ¬ HasDarkState H L :=
  ⟨exponentiallyStable_no_darkState H L, no_darkState_exponentiallyStable H L hH hL⟩

end QuantumAlgorithmResearch.TrotterDissipation
