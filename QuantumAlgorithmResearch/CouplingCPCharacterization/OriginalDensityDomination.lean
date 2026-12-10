import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphMinimumMass
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLiftPositivity
import Mathlib.Analysis.Matrix.Spectrum
set_option backward.isDefEq.respectTransparency false
/-! # Actual minimum-mass domination under the original lift powers

The input is an arbitrary positive trace-one matrix on legal augmented states,
not the stationary diagonal or an assumed domination certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder
open General

private theorem density_one_sub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (1 - A).PosSemidef := by
  let U : Matrix Ω Ω ℂ := hA.1.eigenvectorUnitary
  have hu : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self _
  have hs : (∑ i, hA.1.eigenvalues i) = 1 := by
    have h := congrArg Complex.re hA.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    simpa only [Complex.one_re, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] using h.symm
  have hi (i : Ω) : hA.1.eigenvalues i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hp : (Matrix.diagonal (fun i => ((1 - hA.1.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((1 - hA.1.eigenvalues i : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (hi i)
  have hd : Matrix.diagonal (fun i => ((1 - hA.1.eigenvalues i : ℝ) : ℂ)) =
      1 - Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext i
    push_cast
    rfl
  have he : 1 - A = U * Matrix.diagonal (fun i => ((1 - hA.1.eigenvalues i : ℝ) : ℂ)) * U.conjTranspose := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
    congr 1
    exact hA.1.spectral_theorem
  rw [he]
  exact hp.mul_mul_conjTranspose_same U

theorem originalLiftIterate_sub {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A B : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    originalLiftIterate G hn m (A - B) = originalLiftIterate G hn m A - originalLiftIterate G hn m B := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change weightedMap _ _ (originalLiftIterate G hn m (A - B)) = _
    rw [ih, map_sub]
    rfl

theorem originalLiftIterate_smul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (c : ℂ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    originalLiftIterate G hn m (c • A) = c • originalLiftIterate G hn m A := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change weightedMap _ _ (originalLiftIterate G hn m (c • A)) = _
    rw [ih, map_smul]
    rfl

theorem augmentedGraphGibbs_scaled_lower {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (x : AugmentedConfig G) :
    1 ≤ ((n : ℝ) * 16 ^ n) * augmentedGraphGibbs G x := by
  have h := mul_le_mul_of_nonneg_left (augmentedGraphGibbs_lower G x)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) * 16 ^ n)
  have he : ((n : ℝ) * 16 ^ n) * ((1 / 16 : ℝ) ^ n / n) = 1 := by
    rw [div_pow, one_pow]
    field_simp
  rwa [he] at h

/-- Every legal density is dominated by the actual D_pi scaled by n*16^n.
Both inequalities are derived, including the true coloured partition bound. -/
theorem original_density_domination {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (((n : ℂ) * 16 ^ n) • originalGibbsDiagonal G - A).PosSemidef := by
  have hd : ((((n : ℂ) * 16 ^ n) • originalGibbsDiagonal G) - 1).PosSemidef := by
    rw [originalGibbsDiagonal, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro x
    change (0 : ℂ) ≤ ((n : ℂ) * 16 ^ n) * (augmentedGraphGibbs G x : ℂ) - 1
    exact_mod_cast sub_nonneg.mpr (augmentedGraphGibbs_scaled_lower G hn x)
  simpa only [sub_add_sub_cancel] using hd.add (density_one_sub A hA htr)

theorem original_density_power_domination {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (((n : ℂ) * 16 ^ n) • originalLiftIterate G hn m (originalGibbsDiagonal G) -
      originalLiftIterate G hn m A).PosSemidef := by
  have h := originalLiftIterate_posSemidef G hn m _ (original_density_domination G hn A hA htr)
  rwa [originalLiftIterate_sub, originalLiftIterate_smul] at h

theorem originalTarget_complement_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : (1 - sourceTarget (augmentedGraphStationaryLaw G hn)).PosSemidef :=
  density_one_sub _ (sourceTarget_posSemidef _) (sourceTarget_trace _)

/-- The finite-dimensional density domination fact, independent of the graph. -/
theorem density_one_sub_general {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (1 - A).PosSemidef :=
  density_one_sub A hA htr

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
