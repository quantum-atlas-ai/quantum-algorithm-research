import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseStability
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralGrandKraus
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Same-`P` coupling comparison, quadratic-form phase defects, and `PURE ≠ DENSITY` separation

This module compares couplings sharing the same one-copy Markov kernel `P` and
stationary distribution `π`:
1. **Reshuffled & Choi quadratic-form identities**: the unweighted reshuffled matrix
   `reshuffled S` on `phasePairVec π z` and the stationary-weighted Choi matrix
   `weightedReshuffled S π` on the symmetric vector `symmPhasePairVec π z` have the
   exact same quadratic form as the Hilbert-Schmidt overlap
   `Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))`,
   whose real part differs from `1` by `phaseDefect S π z`.
2. **Diagonal-absorbing independent coupling (`independentSource`)**: refreshing two
   distinct copies independently from `π` while absorbing on the diagonal has trivial
   phase quotient (`phaseLattice = ⊤`), maps any zero-mean phase-modulated projector
   `phaseProjector π z` (`∑ a, π a * z a = 0`) to `Matrix.diagonal π` in one step,
   and achieves Hilbert-Schmidt overlap `∑ x, π x ^ 2` and phase defect
   `1 - ∑ x, π x ^ 2`.
3. **Zero-coalescence diagonal fixed point and explicit `PURE ≠ DENSITY` separation
   (`swapSource3` on `Fin 3`)**: any coupling with zero off-diagonal coalescence
   (`x ≠ y → S.coupling a a x y = 0`) fixes the diagonal density matrix
   `diagonalTarget π = Matrix.diagonal π ≠ sourceTarget π`. On `Fin 3`, the uniform
   3-transposition grand coupling `swapSource3` (`coupling a b x y = 1/3` iff
   `a + x = b + y`) is completely positive, has `phaseLattice swapSource3 0 = ⊤`
   (hence a unique pure fixed state `sourceTarget swapLaw3`), and simultaneously
   fixes the mixed density state `diagonalTarget swapLaw3 ≠ sourceTarget swapLaw3`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## Part (a): Reshuffled & Choi quadratic-form identities -/

/-- Alias for the stationary-weighted linear map `weightedMap S π`. -/
noncomputable abbrev weightedChannel (S : CouplingSource Ω) (π : StationaryLaw S) :
    Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ :=
  weightedMap S π

/-- Stationary-weighted reshuffled (Choi) matrix on general finite state spaces `Ω × Ω`
in input-output index order `((a, x), (b, y))`. -/
noncomputable def weightedReshuffled (S : CouplingSource Ω) (π : StationaryLaw S) :
    Matrix (Ω × Ω) (Ω × Ω) ℂ :=
  fun i j =>
    (sourceAmplitude π i.2 * sourceAmplitude π j.2 /
      (sourceAmplitude π i.1 * sourceAmplitude π j.1)) *
        (S.coupling i.1 j.1 i.2 j.2 : ℂ)

theorem weightedReshuffled_eq_diagonal_conj (S : CouplingSource Ω) (π : StationaryLaw S) :
    weightedReshuffled S π =
      Matrix.diagonal (choiWeight π) * reshuffled S *
        (Matrix.diagonal (choiWeight π)).conjTranspose := by
  ext i j
  simp [weightedReshuffled, Matrix.diagonal_mul, Matrix.mul_diagonal, choiWeight,
    reshuffled, div_eq_mul_inv]
  ring

theorem weightedReshuffled_eq_choiMatrix {n : ℕ} (S : CouplingSource (Fin n))
    (π : StationaryLaw S) :
    weightedReshuffled S π = ChoiMatrix (weightedMap S π) := by
  ext i j
  exact (weightedMap_choi_entry S π i j).symm

/-- Scalar Rayleigh-Dirichlet phase defect of a phase assignment `z : Ω → ℂ`. -/
noncomputable def phaseDefect (S : CouplingSource Ω) (π : StationaryLaw S)
    (z : Ω → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b,
    π.prob x * π.prob y * S.coupling a b x y *
      Complex.normSq (phaseCoherence z a b - phaseCoherence z x y)

/-- Asymmetric pair vector `(a, x) ↦ π(x) * conj(z_a) * z_x` for the unweighted
reshuffled quadratic form. -/
noncomputable def phasePairVec {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) : Ω × Ω → ℂ :=
  fun p => (π.prob p.2 : ℂ) * star (z p.1) * z p.2

/-- Symmetric pair vector `(a, x) ↦ √π(a) * √π(x) * conj(z_a) * z_x` for the
stationary-weighted Choi quadratic form. -/
noncomputable def symmPhasePairVec {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) : Ω × Ω → ℂ :=
  fun p => sourceAmplitude π p.1 * sourceAmplitude π p.2 * star (z p.1) * z p.2

theorem phasePairVec_star {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (p : Ω × Ω) :
    star (phasePairVec π z p) = (π.prob p.2 : ℂ) * z p.1 * star (z p.2) := by
  simp [phasePairVec, mul_assoc]

theorem symmPhasePairVec_star {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (p : Ω × Ω) :
    star (symmPhasePairVec π z p) =
      sourceAmplitude π p.1 * sourceAmplitude π p.2 * z p.1 * star (z p.2) := by
  simp [symmPhasePairVec, sourceAmplitude, mul_assoc]

theorem weightedReshuffled_symmPhasePairVec_term {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) (i j : Ω × Ω) :
    star (symmPhasePairVec π z i) * (weightedReshuffled S π i j * symmPhasePairVec π z j) =
      star (phasePairVec π z i) * (reshuffled S i j * phasePairVec π z j) := by
  have ha : sourceAmplitude π i.1 ≠ 0 := sourceAmplitude_ne_zero π i.1
  have hb : sourceAmplitude π j.1 ≠ 0 := sourceAmplitude_ne_zero π j.1
  rw [symmPhasePairVec_star, phasePairVec_star]
  dsimp [symmPhasePairVec, phasePairVec, weightedReshuffled, reshuffled]
  rw [← sourceAmplitude_sq π i.2, ← sourceAmplitude_sq π j.2]
  field_simp [ha, hb]

/-- The quadratic form of `reshuffled S` on `phasePairVec π z` equals the
Hilbert-Schmidt overlap `tr(Π_z L_{S,π}(Π_z))`. -/
theorem reshuffled_quadratic_eq_trace_weightedLift {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    star (phasePairVec π z) ⬝ᵥ (reshuffled S *ᵥ phasePairVec π z) =
      Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z)) := by
  rw [trace_phaseProjector_mul_weightedLift]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Fintype.sum_prod_type, phasePairVec_star]
  dsimp [phasePairVec, reshuffled, phaseCoherence]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  trans ∑ a, ∑ y, ∑ b,
    ((π.prob x : ℂ) * z a * star (z x) *
      ((S.coupling a b x y : ℂ) * ((π.prob y : ℂ) * star (z b) * z y)))
  · apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [Complex.star_def]
    ring

/-- The quadratic form of `weightedReshuffled S π` on `symmPhasePairVec π z` equals
the quadratic form of `reshuffled S` on `phasePairVec π z`. -/
theorem weightedReshuffled_quadratic_eq_reshuffled_quadratic {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    star (symmPhasePairVec π z) ⬝ᵥ (weightedReshuffled S π *ᵥ symmPhasePairVec π z) =
      star (phasePairVec π z) ⬝ᵥ (reshuffled S *ᵥ phasePairVec π z) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    weightedReshuffled_symmPhasePairVec_term]

/-- The quadratic form of `weightedReshuffled S π` on `symmPhasePairVec π z` equals
the Hilbert-Schmidt overlap `tr(Π_z L_{S,π}(Π_z))`. -/
theorem weightedReshuffled_quadratic_eq_trace_weightedLift {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    star (symmPhasePairVec π z) ⬝ᵥ (weightedReshuffled S π *ᵥ symmPhasePairVec π z) =
      Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z)) := by
  rw [weightedReshuffled_quadratic_eq_reshuffled_quadratic,
    reshuffled_quadratic_eq_trace_weightedLift]

/-- Scalar Rayleigh-Dirichlet phase-defect identity for the unweighted reshuffled
quadratic form. -/
theorem reshuffled_quadratic_phaseDefect_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    1 - (star (phasePairVec π z) ⬝ᵥ (reshuffled S *ᵥ phasePairVec π z)).re =
      phaseDefect S π z := by
  rw [reshuffled_quadratic_eq_trace_weightedLift, rayleigh_phaseDefect_eq π hz]
  rfl

/-- Scalar Rayleigh-Dirichlet phase-defect identity for the stationary-weighted Choi
quadratic form. -/
theorem weightedReshuffled_quadratic_phaseDefect_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    1 - (star (symmPhasePairVec π z) ⬝ᵥ (weightedReshuffled S π *ᵥ symmPhasePairVec π z)).re =
      phaseDefect S π z := by
  rw [weightedReshuffled_quadratic_eq_trace_weightedLift, rayleigh_phaseDefect_eq π hz]
  rfl

/-! ## Part (b): Diagonal-absorbing independent coupling (`independentSource`) -/

/-- The diagonal-absorbing independent coupling: off-diagonal pairs `(x, y)` (`x ≠ y`)
refresh independently from `π ⊗ π`, while diagonal pairs `(x, x)` coalesce to a
common draw from `π`. -/
def independentSource (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) :
    CouplingSource Ω where
  kernel := fun a _ => π a
  coupling := fun a b x y => if x = y then (if a = b then π a else 0) else π a * π b
  nonneg := by
    intro a b x y
    split_ifs
    · exact le_of_lt (hpos a)
    · exact le_refl 0
    · exact mul_nonneg (le_of_lt (hpos a)) (le_of_lt (hpos b))
  stochastic := fun _ => hsum
  marginal_left := by
    intro a x y
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, ← Finset.mul_sum, hsum, mul_one]
  marginal_right := by
    intro b x y
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, ← Finset.sum_mul, hsum, one_mul]
  absorbing := by
    intro a b x
    simp
  symmetric := by
    intro a b x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hab : a = b
      · subst hab; rfl
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    · have hyx : y ≠ x := Ne.symm hxy
      rw [if_neg hxy, if_neg hyx, mul_comm]

/-- Canonical stationary law of `independentSource`. -/
def independentLaw (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) :
    StationaryLaw (independentSource π hpos hsum) where
  prob := π
  positive := hpos
  normalized := hsum
  stationary := by
    intro a
    change ∑ x, π a * π x = π a
    rw [← Finset.mul_sum, hsum, mul_one]

theorem independentSource_irreducible (π : Ω → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) :
    Irreducible (independentSource π hpos hsum) :=
  fun _ y => Relation.ReflTransGen.single (hpos y)

theorem rootVector_mem_phaseLattice_independentSource
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (x₀ y : Ω) :
    rootVector x₀ y ∈ phaseLattice (independentSource π hpos hsum) x₀ := by
  apply AddSubgroup.subset_closure
  refine ⟨x₀, x₀, x₀, y, ?_, ?_⟩
  · dsimp [independentSource]
    rw [if_pos rfl]
    split_ifs
    · exact hpos x₀
    · exact mul_pos (hpos x₀) (hpos x₀)
  · simp [rootVector_base]

/-- The integer phase lattice of `independentSource` is the full root lattice. -/
theorem phaseLattice_independentSource_eq_top
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (x₀ : Ω) :
    phaseLattice (independentSource π hpos hsum) x₀ = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro v
  rw [← rootVector_decomposition x₀ v]
  apply AddSubgroup.sum_mem
  intro x _
  exact (phaseLattice (independentSource π hpos hsum) x₀).zsmul_mem
    (rootVector_mem_phaseLattice_independentSource π hpos hsum x₀ x) _

/-- Any zero-mean unit-phase projector is mapped by `independentSource` in one step
to the diagonal matrix `Matrix.diagonal π`. -/
theorem weightedLift_independentSource_phaseProjector_of_sum_zero
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ} (hz : UnitPhases z) (hmean : ∑ a, (π a : ℂ) * z a = 0) :
    weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum)
        (phaseProjector (independentLaw π hpos hsum) z) =
      Matrix.diagonal (fun x => (π x : ℂ)) := by
  ext x y
  rw [weightedLift_phase_entry]
  by_cases hxy : x = y
  · subst hxy
    have hinner (a b : Ω) :
        ((independentSource π hpos hsum).coupling a b x x : ℂ) * phaseCoherence z a b =
          if a = b then (π a : ℂ) else 0 := by
      dsimp [independentSource]
      rw [if_pos rfl]
      split_ifs with hab
      · subst hab
        rw [phaseCoherence_diag hz a, mul_one]
      · simp
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Complex.ofReal_sum, hsum, Complex.ofReal_one, mul_one,
      ← pow_two, sourceAmplitude_sq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hxy]
    have hinner :
        (∑ a, ∑ b, ((independentSource π hpos hsum).coupling a b x y : ℂ) *
          phaseCoherence z a b) =
        (∑ a, (π a : ℂ) * z a) * (∑ b, (π b : ℂ) * star (z b)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [independentSource, if_neg hxy, Complex.ofReal_mul, phaseCoherence]
      ring
    rw [hinner, hmean, zero_mul, mul_zero]

/-- Hilbert-Schmidt overlap of a zero-mean unit-phase projector after one step of
`independentSource`. -/
theorem trace_phaseProjector_mul_weightedLift_independentSource_of_sum_zero
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ} (hz : UnitPhases z) (hmean : ∑ a, (π a : ℂ) * z a = 0) :
    Matrix.trace
        (phaseProjector (independentLaw π hpos hsum) z *
          weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum)
            (phaseProjector (independentLaw π hpos hsum) z)) =
      ∑ x, (π x : ℂ) ^ 2 := by
  rw [weightedLift_independentSource_phaseProjector_of_sum_zero π hpos hsum hz hmean]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    phaseProjector_diagonal (independentLaw π hpos hsum) z hz]
  simp only [independentLaw, ← pow_two]

/-- Exact scalar phase defect `1 - ∑ x, π(x)^2` of a zero-mean unit-phase projector
under `independentSource`. -/
theorem phaseDefect_independentSource_of_sum_zero
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ} (hz : UnitPhases z) (hmean : ∑ a, (π a : ℂ) * z a = 0) :
    phaseDefect (independentSource π hpos hsum) (independentLaw π hpos hsum) z =
      1 - ∑ x, (π x) ^ 2 := by
  rw [phaseDefect, ← rayleigh_phaseDefect_eq (independentLaw π hpos hsum) hz,
    trace_phaseProjector_mul_weightedLift_independentSource_of_sum_zero π hpos hsum hz hmean]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]

/-! ## Part (c): Zero-coalescence diagonal fixed point & `PURE ≠ DENSITY` separation -/

/-- The classical diagonal density matrix `Diag(π)` associated with a stationary law. -/
noncomputable def diagonalTarget {S : CouplingSource Ω} (π : StationaryLaw S) :
    Matrix Ω Ω ℂ :=
  Matrix.diagonal (fun x => (π.prob x : ℂ))

theorem diagonalTarget_posSemidef {S : CouplingSource Ω} (π : StationaryLaw S) :
    (diagonalTarget π).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun x => by
    exact_mod_cast le_of_lt (π.positive x)

theorem diagonalTarget_trace {S : CouplingSource Ω} (π : StationaryLaw S) :
    Matrix.trace (diagonalTarget π) = 1 := by
  simp only [diagonalTarget, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    π.normalized, Complex.ofReal_one]

/-- On `Fin n`, `diagonalTarget π` is a valid quantum density operator. -/
theorem diagonalTarget_density {n : ℕ} {S : CouplingSource (Fin n)}
    (π : StationaryLaw S) :
    IsDensityOperator (diagonalTarget π) :=
  ⟨diagonalTarget_posSemidef π, diagonalTarget_trace π⟩

/-- Whenever `Ω` has at least two distinct states, `diagonalTarget π` is strictly
distinct from the coherent qsample `sourceTarget π`. -/
theorem diagonalTarget_ne_sourceTarget {S : CouplingSource Ω} (π : StationaryLaw S)
    {x y : Ω} (hxy : x ≠ y) :
    diagonalTarget π ≠ sourceTarget π := by
  intro h
  have hxy_entry := congrFun (congrFun h x) y
  rw [diagonalTarget, Matrix.diagonal_apply_ne _ hxy, sourceTarget,
    sourceAmplitude_star] at hxy_entry
  exact mul_ne_zero (sourceAmplitude_ne_zero π x) (sourceAmplitude_ne_zero π y)
    hxy_entry.symm

/-- Any coupling with zero off-diagonal coalescence (`x ≠ y → S.coupling a a x y = 0`)
leaves `diagonalTarget π` fixed under `weightedLift S π`. -/
theorem weightedLift_diagonalTarget_of_no_coalescence {S : CouplingSource Ω}
    (π : StationaryLaw S) (hno : ∀ a x y, x ≠ y → S.coupling a a x y = 0) :
    weightedLift S π (diagonalTarget π) = diagonalTarget π := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [weightedLift_diagonal]
    simp only [diagonalTarget, Matrix.diagonal_apply_eq]
    have hterm (a : Ω) :
        (π.prob x : ℂ) / (π.prob a : ℂ) * (S.kernel a x : ℂ) * (π.prob a : ℂ) =
          (π.prob x : ℂ) * (S.kernel a x : ℂ) := by
      have ha : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
      calc
        (π.prob x : ℂ) / (π.prob a : ℂ) * (S.kernel a x : ℂ) * (π.prob a : ℂ) =
          (π.prob x : ℂ) / (π.prob a : ℂ) * (π.prob a : ℂ) * (S.kernel a x : ℂ) := by ring
        _ = (π.prob x : ℂ) * (S.kernel a x : ℂ) := by rw [div_mul_cancel₀ _ ha]
    simp only [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, S.stochastic x,
      Complex.ofReal_one, mul_one]
  · rw [diagonalTarget, Matrix.diagonal_apply_ne _ hxy]
    simp only [weightedLift]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst hab
      simp [hno a x y hxy]
    · rw [Matrix.diagonal_apply_ne _ hab, mul_zero]

/-- The 3-state uniform transposition grand coupling on `Fin 3`, averaging uniformly
over the three involutions `x ↦ r - x (mod 3)`. -/
noncomputable def swapSource3 : CouplingSource (Fin 3) where
  kernel := fun _ _ => 1 / 3
  coupling := fun a b x y => if a + x = b + y then (1 / 3 : ℝ) else 0
  nonneg := by
    intro a b x y
    split_ifs <;> norm_num
  stochastic := by
    intro x
    norm_num [Fin.sum_univ_three]
  marginal_left := by
    intro a x y
    simp only [← sub_eq_iff_eq_add, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  marginal_right := by
    intro b x y
    simp only [← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  absorbing := by
    intro a b x
    simp only [add_left_inj]
  symmetric := by
    intro a b x y
    simp only [eq_comm]

/-- Uniform stationary law `π ≡ 1/3` for `swapSource3`. -/
noncomputable def swapLaw3 : StationaryLaw swapSource3 where
  prob := fun _ => 1 / 3
  positive := fun _ => by norm_num
  normalized := by
    norm_num [Fin.sum_univ_three]
  stationary := by
    intro a
    norm_num [swapSource3, Fin.sum_univ_three]

theorem swapSource3_irreducible : Irreducible swapSource3 :=
  fun _ _ => Relation.ReflTransGen.single (by norm_num [swapSource3])

theorem swapSource3_no_coalescence (a x y : Fin 3) (hxy : x ≠ y) :
    swapSource3.coupling a a x y = 0 := by
  simp [swapSource3, hxy]

/-- Explicit 3-seed grand-map representation of `swapSource3` via `image r x = r - x`. -/
noncomputable def swapGrandRep : GrandRepresentation swapSource3 3 where
  probability := fun _ => 1 / 3
  nonneg := fun _ => by norm_num
  normalized := by
    norm_num [Fin.sum_univ_three]
  image := fun r x => r - x
  coupling_eq := by
    intro a b x y
    dsimp [swapSource3]
    by_cases h : a + x = b + y
    · have hiff (r : Fin 3) : (r - x = a ∧ r - y = b) ↔ r = a + x := by
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, ← h, and_self]
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true, h]
    · have hiff (r : Fin 3) : ¬(r - x = a ∧ r - y = b) := by
        rintro ⟨h1, h2⟩
        exact h ((sub_eq_iff_eq_add.mp h1).symm.trans (sub_eq_iff_eq_add.mp h2))
      simp only [hiff, if_false, Finset.sum_const_zero, if_neg h]

/-- Rank-1 Choi vector `swapChoiVec c` supported on `p.1 + p.2 = c`. -/
noncomputable def swapChoiVec (c : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  fun p => if p.1 + p.2 = c then (Real.sqrt (1 / 3 : ℝ) : ℂ) else 0

theorem weightedReshuffled_swapSource3_eq_sum_vecMulVec :
    weightedReshuffled swapSource3 swapLaw3 =
      ∑ c : Fin 3, Matrix.vecMulVec (swapChoiVec c) (star (swapChoiVec c)) := by
  ext i j
  have hamp (x : Fin 3) : sourceAmplitude swapLaw3 x = (Real.sqrt (1 / 3 : ℝ) : ℂ) := rfl
  have hne : (Real.sqrt (1 / 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : (Real.sqrt (1 / 3 : ℝ) : ℂ) * (Real.sqrt (1 / 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  dsimp only [weightedReshuffled]
  rw [hamp, hamp, hamp, hamp, div_self (mul_ne_zero hne hne), one_mul]
  change ((if i.1 + i.2 = j.1 + j.2 then (1 / 3 : ℝ) else 0 : ℝ) : ℂ) = _
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, swapChoiVec,
    apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero]
  by_cases hij : i.1 + i.2 = j.1 + j.2
  · have hterm (c : Fin 3) :
        (if i.1 + i.2 = c then (Real.sqrt (1 / 3 : ℝ) : ℂ) else 0) *
          star (if j.1 + j.2 = c then (Real.sqrt (1 / 3 : ℝ) : ℂ) else 0) =
        if i.1 + i.2 = c then ((1 / 3 : ℝ) : ℂ) else 0 := by
      rw [← hij]
      split_ifs
      · simpa [Complex.star_def] using hsq
      · simp
    rw [if_pos hij]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have hterm (c : Fin 3) :
        (if i.1 + i.2 = c then (Real.sqrt (1 / 3 : ℝ) : ℂ) else 0) *
          star (if j.1 + j.2 = c then (Real.sqrt (1 / 3 : ℝ) : ℂ) else 0) = 0 := by
      by_cases hic : i.1 + i.2 = c
      · have hjc : j.1 + j.2 ≠ c := fun h => hij (hic.trans h.symm)
        simp [hic, hjc]
      · simp [hic]
    rw [if_neg hij]
    simp only [hterm, Finset.sum_const_zero]

theorem rootVector_mem_phaseLattice_swapSource3 (y : Fin 3) :
    rootVector 0 y ∈ phaseLattice swapSource3 0 := by
  apply AddSubgroup.subset_closure
  refine ⟨2 * y, 0, 2 * y, y, ?_, ?_⟩
  · have h : (2 * y : Fin 3) + 2 * y = 0 + y := by
      fin_cases y <;> decide
    simp [swapSource3, h]
  · rw [rootVector_base]
    abel

/-- The integer phase lattice of `swapSource3` is the full root lattice `⊤`. -/
theorem phaseLattice_swapSource3_eq_top :
    phaseLattice swapSource3 0 = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro v
  rw [← rootVector_decomposition 0 v]
  apply AddSubgroup.sum_mem
  intro x _
  exact (phaseLattice swapSource3 0).zsmul_mem
    (rootVector_mem_phaseLattice_swapSource3 x) _

/-- The stationary-weighted channel of `swapSource3` is completely positive. -/
theorem swapSource3_completelyPositive :
    CompletelyPositive (weightedChannel swapSource3 swapLaw3) :=
  (grand_channel_endpoint swapGrandRep swapLaw3).2.2.1

/-- `sourceTarget swapLaw3` is the unique pure fixed density operator of `swapSource3`. -/
theorem swapSource3_unique_pure_fixed {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hPure : IsPureDensityOperator ρ)
    (hFix : weightedLift swapSource3 swapLaw3 ρ = ρ) :
    ρ = sourceTarget swapLaw3 :=
  (pure_fixed_unique_iff swapLaw3 swapSource3_irreducible 0).mpr
    phaseLattice_swapSource3_eq_top ρ hPure.1.1 hPure.1.2 hPure.2 hFix

/-- Combined `PURE ≠ DENSITY` separation theorem on `Fin 3`: `swapSource3` induces a
CPTP channel with a unique pure fixed state `sourceTarget swapLaw3`, yet also fixes
the distinct mixed density operator `diagonalTarget swapLaw3`. -/
theorem swapSource3_pure_ne_density_fixed :
    CompletelyPositive (weightedChannel swapSource3 swapLaw3) ∧
      (∀ ρ : Matrix (Fin 3) (Fin 3) ℂ,
        IsPureDensityOperator ρ → weightedLift swapSource3 swapLaw3 ρ = ρ →
          ρ = sourceTarget swapLaw3) ∧
      IsDensityOperator (diagonalTarget swapLaw3) ∧
      weightedLift swapSource3 swapLaw3 (diagonalTarget swapLaw3) = diagonalTarget swapLaw3 ∧
      diagonalTarget swapLaw3 ≠ sourceTarget swapLaw3 :=
  ⟨swapSource3_completelyPositive,
    fun _ hPure hFix => swapSource3_unique_pure_fixed hPure hFix,
    diagonalTarget_density swapLaw3,
    weightedLift_diagonalTarget_of_no_coalescence swapLaw3 swapSource3_no_coalescence,
    diagonalTarget_ne_sourceTarget swapLaw3 (x := (0 : Fin 3)) (y := (1 : Fin 3)) (by decide)⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSamePComparison

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (weightedChannel
   weightedReshuffled
   weightedReshuffled_eq_diagonal_conj
   weightedReshuffled_eq_choiMatrix
   phaseDefect
   phasePairVec
   symmPhasePairVec
   reshuffled_quadratic_eq_trace_weightedLift
   weightedReshuffled_quadratic_eq_reshuffled_quadratic
   weightedReshuffled_quadratic_eq_trace_weightedLift
   reshuffled_quadratic_phaseDefect_eq
   weightedReshuffled_quadratic_phaseDefect_eq
   independentSource
   independentLaw
   independentSource_irreducible
   phaseLattice_independentSource_eq_top
   weightedLift_independentSource_phaseProjector_of_sum_zero
   trace_phaseProjector_mul_weightedLift_independentSource_of_sum_zero
   phaseDefect_independentSource_of_sum_zero
   diagonalTarget
   diagonalTarget_posSemidef
   diagonalTarget_trace
   diagonalTarget_density
   diagonalTarget_ne_sourceTarget
   weightedLift_diagonalTarget_of_no_coalescence
   swapSource3
   swapLaw3
   swapSource3_irreducible
   swapSource3_no_coalescence
   swapGrandRep
   swapChoiVec
   weightedReshuffled_swapSource3_eq_sum_vecMulVec
   phaseLattice_swapSource3_eq_top
   swapSource3_completelyPositive
   swapSource3_unique_pure_fixed
   swapSource3_pure_ne_density_fixed)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSamePComparison
