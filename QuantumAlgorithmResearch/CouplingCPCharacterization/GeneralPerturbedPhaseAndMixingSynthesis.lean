import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUnifiedMixingDecomposition
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Phase-deviation Frobenius identity, CP preservation of convex couplings, and master perturbed `swapSource3` synthesis

This module completes the phase-and-coalescence synthesis for convex-combination
couplings `convexSource S₀ S₁ hker ε hε0 hε1`:
1. **Exact phase-deviation Frobenius identity & perturbed pure-phase decay**:
   - For any unit-phase assignment `z : Ω → ℂ` (`UnitPhases z`), the pure projector
     `phaseProjector π z` has self-overlap `1` and overlap with `sourceTarget π`
     equal to `Complex.normSq (∑ x, π(x) z(x))`.
   - Consequently, the squared Frobenius norm of `phaseDeviation π z = phaseProjector π z - sourceTarget π`
     equals `2 * (1 - Complex.normSq (∑ x, π(x) z(x)))` (and equals `2` for zero-mean phases).
   - Under `convexSource S₀ S₁ hker ε hε0 hε1`, the `m`-step iterate of an `S₀`-fixed,
     `S₁`-collapsed phase projector has exact squared Frobenius distance
     `2 * (1 - Complex.normSq (∑ x, π(x) z(x))) * (1 - ε)^(2*m)` from `sourceTarget`.
2. **Complete positivity of `convexSource` and `coalescingSource`**:
   - The unweighted reshuffled matrix satisfies
     `reshuffled (convexSource S₀ S₁ hker ε hε0 hε1) = (1 - ε) • reshuffled S₀ + ε • reshuffled S₁`,
     preserving positive semidefiniteness and hence complete positivity of `weightedMap`.
   - `coalescingSource` on `Fin n` admits an explicit `n`-seed `GrandRepresentation`
     (`coalescingGrandRep`) via constant maps `image r _ = r`, establishing complete
     positivity of `weightedMap (coalescingSource ...)`.
3. **Master synthesis for perturbed `swapSource3` (`swapSource3Perturbed_master_synthesis`)**:
   - Unifies complete positivity for all `0 ≤ ε ≤ 1`, the unperturbed `ε = 0`
     `PURE ≠ DENSITY` obstruction (`phaseLattice = ⊤` yet `survival = 1` for `x ≠ y`),
     and for every `0 < ε ≤ 1`: trivial phase lattice `⊤`, unique pure fixed state,
     exact off-diagonal survival `(1 - ε)^m`, exact target deficit `(2/3) * (1 - ε)^m`,
     exact squared Frobenius distance `(2/3) * (1 - ε)^(2*m)`, arbitrary-density
     trace-distance bound `√(2 * (1 - ε)^m)`, and explicit `δ`-accuracy certification
     whenever `(1 - ε)^m ≤ δ^2 / 2`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Exact phase-deviation Frobenius identity & perturbed pure-phase decay -/

@[simp] theorem phaseProjector_conjTranspose {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    (phaseProjector π z).conjTranspose = phaseProjector π z := by
  ext x y
  simp only [Matrix.conjTranspose_apply, phaseProjector, star_mul, star_star,
    sourceAmplitude_star]

@[simp] theorem sourceTarget_conjTranspose {S : CouplingSource Ω}
    (π : StationaryLaw S) :
    (sourceTarget π).conjTranspose = sourceTarget π := by
  ext x y
  simp only [Matrix.conjTranspose_apply, sourceTarget, star_mul,
    sourceAmplitude_star]

@[simp] theorem phaseDeviation_conjTranspose {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    (phaseDeviation π z).conjTranspose = phaseDeviation π z := by
  simp [phaseDeviation, Matrix.conjTranspose_sub]

/-- Hilbert-Schmidt self-overlap of a unit-phase projector `phaseProjector π z` equals `1`. -/
theorem phaseProjector_self_overlap {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    Matrix.trace ((phaseProjector π z).conjTranspose * phaseProjector π z) = 1 := by
  rw [phaseProjector_conjTranspose, (phaseProjector_density π z hz).2.2,
    (phaseProjector_density π z hz).2.1]

/-- Real Hilbert-Schmidt self-overlap of a unit-phase projector `phaseProjector π z` equals `1`. -/
theorem phaseProjector_self_overlap_re {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    (Matrix.trace ((phaseProjector π z).conjTranspose * phaseProjector π z)).re = 1 := by
  rw [phaseProjector_self_overlap π hz, Complex.one_re]

/-- Exact Hilbert-Schmidt overlap between `phaseProjector π z` and `sourceTarget π`. -/
theorem trace_phaseProjector_mul_sourceTarget {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    Matrix.trace (phaseProjector π z * sourceTarget π) =
      (Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    phaseProjector, sourceTarget, star_mul, sourceAmplitude_star]
  calc
    (∑ x : Ω, ∑ y : Ω,
        sourceAmplitude π x * z x * (star (z y) * sourceAmplitude π y) *
          (sourceAmplitude π y * sourceAmplitude π x)) =
      ∑ x : Ω, ∑ y : Ω,
        ((π.prob x : ℂ) * z x) * star ((π.prob y : ℂ) * z y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hstar : star ((π.prob y : ℂ) * z y) = star (z y) * (π.prob y : ℂ) := by
        simp [star_mul]
      calc
        sourceAmplitude π x * z x * (star (z y) * sourceAmplitude π y) *
            (sourceAmplitude π y * sourceAmplitude π x) =
          sourceAmplitude π x ^ 2 * sourceAmplitude π y ^ 2 * z x * star (z y) := by ring
        _ = ((π.prob x : ℂ) * z x) * star ((π.prob y : ℂ) * z y) := by
          rw [sourceAmplitude_sq, sourceAmplitude_sq, hstar]
          ring
    _ = (∑ x : Ω, (π.prob x : ℂ) * z x) * star (∑ y : Ω, (π.prob y : ℂ) * z y) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
    _ = (Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x) : ℂ) :=
      Complex.mul_conj (∑ x : Ω, (π.prob x : ℂ) * z x)

/-- Hilbert-Schmidt inner product `tr((phaseProjector π z)† * sourceTarget π)` equals
`Complex.normSq (∑ x, π(x) z(x))`. -/
theorem phaseProjector_sourceTarget_overlap {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    Matrix.trace ((phaseProjector π z).conjTranspose * sourceTarget π) =
      (Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x) : ℂ) := by
  rw [phaseProjector_conjTranspose, trace_phaseProjector_mul_sourceTarget]

/-- Real part of `tr((phaseProjector π z)† * sourceTarget π)`. -/
theorem phaseProjector_sourceTarget_overlap_re {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    (Matrix.trace ((phaseProjector π z).conjTranspose * sourceTarget π)).re =
      Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x) := by
  rw [phaseProjector_sourceTarget_overlap, Complex.ofReal_re]

/-- Exact complex squared Frobenius norm of `phaseDeviation π z = phaseProjector π z - sourceTarget π`. -/
theorem phaseDeviation_frobenius_sq {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    Matrix.trace ((phaseDeviation π z).conjTranspose * phaseDeviation π z) =
      ((2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) : ℝ) : ℂ) := by
  have hprod :
      (phaseDeviation π z).conjTranspose * phaseDeviation π z =
        (phaseProjector π z * phaseProjector π z - phaseProjector π z * sourceTarget π) -
          (sourceTarget π * phaseProjector π z - sourceTarget π * sourceTarget π) := by
    rw [phaseDeviation_conjTranspose, phaseDeviation, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub]
  rw [hprod, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    (phaseProjector_density π z hz).2.2, (phaseProjector_density π z hz).2.1,
    Matrix.trace_mul_comm (sourceTarget π) (phaseProjector π z),
    trace_phaseProjector_mul_sourceTarget, sourceTarget_idempotent π,
    sourceTarget_trace π]
  push_cast
  ring

/-- Exact real squared Frobenius norm of `phaseDeviation π z = phaseProjector π z - sourceTarget π`. -/
theorem phaseDeviation_frobenius_sq_re {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    (Matrix.trace ((phaseDeviation π z).conjTranspose * phaseDeviation π z)).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) := by
  rw [phaseDeviation_frobenius_sq π hz, Complex.ofReal_re]

/-- Every zero-mean unit-phase projector has squared Frobenius distance `2` from `sourceTarget π`. -/
theorem phaseDeviation_frobenius_sq_re_of_sum_zero {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z)
    (hmean : ∑ x : Ω, (π.prob x : ℂ) * z x = 0) :
    (Matrix.trace ((phaseDeviation π z).conjTranspose * phaseDeviation π z)).re = 2 := by
  rw [phaseDeviation_frobenius_sq_re π hz, hmean, Complex.normSq_zero, sub_zero, mul_one]

/-- Exact `m`-step squared Frobenius distance of a perturbed phase projector under `convexSource`. -/
theorem perturbed_phase_iterate_frobenius_sq_re
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (hphase₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (m : ℕ) :
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    (Matrix.trace
      ((((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε).conjTranspose *
        (((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε))).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - ε) ^ (2 * m) := by
  dsimp only
  rw [StationaryLaw.toConvex_sourceTarget,
    iterated_weightedLift_phaseDeviation S₀ S₁ hker ε hε0 hε1 π z hphase₀ hphase₁ m,
    ← phaseDeviation]
  have hsmul :
      ((((1 - ε) ^ m : ℝ) : ℂ) • phaseDeviation π z).conjTranspose *
          ((((1 - ε) ^ m : ℝ) : ℂ) • phaseDeviation π z) =
        (((1 - ε) ^ (2 * m) : ℝ) : ℂ) •
          ((phaseDeviation π z).conjTranspose * phaseDeviation π z) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      ← sq, ← pow_mul, mul_comm m 2]
  rw [hsmul, Matrix.trace_smul, phaseDeviation_frobenius_sq π hz, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Zero-mean specialization of `perturbed_phase_iterate_frobenius_sq_re`. -/
theorem perturbed_phase_iterate_frobenius_sq_re_of_sum_zero
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    {z : Ω → ℂ} (hz : UnitPhases z) (hmean : ∑ x : Ω, (π.prob x : ℂ) * z x = 0)
    (hphase₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (hphase₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (m : ℕ) :
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    (Matrix.trace
      ((((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε).conjTranspose *
        (((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε))).re =
      2 * (1 - ε) ^ (2 * m) := by
  dsimp only
  rw [perturbed_phase_iterate_frobenius_sq_re S₀ S₁ hker ε hε0 hε1 π hz hphase₀ hphase₁ m,
    hmean, Complex.normSq_zero, sub_zero, mul_one]

/-! ## 2. Complete positivity of `convexSource` and `coalescingSource` -/

/-- Exact affine linearity of the unweighted reshuffled matrix under `convexSource`. -/
theorem reshuffled_convexSource (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    reshuffled (convexSource S₀ S₁ hker ε hε0 hε1) =
      ((1 - ε : ℝ) : ℂ) • reshuffled S₀ + (ε : ℂ) • reshuffled S₁ := by
  ext i j
  simp [reshuffled, convexSource]

/-- Convex combinations of couplings with positive semidefinite reshuffled matrices
have positive semidefinite reshuffled matrices. -/
theorem reshuffled_convexSource_posSemidef (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h₀ : (reshuffled S₀).PosSemidef) (h₁ : (reshuffled S₁).PosSemidef) :
    (reshuffled (convexSource S₀ S₁ hker ε hε0 hε1)).PosSemidef := by
  rw [reshuffled_convexSource]
  have hc₀ : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hε1
  have hc₁ : (0 : ℂ) ≤ (ε : ℂ) := by exact_mod_cast hε0
  exact (h₀.smul hc₀).add (h₁.smul hc₁)

/-- Convex combinations of couplings with completely positive stationary-weighted
channels induce completely positive stationary-weighted channels. -/
theorem completelyPositive_convexSource {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n)) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hCP₁ : CompletelyPositive (weightedMap S₁ (π.toRight hker))) :
    CompletelyPositive
      (weightedMap (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)) := by
  rw [weightedMap_completelyPositive_iff] at hCP₀ hCP₁ ⊢
  exact reshuffled_convexSource_posSemidef S₀ S₁ hker ε hε0 hε1 hCP₀ hCP₁

alias CompletelyPositive_convexSource := completelyPositive_convexSource

/-- Explicit `n`-seed grand-map representation of `coalescingSource` on `Fin n` via
the constant maps `image r _ = r`. -/
def coalescingGrandRep {n : ℕ} (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) :
    GrandRepresentation (coalescingSource π hpos hsum) n where
  probability := π
  nonneg := fun r => le_of_lt (hpos r)
  normalized := hsum
  image := fun r _ => r
  coupling_eq := by
    intro a b _ _
    dsimp [coalescingSource]
    by_cases hab : a = b
    · subst hab
      simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · have hfalse (r : Fin n) : ¬(r = a ∧ r = b) := by
        rintro ⟨rfl, rfl⟩
        exact hab rfl
      simp only [hfalse, if_false, Finset.sum_const_zero, if_neg hab]

/-- The stationary-weighted channel of `coalescingSource` on `Fin n` is completely positive. -/
theorem coalescingSource_completelyPositive {n : ℕ}
    (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum)) :
    CompletelyPositive (weightedMap (coalescingSource π hpos hsum) πLaw) :=
  (grand_channel_endpoint (coalescingGrandRep π hpos hsum) πLaw).2.2.1

/-- The stationary-weighted channel of `swapCoalescingConvexSource3` is completely
positive for all `0 ≤ ε ≤ 1`. -/
theorem swapCoalescingConvexSource3_completelyPositive
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CompletelyPositive
      (weightedMap (swapCoalescingConvexSource3 ε hε0 hε1)
        (swapCoalescingConvexLaw3 ε hε0 hε1)) :=
  completelyPositive_convexSource swapSource3
    (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapSource3_kernel_eq_coalescing ε hε0 hε1 swapLaw3
    swapSource3_completelyPositive
    (coalescingSource_completelyPositive swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      (swapLaw3.toRight swapSource3_kernel_eq_coalescing))

/-! ## 3. Master synthesis for perturbed `swapSource3` -/

/-- Uniform coalescing coupling on `Fin 3` with stationary law `swapLaw3`. -/
noncomputable abbrev swapCoalescingSource3 : CouplingSource (Fin 3) :=
  coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized

/-- Alias for the `ε`-coalescing perturbation of `swapSource3` on `Fin 3`. -/
noncomputable abbrev swapSource3Perturbed (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CouplingSource (Fin 3) :=
  swapCoalescingConvexSource3 ε hε0 hε1

/-- Alias for the uniform stationary law of `swapSource3Perturbed`. -/
noncomputable abbrev swapLaw3Perturbed (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StationaryLaw (swapSource3Perturbed ε hε0 hε1) :=
  swapCoalescingConvexLaw3 ε hε0 hε1

/-- Unperturbed (`ε = 0`) `PURE ≠ DENSITY` dichotomy for `swapSource3`:
its phase lattice is `⊤`, yet off-diagonal pair survival is constantly `1` and
`diagonalTarget swapLaw3` never converges to `sourceTarget swapLaw3`. -/
theorem swapSource3_pure_vs_density_dichotomy :
    phaseLattice swapSource3 0 = ⊤ ∧
    (∀ (m : ℕ) (x y : Fin 3), x ≠ y → SourcePair.survival swapSource3 m x y = 1) ∧
    (∀ m : ℕ,
      ((weightedLift swapSource3 swapLaw3)^[m]) (diagonalTarget swapLaw3) ≠
        sourceTarget swapLaw3) := by
  refine ⟨phaseLattice_swapSource3_eq_top, ?_, ?_⟩
  · intro m x y hxy
    rw [survival_swapSource3, if_neg hxy]
  · intro m
    rw [weightedLift_iter_swapSource3_diagonalTarget]
    exact diagonalTarget_ne_sourceTarget swapLaw3 (x := (0 : Fin 3)) (y := (1 : Fin 3)) (by decide)

/-- For every `0 < ε ≤ 1`, the integer phase lattice of `swapCoalescingConvexSource3` is `⊤`. -/
theorem phaseLattice_swapCoalescingConvexSource3_eq_top
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) (o : Fin 3) :
    phaseLattice (swapCoalescingConvexSource3 ε hε0 hε1) o = ⊤ :=
  phaseLattice_convexSource_eq_top_of_right swapSource3 swapCoalescingSource3
    swapSource3_kernel_eq_coalescing ε hε0 hε1 hεpos o
    (phaseLattice_coalescingSource_eq_top swapLaw3.prob swapLaw3.positive swapLaw3.normalized o)

/-- `swapCoalescingConvexSource3` is irreducible for all `0 ≤ ε ≤ 1`. -/
theorem swapCoalescingConvexSource3_irreducible
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Irreducible (swapCoalescingConvexSource3 ε hε0 hε1) :=
  swapSource3_irreducible

/-- For every `0 < ε ≤ 1`, `sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)` is the
unique pure fixed density operator of `swapCoalescingConvexSource3`. -/
theorem swapCoalescingConvexSource3_unique_pure_fixed
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hPure : IsPureDensityOperator ρ)
    (hFix :
      weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
        (swapCoalescingConvexLaw3 ε hε0 hε1) ρ = ρ) :
    ρ = sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1) :=
  (pure_fixed_unique_iff (swapCoalescingConvexLaw3 ε hε0 hε1)
    (swapCoalescingConvexSource3_irreducible ε hε0 hε1) 0).mpr
    (phaseLattice_swapCoalescingConvexSource3_eq_top ε hε0 hε1 hεpos 0)
    ρ hPure.1.1 hPure.1.2 hPure.2 hFix

/-- Quantitative arbitrary-density trace-distance convergence for `swapCoalescingConvexSource3`:
for every density operator `ρ` on `Fin 3` (`IsDensityOperator ρ`),
`traceNorm (L^m(ρ) - sourceTarget) / 2 ≤ √(2 * (1 - ε)^m)`. -/
theorem swapCoalescingConvexSource3_density_trace_distance
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ)
    (ρ : Operator 3) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
            (swapCoalescingConvexLaw3 ε hε0 hε1))^[m]) ρ -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) / 2 ≤
      Real.sqrt (2 * (1 - ε) ^ m) := by
  have hstep1 : ∀ x y : Fin 3, x ≠ y →
      SourcePair.survival (swapCoalescingConvexSource3 ε hε0 hε1) 1 x y ≤ 1 - ε := by
    intro x y hxy
    rw [survival_swapCoalescingConvexSource3, if_neg hxy, pow_one]
  have hmass : ∀ x : Fin 3,
      1 ≤ (3 : ℝ) * (swapCoalescingConvexLaw3 ε hε0 hε1).prob x := by
    intro x
    norm_num [swapCoalescingConvexLaw3, StationaryLaw.toConvex, swapLaw3]
  have hbound := density_trace_distance_sharpened_of_step_one_le
    (swapCoalescingConvexSource3 ε hε0 hε1)
    (swapCoalescingConvexLaw3 ε hε0 hε1)
    (swapCoalescingConvexSource3_completelyPositive ε hε0 hε1)
    (sub_nonneg.mpr hε1) hstep1 m ρ hρ.1 hρ.2 3 (by norm_num) hmass
  have hrad :
      (3 : ℝ) *
        ((1 - ∑ x : Fin 3, ((swapCoalescingConvexLaw3 ε hε0 hε1).prob x) ^ 2) *
          (1 - ε) ^ m) =
      2 * (1 - ε) ^ m := by
    have hsum :
        (1 - ∑ x : Fin 3, ((swapCoalescingConvexLaw3 ε hε0 hε1).prob x) ^ 2) =
          (2 / 3 : ℝ) := by
      norm_num [swapCoalescingConvexLaw3, StationaryLaw.toConvex, swapLaw3, Fin.sum_univ_three]
    rw [hsum]
    ring
  rwa [hrad] at hbound

/-- Explicit accuracy certification for `swapCoalescingConvexSource3`:
whenever `(1 - ε)^m ≤ δ^2 / 2` with `0 ≤ δ`, every density operator `ρ` on `Fin 3`
is within trace distance `δ` of `sourceTarget` at step `m`. -/
theorem swapCoalescingConvexSource3_density_trace_distance_le_of_pow_le
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hpow : (1 - ε) ^ m ≤ δ ^ 2 / 2)
    (ρ : Operator 3) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
            (swapCoalescingConvexLaw3 ε hε0 hε1))^[m]) ρ -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) / 2 ≤
      δ := by
  refine (swapCoalescingConvexSource3_density_trace_distance ε hε0 hε1 m ρ hρ).trans ?_
  calc
    Real.sqrt (2 * (1 - ε) ^ m) ≤ Real.sqrt (δ ^ 2) := by
      apply Real.sqrt_le_sqrt
      linarith
    _ = δ := Real.sqrt_sq hδ

/-- Master synthesis theorem for `swapSource3Perturbed` (`swapCoalescingConvexSource3`) on `Fin 3`:
packages complete positivity across `0 ≤ ε ≤ 1`, the unperturbed `ε = 0` `PURE ≠ DENSITY`
dichotomy, and for every `0 < ε ≤ 1`: trivial phase lattice, unique pure fixed state,
exact off-diagonal pair survival `(1 - ε)^m`, exact diagonal-target deficit `(2/3) * (1 - ε)^m`,
exact diagonal-target squared Frobenius distance `(2/3) * (1 - ε)^(2*m)`, arbitrary-density
trace-distance convergence `≤ √(2 * (1 - ε)^m)`, and explicit `δ`-accuracy certification. -/
theorem swapSource3Perturbed_master_synthesis
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let S_ε := swapSource3Perturbed ε hε0 hε1
    let π_ε := swapLaw3Perturbed ε hε0 hε1
    CompletelyPositive (weightedMap S_ε π_ε) ∧
    (phaseLattice swapSource3 0 = ⊤ ∧
      (∀ (m : ℕ) (x y : Fin 3), x ≠ y → SourcePair.survival swapSource3 m x y = 1) ∧
      (∀ m : ℕ,
        ((weightedLift swapSource3 swapLaw3)^[m]) (diagonalTarget swapLaw3) ≠
          sourceTarget swapLaw3)) ∧
    (0 < ε →
      phaseLattice S_ε 0 = ⊤ ∧
      (∀ ρ : Matrix (Fin 3) (Fin 3) ℂ,
        IsPureDensityOperator ρ → weightedLift S_ε π_ε ρ = ρ → ρ = sourceTarget π_ε) ∧
      (∀ (m : ℕ) (x y : Fin 3),
        SourcePair.survival S_ε m x y = if x = y then 0 else (1 - ε) ^ m) ∧
      (∀ m : ℕ,
        ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε =
          (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget swapLaw3 - sourceTarget swapLaw3) ∧
        1 - (Matrix.trace (sourceTarget π_ε * ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε))).re =
          (2 / 3 : ℝ) * (1 - ε) ^ m ∧
        (Matrix.trace
          ((((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε).conjTranspose *
            (((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε))).re =
          (2 / 3 : ℝ) * (1 - ε) ^ (2 * m)) ∧
      (∀ (m : ℕ) (ρ : Operator 3), IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[m]) ρ - sourceTarget π_ε) / 2 ≤
          Real.sqrt (2 * (1 - ε) ^ m)) ∧
      (∀ (m : ℕ) {δ : ℝ}, 0 ≤ δ → (1 - ε) ^ m ≤ δ ^ 2 / 2 →
        ∀ ρ : Operator 3, IsDensityOperator ρ →
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[m]) ρ - sourceTarget π_ε) / 2 ≤ δ)) := by
  dsimp only
  refine ⟨swapCoalescingConvexSource3_completelyPositive ε hε0 hε1,
    swapSource3_pure_vs_density_dichotomy, ?_⟩
  intro hεpos
  refine ⟨phaseLattice_swapCoalescingConvexSource3_eq_top ε hε0 hε1 hεpos 0,
    fun _ hPure hFix => swapCoalescingConvexSource3_unique_pure_fixed ε hε0 hε1 hεpos hPure hFix,
    survival_swapCoalescingConvexSource3 ε hε0 hε1,
    swapCoalescingConvexSource3_diagonal_mixing ε hε0 hε1,
    swapCoalescingConvexSource3_density_trace_distance ε hε0 hε1,
    fun m _ hδ hpow ρ hρ =>
      swapCoalescingConvexSource3_density_trace_distance_le_of_pow_le ε hε0 hε1 m hδ hpow ρ hρ⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (phaseProjector_conjTranspose
   sourceTarget_conjTranspose
   phaseDeviation_conjTranspose
   phaseProjector_self_overlap
   phaseProjector_self_overlap_re
   trace_phaseProjector_mul_sourceTarget
   phaseProjector_sourceTarget_overlap
   phaseProjector_sourceTarget_overlap_re
   phaseDeviation_frobenius_sq
   phaseDeviation_frobenius_sq_re
   phaseDeviation_frobenius_sq_re_of_sum_zero
   perturbed_phase_iterate_frobenius_sq_re
   perturbed_phase_iterate_frobenius_sq_re_of_sum_zero
   reshuffled_convexSource
   reshuffled_convexSource_posSemidef
   completelyPositive_convexSource
   CompletelyPositive_convexSource
   coalescingGrandRep
   coalescingSource_completelyPositive
   swapCoalescingConvexSource3_completelyPositive
   swapCoalescingSource3
   swapSource3Perturbed
   swapLaw3Perturbed
   swapSource3_pure_vs_density_dichotomy
   phaseLattice_swapCoalescingConvexSource3_eq_top
   swapCoalescingConvexSource3_irreducible
   swapCoalescingConvexSource3_unique_pure_fixed
   swapCoalescingConvexSource3_density_trace_distance
   swapCoalescingConvexSource3_density_trace_distance_le_of_pow_le
   swapSource3Perturbed_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
