import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseFibreMass
import Mathlib.Logic.Function.Iterate
set_option backward.isDefEq.respectTransparency false
/-!
# Entrywise phase stability and near-phase slow mixing

This module proves the exact entrywise action of `weightedLift` on any
phase-modulated projector `phaseProjector π z` and on its deviation
`phaseDeviation π z = phaseProjector π z - sourceTarget π`. It then constructs
the coalescing grand coupling `coalescingSource` and the convex-combination
coupling `convexSource`, establishing that an `ε`-perturbation of a
phase-preserving coupling by the coalescing coupling has trivial phase quotient
(`phaseLattice = ⊤`, hence a unique pure fixed state) for every `0 < ε ≤ 1`,
while the phase deviation decays at the exact rate `(1 - ε)^m`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Exact entrywise one-step change of `phaseProjector π z` under `weightedLift`. -/
theorem weightedLift_phase_sub_entry {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (x y : Ω) :
    weightedLift S π (phaseProjector π z) x y - phaseProjector π z x y =
      sourceAmplitude π x * sourceAmplitude π y *
        ∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - phaseCoherence z x y) := by
  rw [weightedLift_phase_entry, phaseProjector_entry]
  have hsum :
      (∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - phaseCoherence z x y)) =
        (∑ a, ∑ b, (S.coupling a b x y : ℂ) * phaseCoherence z a b) -
          phaseCoherence z x y := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, source_coupling_sum, Complex.ofReal_one, one_mul]
  rw [hsum, mul_sub]

/-- Coherence deviation of a phase-modulated qsample from the stationary target. -/
noncomputable def phaseDeviation {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) : Matrix Ω Ω ℂ :=
  phaseProjector π z - sourceTarget π

theorem phaseDeviation_diag {S : CouplingSource Ω} (π : StationaryLaw S)
    {z : Ω → ℂ} (hz : UnitPhases z) (x : Ω) :
    phaseDeviation π z x x = 0 := by
  simp only [phaseDeviation, Matrix.sub_apply, phaseProjector_diagonal π z hz,
    sourceTarget, sourceAmplitude_star, ← pow_two, sourceAmplitude_sq, sub_self]

theorem phaseDeviation_trace {S : CouplingSource Ω} (π : StationaryLaw S)
    {z : Ω → ℂ} (hz : UnitPhases z) :
    Matrix.trace (phaseDeviation π z) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, phaseDeviation_diag π hz, Finset.sum_const_zero]

theorem weightedLift_add (S : CouplingSource Ω) (π : StationaryLaw S)
    (A B : Matrix Ω Ω ℂ) :
    weightedLift S π (A + B) = weightedLift S π A + weightedLift S π B :=
  (weightedMap S π).map_add A B

theorem weightedLift_sub (S : CouplingSource Ω) (π : StationaryLaw S)
    (A B : Matrix Ω Ω ℂ) :
    weightedLift S π (A - B) = weightedLift S π A - weightedLift S π B :=
  (weightedMap S π).map_sub A B

theorem weightedLift_smul (S : CouplingSource Ω) (π : StationaryLaw S)
    (c : ℂ) (A : Matrix Ω Ω ℂ) :
    weightedLift S π (c • A) = c • weightedLift S π A :=
  (weightedMap S π).map_smul c A

theorem weightedLift_phaseDeviation {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) :
    weightedLift S π (phaseDeviation π z) =
      weightedLift S π (phaseProjector π z) - sourceTarget π := by
  rw [phaseDeviation, weightedLift_sub, weightedLift_target]

theorem weightedLift_phaseDeviation_entry {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (x y : Ω) :
    weightedLift S π (phaseDeviation π z) x y =
      sourceAmplitude π x * sourceAmplitude π y *
        ∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - 1) := by
  rw [weightedLift_phaseDeviation, Matrix.sub_apply, weightedLift_phase_entry,
    sourceTarget, sourceAmplitude_star]
  have hsum :
      (∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - 1)) =
        (∑ a, ∑ b, (S.coupling a b x y : ℂ) * phaseCoherence z a b) - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Complex.ofReal_sum,
      source_coupling_sum, Complex.ofReal_one]
  rw [hsum, mul_sub, mul_one]

omit [Fintype Ω] [DecidableEq Ω] in
theorem phaseCoherence_diag {z : Ω → ℂ} (hz : UnitPhases z) (a : Ω) :
    phaseCoherence z a a = 1 := by
  change z a * (starRingEnd ℂ) (z a) = 1
  rw [Complex.mul_conj, hz a, Complex.ofReal_one]

omit [Fintype Ω] [DecidableEq Ω] in
theorem phaseCoherence_diag_sub_one {z : Ω → ℂ} (hz : UnitPhases z) (a : Ω) :
    phaseCoherence z a a - 1 = 0 := by
  rw [phaseCoherence_diag hz a, sub_self]

omit [Fintype Ω] [DecidableEq Ω] in
theorem phaseCoherence_normSq_sub {z : Ω → ℂ} (hz : UnitPhases z) (a b x y : Ω) :
    (1 / 2 : ℝ) * Complex.normSq (phaseCoherence z a b - phaseCoherence z x y) =
      1 - (phaseCoherence z y x * phaseCoherence z a b).re := by
  rw [Complex.normSq_sub, phaseCoherence_normSq hz a b, phaseCoherence_normSq hz x y]
  dsimp [phaseCoherence]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem trace_phaseProjector_mul_weightedLift {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z)) =
      ∑ x, ∑ y, ∑ a, ∑ b,
        (π.prob x : ℂ) * (π.prob y : ℂ) * (S.coupling a b x y : ℂ) *
          (phaseCoherence z y x * phaseCoherence z a b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    phaseProjector_entry, weightedLift_phase_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  calc
    sourceAmplitude π y * sourceAmplitude π x * phaseCoherence z y x *
        (sourceAmplitude π x * sourceAmplitude π y *
          ∑ a, ∑ b, (S.coupling a b x y : ℂ) * phaseCoherence z a b) =
      sourceAmplitude π x ^ 2 * sourceAmplitude π y ^ 2 *
        ∑ a, ∑ b, (S.coupling a b x y : ℂ) *
          (phaseCoherence z y x * phaseCoherence z a b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, (π.prob x : ℂ) * (π.prob y : ℂ) * (S.coupling a b x y : ℂ) *
          (phaseCoherence z y x * phaseCoherence z a b) := by
      simp only [sourceAmplitude_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem trace_phaseProjector_mul_weightedLift_re {S : CouplingSource Ω}
    (π : StationaryLaw S) (z : Ω → ℂ) :
    (Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))).re =
      ∑ x, ∑ y, ∑ a, ∑ b,
        π.prob x * π.prob y * S.coupling a b x y *
          (phaseCoherence z y x * phaseCoherence z a b).re := by
  rw [trace_phaseProjector_mul_weightedLift]
  simp only [← Complex.ofReal_mul, Complex.re_sum, Complex.re_ofReal_mul]

theorem sum_prob_prob_coupling {S : CouplingSource Ω} (π : StationaryLaw S) :
    (∑ x, ∑ y, ∑ a, ∑ b, π.prob x * π.prob y * S.coupling a b x y) = 1 := by
  simp only [← Finset.mul_sum, source_coupling_sum, mul_one, π.normalized]

/-- Scalar Rayleigh-Dirichlet phase-defect identity for `phaseProjector π z`. -/
theorem rayleigh_phaseDefect_eq {S : CouplingSource Ω} (π : StationaryLaw S)
    {z : Ω → ℂ} (hz : UnitPhases z) :
    1 - (Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))).re =
      (1 / 2 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b,
        π.prob x * π.prob y * S.coupling a b x y *
          Complex.normSq (phaseCoherence z a b - phaseCoherence z x y) := by
  rw [trace_phaseProjector_mul_weightedLift_re]
  calc
    1 - (∑ x, ∑ y, ∑ a, ∑ b,
        π.prob x * π.prob y * S.coupling a b x y *
          (phaseCoherence z y x * phaseCoherence z a b).re) =
      (∑ x, ∑ y, ∑ a, ∑ b, π.prob x * π.prob y * S.coupling a b x y) -
        (∑ x, ∑ y, ∑ a, ∑ b,
          π.prob x * π.prob y * S.coupling a b x y *
            (phaseCoherence z y x * phaseCoherence z a b).re) := by
      rw [sum_prob_prob_coupling π]
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      calc
        π.prob x * π.prob y * S.coupling a b x y -
            π.prob x * π.prob y * S.coupling a b x y *
              (phaseCoherence z y x * phaseCoherence z a b).re =
          π.prob x * π.prob y * S.coupling a b x y *
            (1 - (phaseCoherence z y x * phaseCoherence z a b).re) := by ring
        _ = (1 / 2 : ℝ) *
            (π.prob x * π.prob y * S.coupling a b x y *
              Complex.normSq (phaseCoherence z a b - phaseCoherence z x y)) := by
          rw [← phaseCoherence_normSq_sub hz a b x y]
          ring

/-- The one-step coalescing grand coupling refreshing both copies to a common
draw from `π`. -/
def coalescingSource (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) :
    CouplingSource Ω where
  kernel := fun a _ => π a
  coupling := fun a b _ _ => if a = b then π a else 0
  nonneg := by
    intro a b _ _
    split_ifs
    · exact le_of_lt (hpos a)
    · exact le_refl 0
  stochastic := fun _ => hsum
  marginal_left := by
    intro a _ _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  marginal_right := by
    intro b _ _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  absorbing := fun _ _ _ => rfl
  symmetric := by
    intro a b _ _
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]

/-- Canonical stationary law of `coalescingSource`. -/
def coalescingLaw (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) :
    StationaryLaw (coalescingSource π hpos hsum) where
  prob := π
  positive := hpos
  normalized := hsum
  stationary := by
    intro a
    change ∑ x, π a * π x = π a
    rw [← Finset.mul_sum, hsum, mul_one]

/-- The coalescing coupling maps every unit-phase projector directly to `sourceTarget`. -/
theorem weightedLift_coalescingSource_phaseProjector
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum))
    {z : Ω → ℂ} (hz : UnitPhases z) :
    weightedLift (coalescingSource π hpos hsum) πLaw (phaseProjector πLaw z) =
      sourceTarget πLaw := by
  apply sub_eq_zero.mp
  rw [← weightedLift_phaseDeviation]
  ext x y
  rw [weightedLift_phaseDeviation_entry, Matrix.zero_apply]
  have hterm (a b : Ω) :
      ((coalescingSource π hpos hsum).coupling a b x y : ℂ) * (phaseCoherence z a b - 1) = 0 := by
    change ((if a = b then π a else 0 : ℝ) : ℂ) * (phaseCoherence z a b - 1) = 0
    split_ifs with hab
    · subst hab
      rw [phaseCoherence_diag_sub_one hz a, mul_zero]
    · simp
  simp [hterm]

theorem rootVector_mem_phaseLattice_coalescingSource
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (o y : Ω) :
    rootVector o y ∈ phaseLattice (coalescingSource π hpos hsum) o := by
  apply AddSubgroup.subset_closure
  refine ⟨o, o, o, y, ?_, ?_⟩
  · simpa [coalescingSource] using hpos o
  · simp [rootVector_base]

/-- The integer phase lattice of `coalescingSource` is the full root lattice. -/
theorem phaseLattice_coalescingSource_eq_top
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (o : Ω) :
    phaseLattice (coalescingSource π hpos hsum) o = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro v
  rw [← rootVector_decomposition o v]
  apply AddSubgroup.sum_mem
  intro x _
  exact (phaseLattice (coalescingSource π hpos hsum) o).zsmul_mem
    (rootVector_mem_phaseLattice_coalescingSource π hpos hsum o x) _

/-- Convex combination of two couplings sharing the same one-copy kernel. -/
def convexSource (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : CouplingSource Ω where
  kernel := S₀.kernel
  coupling := fun a b x y => (1 - ε) * S₀.coupling a b x y + ε * S₁.coupling a b x y
  nonneg := by
    intro a b x y
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (S₀.nonneg a b x y))
      (mul_nonneg hε0 (S₁.nonneg a b x y))
  stochastic := S₀.stochastic
  marginal_left := by
    intro a x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₀.marginal_left,
      S₁.marginal_left, ← hker]
    ring
  marginal_right := by
    intro b x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₀.marginal_right,
      S₁.marginal_right, ← hker]
    ring
  absorbing := by
    intro a b x
    rw [S₀.absorbing, S₁.absorbing, ← hker]
    split_ifs <;> ring
  symmetric := by
    intro a b x y
    rw [S₀.symmetric a b x y, S₁.symmetric a b x y]

/-- Transport a stationary law along equal one-copy kernels. -/
def StationaryLaw.toRight {S₀ S₁ : CouplingSource Ω} (hker : S₀.kernel = S₁.kernel)
    (π : StationaryLaw S₀) : StationaryLaw S₁ where
  prob := π.prob
  positive := π.positive
  normalized := π.normalized
  stationary := by
    intro a
    simpa only [← hker] using π.stationary a

/-- Transport a stationary law to `convexSource`. -/
def StationaryLaw.toConvex {S₀ S₁ : CouplingSource Ω} (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) : StationaryLaw (convexSource S₀ S₁ hker ε hε0 hε1) where
  prob := π.prob
  positive := π.positive
  normalized := π.normalized
  stationary := π.stationary

@[simp] theorem StationaryLaw.toRight_sourceTarget {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (π : StationaryLaw S₀) :
    sourceTarget (π.toRight hker) = sourceTarget π := rfl

@[simp] theorem StationaryLaw.toConvex_sourceTarget {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) :
    sourceTarget (π.toConvex hker ε hε0 hε1) = sourceTarget π := rfl

@[simp] theorem StationaryLaw.toRight_phaseProjector {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (π : StationaryLaw S₀) (z : Ω → ℂ) :
    phaseProjector (π.toRight hker) z = phaseProjector π z := rfl

@[simp] theorem StationaryLaw.toConvex_phaseProjector {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) (z : Ω → ℂ) :
    phaseProjector (π.toConvex hker ε hε0 hε1) z = phaseProjector π z := rfl

/-- Linearity of `weightedLift` in the coupling under a shared stationary law. -/
theorem weightedLift_convexSource (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀) (A : Matrix Ω Ω ℂ) :
    weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1) A =
      ((1 - ε : ℝ) : ℂ) • weightedLift S₀ π A +
        (ε : ℂ) • weightedLift S₁ (π.toRight hker) A := by
  ext x y
  simp only [weightedLift, convexSource, StationaryLaw.toConvex, StationaryLaw.toRight,
    sourceAmplitude, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem weightedLift_convexSource_phaseDeviation (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) (z : Ω → ℂ)
    (h₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (h₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π) :
    weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
        (phaseDeviation π z) =
      ((1 - ε : ℝ) : ℂ) • phaseDeviation π z := by
  rw [weightedLift_convexSource]
  have hd0 : weightedLift S₀ π (phaseDeviation π z) = phaseDeviation π z := by
    rw [weightedLift_phaseDeviation, h₀, phaseDeviation]
  have hd1 : weightedLift S₁ (π.toRight hker) (phaseDeviation π z) = 0 := by
    change weightedLift S₁ (π.toRight hker) (phaseDeviation (π.toRight hker) z) = 0
    rw [weightedLift_phaseDeviation]
    change weightedLift S₁ (π.toRight hker) (phaseProjector π z) - sourceTarget π = 0
    rw [h₁, sub_self]
  rw [hd0, hd1, smul_zero, add_zero]

theorem iterated_weightedLift_phaseProjector (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) (z : Ω → ℂ)
    (h₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (h₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (m : ℕ) :
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (phaseProjector π z) =
      sourceTarget π + (((1 - ε) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) := by
  induction m with
  | zero =>
    simp [add_sub_cancel]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, weightedLift_add, weightedLift_smul]
    have htarget :
        weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
          (sourceTarget π) = sourceTarget π :=
      weightedLift_target (π.toConvex hker ε hε0 hε1)
    have hdev :
        weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
          (phaseProjector π z - sourceTarget π) =
        ((1 - ε : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) :=
      weightedLift_convexSource_phaseDeviation S₀ S₁ hker ε hε0 hε1 π z h₀ h₁
    rw [htarget, hdev, smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- Exact `m`-step near-phase slow-mixing identity for a convex-combination coupling. -/
theorem iterated_weightedLift_phaseDeviation (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) (z : Ω → ℂ)
    (h₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (h₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (m : ℕ) :
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (phaseProjector π z) - sourceTarget π =
      (((1 - ε) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) := by
  rw [iterated_weightedLift_phaseProjector S₀ S₁ hker ε hε0 hε1 π z h₀ h₁ m,
    add_sub_cancel_left]

theorem phaseLattice_le_convexSource_right (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : 0 < ε) (o : Ω) :
    phaseLattice S₁ o ≤ phaseLattice (convexSource S₀ S₁ hker ε hε0 hε1) o := by
  apply AddSubgroup.closure_mono
  rintro v ⟨a, b, x, y, hab, rfl⟩
  refine ⟨a, b, x, y, ?_, rfl⟩
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hε1) (S₀.nonneg a b x y))
    (mul_pos hε hab)

theorem phaseLattice_convexSource_eq_top_of_right (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : 0 < ε) (o : Ω) (htop : phaseLattice S₁ o = ⊤) :
    phaseLattice (convexSource S₀ S₁ hker ε hε0 hε1) o = ⊤ :=
  eq_top_iff.mpr (htop ▸ phaseLattice_le_convexSource_right S₀ S₁ hker ε hε0 hε1 hε o)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
