import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
/-!
# Unit phases fixed by the literal source lift

The convex rigidity step is proved from nonnegative source probabilities.
It assumes neither CP nor a pre-specified fixed-state conclusion.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def UnitPhases (z : Ω → ℂ) : Prop := ∀ x, Complex.normSq (z x) = 1

noncomputable def phaseCoherence (z : Ω → ℂ) (x y : Ω) : ℂ := z x * star (z y)

/-- The projector of the actual phase-modulated square-root vector. -/
noncomputable def phaseProjector {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) : Matrix Ω Ω ℂ :=
  fun x y => (sourceAmplitude π x * z x) * star (sourceAmplitude π y * z y)

theorem phaseProjector_entry {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (x y : Ω) :
    phaseProjector π z x y =
      sourceAmplitude π x * sourceAmplitude π y * phaseCoherence z x y := by
  simp only [phaseProjector, phaseCoherence, star_mul, sourceAmplitude_star]
  ring

omit [Fintype Ω] [DecidableEq Ω] in
theorem phaseCoherence_normSq {z : Ω → ℂ} (hz : UnitPhases z) (x y : Ω) :
    Complex.normSq (phaseCoherence z x y) = 1 := by
  change ∀ x, Complex.normSq (z x) = 1 at hz
  simp [phaseCoherence, Complex.normSq_mul, hz]

/-- Equality on the unit circle forces every positive-weight summand to agree. -/
private theorem unit_convex_rigidity {I : Type*} [Fintype I]
    (w : I → ℝ) (u : I → ℂ) (v : ℂ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hu : ∀ i, Complex.normSq (u i) = 1)
    (hv : Complex.normSq v = 1) (hmean : ∑ i, (w i : ℂ) * u i = v)
    (i : I) (hi : 0 < w i) : u i = v := by
  have hre : ∑ i, w i * (u i).re = v.re := by
    simpa using congrArg Complex.re hmean
  have him : ∑ i, w i * (u i).im = v.im := by
    simpa using congrArg Complex.im hmean
  have identity :
      (∑ i, w i * Complex.normSq (u i - v)) =
        2 * (∑ i, w i) -
          2 * ((∑ i, w i * (u i).re) * v.re + (∑ i, w i * (u i).im) * v.im) := by
    calc
      (∑ i, w i * Complex.normSq (u i - v)) =
          ∑ i, (2 * w i - 2 * ((w i * (u i).re) * v.re + (w i * (u i).im) * v.im)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.normSq_sub, hu j, hv]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_add_distrib]
  have sumzero : ∑ i, w i * Complex.normSq (u i - v) = 0 := by
    rw [identity, hw1, hre, him]
    rw [Complex.normSq_apply] at hv
    nlinarith
  have termzero : w i * Complex.normSq (u i - v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j) (Complex.normSq_nonneg _))).mp sumzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp termzero).resolve_left (ne_of_gt hi)))

theorem weightedLift_phase_entry {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (x y : Ω) :
    weightedLift S π (phaseProjector π z) x y =
      sourceAmplitude π x * sourceAmplitude π y *
        (∑ a, ∑ b, (S.coupling a b x y : ℂ) * phaseCoherence z a b) := by
  have term (a b : Ω) :
      sourceAmplitude π x * sourceAmplitude π y /
          (sourceAmplitude π a * sourceAmplitude π b) * (S.coupling a b x y : ℂ) *
            phaseProjector π z a b =
        sourceAmplitude π x * sourceAmplitude π y *
          ((S.coupling a b x y : ℂ) * phaseCoherence z a b) := by
    rw [phaseProjector_entry]
    field_simp [sourceAmplitude_ne_zero]
  simp only [weightedLift, term, Finset.mul_sum]

/-- The fixed-state equation is equivalent to the exact source support equations. -/
theorem phaseProjector_fixed_iff {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (hz : UnitPhases z) :
    weightedLift S π (phaseProjector π z) = phaseProjector π z ↔
      ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y := by
  classical
  constructor
  · intro h a b x y hab
    have hxy := congrFun (congrFun h x) y
    rw [weightedLift_phase_entry, phaseProjector_entry] at hxy
    have hmean := mul_left_cancel₀
      (mul_ne_zero (sourceAmplitude_ne_zero π x) (sourceAmplitude_ne_zero π y)) hxy
    apply unit_convex_rigidity
      (fun p : Ω × Ω => S.coupling p.1 p.2 x y)
      (fun p : Ω × Ω => phaseCoherence z p.1 p.2) (phaseCoherence z x y)
      (fun p => S.nonneg p.1 p.2 x y)
      (by simpa [Fintype.sum_prod_type] using source_coupling_sum (S := S) x y)
      (fun p => phaseCoherence_normSq hz p.1 p.2) (phaseCoherence_normSq hz x y)
      (by simpa [Fintype.sum_prod_type] using hmean) (a, b) hab
  · intro h
    ext x y
    rw [weightedLift_phase_entry, phaseProjector_entry]
    congr 1
    have term (a b : Ω) : (S.coupling a b x y : ℂ) * phaseCoherence z a b =
        (S.coupling a b x y : ℂ) * phaseCoherence z x y := by
      by_cases hc : S.coupling a b x y = 0
      · simp [hc]
      · rw [h a b x y (lt_of_le_of_ne (S.nonneg a b x y) (Ne.symm hc))]
    simp only [term, ← Finset.sum_mul, ← Complex.ofReal_sum, source_coupling_sum,
      Complex.ofReal_one, one_mul]

theorem phaseProjector_diagonal {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (hz : UnitPhases z) (x : Ω) :
    phaseProjector π z x x = (π.prob x : ℂ) := by
  rw [phaseProjector_entry]
  change sourceAmplitude π x * sourceAmplitude π x * (z x * (starRingEnd ℂ) (z x)) = _
  rw [Complex.mul_conj, hz x, Complex.ofReal_one, mul_one, ← pow_two,
    sourceAmplitude_sq]

theorem phaseProjector_density {S : CouplingSource Ω} (π : StationaryLaw S)
    (z : Ω → ℂ) (hz : UnitPhases z) :
    (phaseProjector π z).PosSemidef ∧ Matrix.trace (phaseProjector π z) = 1 ∧
      phaseProjector π z * phaseProjector π z = phaseProjector π z := by
  have norm (x : Ω) :
      (sourceAmplitude π x * z x) * star (sourceAmplitude π x * z x) = (π.prob x : ℂ) :=
    phaseProjector_diagonal π z hz x
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, phaseProjector_diagonal π z hz,
      ← Complex.ofReal_sum, π.normalized, Complex.ofReal_one]
  · ext x y
    change (∑ a, ((sourceAmplitude π x * z x) * star (sourceAmplitude π a * z a)) *
      ((sourceAmplitude π a * z a) * star (sourceAmplitude π y * z y))) = _
    calc
      _ = (sourceAmplitude π x * z x) *
          (∑ a, (sourceAmplitude π a * z a) * star (sourceAmplitude π a * z a)) *
            star (sourceAmplitude π y * z y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp only [norm, ← Complex.ofReal_sum, π.normalized, Complex.ofReal_one,
          mul_one, phaseProjector]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
