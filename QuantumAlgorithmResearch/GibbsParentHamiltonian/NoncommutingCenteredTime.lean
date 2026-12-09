import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTimeDifference
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSecondSource
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Collective symmetric-time displacement remainder, noncommuting case

The complete proposal-family Hilbert vector of the actual symmetric real-time
displacement `U_t P + U_{-t} P - 2 P` of every original single-site Pauli is
bounded by the quadratic exponential remainder
`2 * √2 * (exp(κ|t|) - 1 - κ|t|) * ‖D_P Y‖` with the derived local rate
`κ = noncommutingPauliSharpRate β K k = √(8 k² K² M²)`. The proof
differentiates the actual family curve twice: the second derivative is the
exact collective second commutator source `[H, [H, P_p]]` evolved by the same
unitary orbit, controlled by the delivered collective second-source estimate
`128 k⁴ K⁴ M⁴ = 2 κ⁴` together with same-Gibbs covariance and the bare growth
bound. Integrating the derivative of `f - f₀ - t f'₀` uses the scalar
antiderivative `√2 (exp(κ t) - 1 - κ t)` without dividing by κ, so the bound is
valid at κ = 0 and for both time signs; the linear terms cancel in the sum of
the two orientations. This is a collective Hilbert-vector bound on the whole
family, not an absolute operator norm of a single commutator.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ## Generic quadratic-remainder calculus

Integrating a bound on `f' - f'₀` of the form `B κ (exp (κ s) - 1)` gives the
remainder `B (exp (κ t) - 1 - κ t)` with the exact scalar antiderivative; no
division by κ occurs, so every statement is valid at κ = 0. -/

private theorem norm_curve_quadratic_remainder_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f fd : ℝ → E) (hf : ∀ s, HasDerivAt f (fd s) s) (hfd : Continuous fd)
    (B κ : ℝ)
    (hbound : ∀ s, ‖fd s - fd 0‖ ≤ B * κ * (Real.exp (κ * |s|) - 1))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖f t - f 0 - t • (fd 0)‖ ≤ B * (Real.exp (κ * t) - 1 - κ * t) := by
  have hsmul (s : ℝ) : HasDerivAt (fun u => u • (fd 0)) (fd 0) s := by
    simpa only [id_eq, one_smul] using! (hasDerivAt_id s).smul_const (fd 0)
  have hdc : ∀ s, HasDerivAt (fun u => f u - f 0 - u • (fd 0)) (fd s - fd 0) s := by
    intro s
    have hc : HasDerivAt (fun _ : ℝ => f 0) 0 s := hasDerivAt_const _ _
    have h1 : HasDerivAt (fun u => f u - f 0) (fd s) s := by
      simpa only [sub_zero] using! (hf s).fun_sub hc
    have h2 : HasDerivAt (fun u => u • (fd 0)) (fd 0) s := hsmul s
    simpa only [sub_zero] using! h1.fun_sub h2
  have hint : IntervalIntegrable (fun s => fd s - fd 0) volume 0 t :=
    (hfd.sub continuous_const).intervalIntegrable 0 t
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdc s) hint
  simp only [sub_self, zero_smul, sub_zero] at heq
  have hanti (s : ℝ) : HasDerivAt (fun u => (Real.exp (κ * u) - 1 - κ * u) * B)
      (B * κ * (Real.exp (κ * s) - 1)) s := by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (κ * u)) (κ * Real.exp (κ * s)) s :=
      (((hasDerivAt_id s).const_mul κ).exp).congr_deriv (by simp only [id, mul_one]; ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (κ * u) - 1 - κ * u)
        (κ * Real.exp (κ * s) - κ) s :=
      ((h1.sub_const 1).sub ((hasDerivAt_id s).const_mul κ)).congr_deriv
        (by simp only [mul_one])
    exact (h2.mul_const B).congr_deriv (by ring)
  have hint2 : IntervalIntegrable (fun s => B * κ * (Real.exp (κ * s) - 1)) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have heq2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hanti s) hint2
  simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, sub_zero] at heq2
  have hint1 : IntervalIntegrable (fun s => ‖fd s - fd 0‖) volume 0 t :=
    ((hfd.sub continuous_const).norm).intervalIntegrable 0 t
  calc ‖f t - f 0 - t • (fd 0)‖ = ‖∫ s in (0 : ℝ)..t, fd s - fd 0‖ := by rw [← heq]
    _ ≤ ∫ s in (0 : ℝ)..t, ‖fd s - fd 0‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, B * κ * (Real.exp (κ * s) - 1) :=
      intervalIntegral.integral_mono_on ht hint1
        hint2 (fun s hs => by simpa only [abs_of_nonneg hs.1] using hbound s)
    _ = (Real.exp (κ * t) - 1 - κ * t) * B := heq2
    _ = B * (Real.exp (κ * t) - 1 - κ * t) := by ring

/-- Quadratic exponential remainder for the centered curve `f - f₀ - t f'₀`,
in both time directions and without dividing by κ. -/
theorem norm_curve_quadratic_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f fd : ℝ → E) (hf : ∀ s, HasDerivAt f (fd s) s) (hfd : Continuous fd)
    (B κ : ℝ)
    (hbound : ∀ s, ‖fd s - fd 0‖ ≤ B * κ * (Real.exp (κ * |s|) - 1))
    (t : ℝ) :
    ‖f t - f 0 - t • (fd 0)‖ ≤ B * (Real.exp (κ * |t|) - 1 - κ * |t|) := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using
      norm_curve_quadratic_remainder_of_nonneg f fd hf hfd B κ hbound t ht
  · have ht0 : 0 ≤ -t := le_of_lt (neg_pos.mpr (lt_of_not_ge ht))
    have hfr : ∀ s, HasDerivAt (fun u => f (-u)) (-(fd (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_smul, one_smul] using!
        (hf (-s)).scomp s (hasDerivAt_neg s)
    have hfrcont : Continuous (fun s => -(fd (-s))) := hfd.comp continuous_neg |>.neg
    have hfrbound (s : ℝ) : ‖-(fd (-s)) - -(fd (-0 : ℝ))‖ ≤
        B * κ * (Real.exp (κ * |s|) - 1) := by
      rw [neg_zero, neg_sub_neg, norm_sub_rev]
      simpa only [abs_neg] using hbound (-s)
    have h := norm_curve_quadratic_remainder_of_nonneg (fun u => f (-u))
      (fun s => -(fd (-s))) hfr hfrcont B κ hfrbound (-t) ht0
    simp only [neg_neg, neg_zero, neg_smul, smul_neg] at h
    rw [abs_of_neg (lt_of_not_ge ht)]
    exact h

/-! ## Exact second derivative of the evolved family vector -/

variable {D n : ℕ}

/-- The second time derivative of the physical commutator-family vector is the
exact evolved second commutator source; the two factors of `i` give the sign. -/
theorem hasDerivAt_kmsCommutatorVector_second_evolved_family
    {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    (β t : ℝ) (A : P → Operator D) (Y : Operator D) :
    HasDerivAt (fun s => kmsCommutatorVector (hermGibbs H hH β)
        (fun p => Complex.I • physicalRealTimeEvolution H hH s
          (H * A p - A p * H)) Y)
      (-(kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t
          (H * (H * A p - A p * H) - (H * A p - A p * H) * H)) Y)) t := by
  have hsmul2 : ∀ (Z : P → Operator D),
      kmsCommutatorVector (hermGibbs H hH β)
        (fun p => Complex.I • (Complex.I • Z p)) Y
      = -(kmsCommutatorVector (hermGibbs H hH β) Z Y) := by
    intro Z
    have e1 : (fun p => Complex.I • (Complex.I • Z p)) =
        (Complex.I : ℂ) • ((Complex.I : ℂ) • Z) := rfl
    rw [e1, kmsCommutatorVector_smul_family, kmsCommutatorVector_smul_family,
      smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA' : HasDerivAt
      (fun s : ℝ => (fun p => Complex.I •
        physicalRealTimeEvolution H hH s (H * A p - A p * H)))
      (fun p => Complex.I • (Complex.I • physicalRealTimeEvolution H hH t
        (H * (H * A p - A p * H) - (H * A p - A p * H) * H))) t := by
    apply hasDerivAt_pi.mpr
    intro p
    have hd : HasDerivAt (fun s : ℝ => physicalRealTimeEvolution H hH s (H * A p - A p * H))
        (Complex.I • physicalRealTimeEvolution H hH t
          (H * (H * A p - A p * H) - (H * A p - A p * H) * H)) t := by
      have h := hasDerivAt_physicalRealTimeEvolution H hH t (H * A p - A p * H)
      rw [← physicalRealTimeEvolution_commutator_hamiltonian H hH t (H * A p - A p * H)] at h
      exact h
    exact hd.const_smul (Complex.I : ℂ)
  have hmain := hasDerivAt_kmsCommutatorVector (hermGibbs H hH β) Y hA'
  rw [hsmul2 (fun p => physicalRealTimeEvolution H hH t
    (H * (H * A p - A p * H) - (H * A p - A p * H) * H))] at hmain
  exact hmain

/-! ## Derived bound on the second derivative -/

variable {ι : Type*} [Fintype ι]

/-- The evolved collective second-source vector is bounded by
`√2 κ² exp(κ|t|) ‖D_P Y‖` with the derived rate
`κ = noncommutingPauliSharpRate β K k`, using same-Gibbs covariance, the
collective second-source estimate at `128 k⁴ K⁴ M⁴ = 2 κ⁴`, and the bare
growth bound. -/
theorem kmsCommutatorVector_evolvedSecondSource_le_sharp
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
          (secondSourceOperator w J p)) Y‖ ≤
      Real.sqrt 2 * noncommutingPauliSharpRate β K k ^ 2 *
        Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  have hX : 0 ≤ 8 * (k : ℝ) ^ 2 * K ^ 2 *
      noncommutingPauliLocalModularConstant β K k ^ 2 := by positivity
  have hκ : noncommutingPauliSharpRate β K k =
      Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) := rfl
  rw [kmsCommutatorVector_norm_evolved_family (pauliProductHamiltonian w J) hH β t
    (secondSourceOperator w J) Y]
  have hsrc := physicalPauliSecondSourceGradient_le_of_sharp_local_strength w J hH β K hK0 k
    hk1 hk hK hsmall (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)
  rw [← kmsCommutatorVector_norm_sq, ← kmsCommutatorVector_norm_sq] at hsrc
  have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall
    Y (-t)
  rw [abs_neg] at hg
  have h128 : 128 * (k : ℝ) ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant β K k ^ 4 =
      2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 := by ring
  rw [h128] at hsrc
  apply le_of_sq_le_sq _ (by positivity)
  rw [hκ, Real.sq_sqrt hX]
  have hassoc : (Real.sqrt 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) *
      Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) =
      ((Real.sqrt 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2)) *
      (Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖)) := by ring
  have h2 : (Real.sqrt 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
      noncommutingPauliLocalModularConstant β K k ^ 2)) ^ 2 =
      2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) ^ 2 =
      (Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|)) ^ 2 *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 :=
    mul_pow _ _ 2
  rw [hassoc, mul_pow (Real.sqrt 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
      noncommutingPauliLocalModularConstant β K k ^ 2))
      (Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖), h2, h3]
  calc ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (secondSourceOperator w J)
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖ ^ 2
      ≤ 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
          (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖ ^ 2 := hsrc
    _ ≤ 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 *
        ((Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
          ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hg 2) (by positivity)
    _ = 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 *
        ((Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) * |t|)) ^ 2 *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2) := by rw [h3]

/-! ## Main collective centered-time bound -/

set_option maxHeartbeats 400000 in
/-- The actual collective symmetric-time displacement of the complete local
proposal family satisfies the quadratic exponential remainder bound with the
derived rate `κ = noncommutingPauliSharpRate β K k`, valid at κ = 0 and for
both time signs, with all original proposals, axes and arbitrary complex input
retained. No pairwise commutation is assumed and no single-operator absolute
norm is substituted for the collective family Hilbert norm. -/
theorem kmsCommutatorVector_localPauli_centeredTimeDifference_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        + physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        - (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y‖ ≤
      2 * Real.sqrt 2 *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
          - noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  classical
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let G := ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖
  let f : ℝ → EuclideanSpace ℂ ((Fin n × Fin 3) ×
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) :=
    fun s => kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
  let fd : ℝ → EuclideanSpace ℂ ((Fin n × Fin 3) ×
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) :=
    fun s => kmsCommutatorVector ρ
      (fun p => Complex.I • physicalRealTimeEvolution H hH s
        (H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H)) Y
  let fdd : ℝ → EuclideanSpace ℂ ((Fin n × Fin 3) ×
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) :=
    fun s => -(kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH s (secondSourceOperator w J p)) Y)
  have hf : ∀ s, HasDerivAt f (fd s) s := fun s =>
    hasDerivAt_kmsCommutatorVector_evolved_family H hH β s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hdfd : ∀ s, HasDerivAt fd (fdd s) s := fun s =>
    hasDerivAt_kmsCommutatorVector_second_evolved_family H hH β s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hAcont : Continuous (fun s : ℝ => fun p => Complex.I •
      physicalRealTimeEvolution H hH s
        (H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H)) := by
    apply continuous_pi
    intro p
    exact (continuous_physicalRealTimeEvolution_source H hH _).const_smul (Complex.I : ℂ)
  have hfd : Continuous fd := continuous_kmsCommutatorVector ρ Y hAcont
  have hSScont : Continuous (fun s : ℝ => fun p =>
      physicalRealTimeEvolution H hH s (secondSourceOperator w J p)) := by
    apply continuous_pi
    intro p
    exact continuous_physicalRealTimeEvolution_source H hH _
  have hfdd : Continuous fdd :=
    (continuous_kmsCommutatorVector ρ Y hSScont).neg
  have hbounddd (s : ℝ) : ‖fdd s‖ ≤
      noncommutingPauliSharpRate β K k *
        Real.exp (noncommutingPauliSharpRate β K k * |s|) *
        (Real.sqrt 2 * noncommutingPauliSharpRate β K k * G) := by
    have h2 := kmsCommutatorVector_evolvedSecondSource_le_sharp w J hH β K hK0 k hk1 hk hK
      hsmall Y s
    have hrw : fdd s = -(kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH s
          (secondSourceOperator w J p)) Y) := rfl
    have hG' : G = ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := rfl
    rw [hrw, norm_neg, hG']
    have hstep := h2
    refine hstep.trans ?_
    exact le_of_eq (by ring)
  have hstageA := norm_curve_sub_le_exponential fd fdd hdfd hfdd
    (noncommutingPauliSharpRate β K k) (Real.sqrt 2 * noncommutingPauliSharpRate β K k * G)
    hbounddd
  have hmain : ∀ u : ℝ, ‖f u - f 0 - u • (fd 0)‖ ≤
      Real.sqrt 2 * G * (Real.exp (noncommutingPauliSharpRate β K k * |u|) - 1
        - noncommutingPauliSharpRate β K k * |u|) := by
    intro u
    exact norm_curve_quadratic_remainder f fd hf hfd (Real.sqrt 2 * G)
      (noncommutingPauliSharpRate β K k)
      (fun s => by
        have hA := hstageA s
        calc ‖fd s - fd 0‖ ≤ (Real.exp (noncommutingPauliSharpRate β K k * |s|) - 1) *
            (Real.sqrt 2 * noncommutingPauliSharpRate β K k * G) := hA
          _ = Real.sqrt 2 * G * noncommutingPauliSharpRate β K k *
              (Real.exp (noncommutingPauliSharpRate β K k * |s|) - 1) := by ring)
      u
  -- assemble the collective centered family from the two curve remainders
  have hfam : (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        + physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        - (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      (fun p => (physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) := by
    funext p
    module
  have h0 : f 0 = kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y := by
    dsimp only [f]
    simp only [physicalRealTimeEvolution_zero]
  have hft : f t = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y := rfl
  have hftm : f (-t) = kmsCommutatorVector ρ
      (fun p => physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y := rfl
  have hF : kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) + physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        - (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y
      = (f t - f 0 - t • (fd 0)) + (f (-t) - f 0 - (-t) • (fd 0)) := by
    have hstep1 : kmsCommutatorVector ρ
        ((fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y
      = kmsCommutatorVector ρ
          (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y -
        kmsCommutatorVector ρ
          (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y :=
      kmsCommutatorVector_sub _ _ _ _
    have hstep2 : kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y
      = kmsCommutatorVector ρ
          (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y -
        kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y :=
      kmsCommutatorVector_sub _ _ _ _
    have hstep3 : kmsCommutatorVector ρ
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
      = kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y -
        kmsCommutatorVector ρ
          (fun p => physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y :=
      kmsCommutatorVector_sub _ _ _ _
    rw [hfam]
    change kmsCommutatorVector ρ
        ((fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y = _
    rw [hstep1, hstep2, hstep3, ← hft, ← hftm, ← h0]
    simp only [neg_smul]
    module
  show ‖kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) + physicalRealTimeEvolution H hH (-t) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      - (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y‖ ≤ _
  rw [hF]
  calc ‖(f t - f 0 - t • (fd 0)) + (f (-t) - f 0 - (-t) • (fd 0))‖
      ≤ ‖f t - f 0 - t • (fd 0)‖ + ‖f (-t) - f 0 - (-t) • (fd 0)‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt 2 * G * (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
          - noncommutingPauliSharpRate β K k * |t|) +
        Real.sqrt 2 * G * (Real.exp (noncommutingPauliSharpRate β K k * |-t|) - 1
          - noncommutingPauliSharpRate β K k * |-t|) :=
        add_le_add (hmain t) (hmain (-t))
    _ = 2 * Real.sqrt 2 * (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
          - noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
          simp only [abs_neg]
          have hG' : G = ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := rfl
          rw [hG']
          ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
