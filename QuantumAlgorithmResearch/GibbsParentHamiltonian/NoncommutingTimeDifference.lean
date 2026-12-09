import QuantumAlgorithmResearch.GibbsParentHamiltonian.KmsFamilyHilbert
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSharpModular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Complete noncommuting proposal displacement from actual time derivatives

The full proposal-family vector is differentiated along the original
matrix-exponential evolution. Exact same-Gibbs covariance, the derived
local interaction estimate and real-time propagation bound its derivative.
Integrating the derivative yields an exponential remainder with baseline
zero, without dividing by a gradient or by the local rate. Both time
orientations and every original single-site Pauli are retained. This is
the bare-source Duhamel estimate needed for Gaussian relative coercivity,
not a pointwise operator-norm error substituted for the collective bound.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem norm_curve_sub_le_exponential_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f fd : ℝ → E) (hf : ∀ s, HasDerivAt f (fd s) s) (hfd : Continuous fd)
    (κ B : ℝ) (hbound : ∀ s, ‖fd s‖ ≤ κ * Real.exp (κ * |s|) * B)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖f t - f 0‖ ≤ (Real.exp (κ * t) - 1) * B := by
  have hanti : ∀ s, HasDerivAt (fun u : ℝ => (Real.exp (κ * u) - 1) * B)
      (κ * Real.exp (κ * s) * B) s := by
    intro s
    convert (((hasDerivAt_id s).const_mul κ).exp.sub_const 1).mul_const B using 1
    · funext u
      simp only [Function.comp_def, id_eq]
    · simp only [id_eq, mul_one]
      ring
  have hint : IntervalIntegrable (fun s : ℝ => κ * Real.exp (κ * s) * B) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hanti s) hint
  simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, sub_zero] at heq
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (hfd.intervalIntegrable 0 t)]
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, ‖fd s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, κ * Real.exp (κ * s) * B :=
      intervalIntegral.integral_mono_on ht (hfd.norm.intervalIntegrable 0 t) hint (fun s hs => by
        simpa only [abs_of_nonneg hs.1] using hbound s)
    _ = _ := heq

/-- Integrating an actual derivative bound gives the exponential remainder
with baseline zero, in both time directions and without dividing by κ. -/
theorem norm_curve_sub_le_exponential
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f fd : ℝ → E) (hf : ∀ s, HasDerivAt f (fd s) s) (hfd : Continuous fd)
    (κ B : ℝ) (hbound : ∀ s, ‖fd s‖ ≤ κ * Real.exp (κ * |s|) * B) (t : ℝ) :
    ‖f t - f 0‖ ≤ (Real.exp (κ * |t|) - 1) * B := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using
      norm_curve_sub_le_exponential_of_nonneg f fd hf hfd κ B hbound t ht
  · have ht0 : 0 ≤ -t := le_of_lt (neg_pos.mpr (lt_of_not_ge ht))
    have hrev : ∀ s, HasDerivAt (fun u => f (-u)) (-(fd (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_smul, one_smul] using!
        (hf (-s)).scomp s (hasDerivAt_neg s)
    have hrevcont : Continuous (fun s => -(fd (-s))) := hfd.comp continuous_neg |>.neg
    have hrevbound (s : ℝ) : ‖-(fd (-s))‖ ≤ κ * Real.exp (κ * |s|) * B := by
      simpa only [norm_neg, abs_neg] using hbound (-s)
    have h := norm_curve_sub_le_exponential_of_nonneg (fun s => f (-s)) (fun s => -(fd (-s)))
      hrev hrevcont κ B hrevbound (-t) ht0
    simpa only [neg_neg, neg_zero, abs_of_neg (lt_of_not_ge ht)] using h


variable {D n : ℕ}

/-- Exact derivative of the entire physical commutator family as a genuine
Hilbert vector; the complex direction is the same original matrix flow. -/
theorem hasDerivAt_kmsCommutatorVector_evolved_family
    {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    (β t : ℝ) (A : P → Operator D) (Y : Operator D) :
    HasDerivAt (fun s => kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (A p)) Y)
      (kmsCommutatorVector (hermGibbs H hH β)
        (fun p => Complex.I • physicalRealTimeEvolution H hH t (H * A p - A p * H)) Y) t := by
  apply hasDerivAt_kmsCommutatorVector
  apply hasDerivAt_pi.mpr
  intro p
  rw [physicalRealTimeEvolution_commutator_hamiltonian]
  exact hasDerivAt_physicalRealTimeEvolution H hH t (A p)

variable {ι : Type*} [Fintype ι]

/-- Unsquared complete bare-gradient growth with the proved local rate. -/
theorem kmsCommutatorVector_localPauli_growth_sharp
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  have h := physicalNoncommutingPauliGradientSq_growth_of_sharp_local_strength
    w J hH β K hK0 k hk1 hk hK hsmall Y t
  rw [← kmsCommutatorVector_norm_sq, ← kmsCommutatorVector_norm_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have he (a : ℝ) : Real.exp (2 * a * |t|) = Real.exp (a * |t|) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [he] using h

/-- Complete first-source commutator control in the actual family Hilbert
norm. The sign here is [H,P], opposite the incidence convention. -/
theorem kmsCommutatorVector_firstSource_le_sharp
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) Y‖ ≤
      Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  let A : (Fin n × Fin 3) → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) := fun p =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J - pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p
  have hneg : (fun p => pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) = -A := by
    funext p
    dsimp only [A, Pi.neg_apply]
    abel
  rw [hneg]
  change ‖kmsCommutatorVectorCLM ρ Y (-A)‖ ≤ _
  rw [map_neg, norm_neg]
  change ‖kmsCommutatorVector ρ A Y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), kmsCommutatorVector_norm_sq, kmsCommutatorVector_norm_sq]
  exact physicalPauliDoubleCommutatorGradient_le_of_sharp_local_strength
    w J hH β K hK0 k hk1 hk hK hsmall Y


set_option maxHeartbeats 300000 in
/-- The actual full proposal-family displacement has an exponential
remainder with baseline zero. Every local proposal label and complex input
is retained; the local rate is derived, not supplied as a hypothesis. -/
theorem kmsCommutatorVector_localPauli_timeDifference_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y‖ ≤
      (Real.exp (Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2) * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2)
  let B := ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖
  let C : (Fin n × Fin 3) → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    fun p => H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H
  let f : ℝ → EuclideanSpace ℂ ((Fin n × Fin 3) ×
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) :=
    fun s => kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
  let fd : ℝ → EuclideanSpace ℂ ((Fin n × Fin 3) ×
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) :=
    fun s => kmsCommutatorVector ρ (fun p => Complex.I • physicalRealTimeEvolution H hH s (C p)) Y
  have hf : ∀ s, HasDerivAt f (fd s) s := fun s =>
    hasDerivAt_kmsCommutatorVector_evolved_family H hH β s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hAcont : Continuous (fun s : ℝ => fun p => Complex.I • physicalRealTimeEvolution H hH s (C p)) := by
    apply continuous_pi
    intro p
    exact (continuous_physicalRealTimeEvolution_source H hH (C p)).const_smul Complex.I
  have hfd : Continuous fd := continuous_kmsCommutatorVector ρ Y hAcont
  have hbound (s : ℝ) : ‖fd s‖ ≤ κ * Real.exp (κ * |s|) * B := by
    change ‖kmsCommutatorVector ρ (Complex.I • (fun p => physicalRealTimeEvolution H hH s (C p))) Y‖ ≤ _
    rw [kmsCommutatorVector_smul_family, norm_smul, Complex.norm_I, one_mul]
    rw [kmsCommutatorVector_norm_evolved_family H hH β s C Y]
    have hfirst := kmsCommutatorVector_firstSource_le_sharp w J hH β K hK0 k hk1 hk hK hsmall
      (physicalRealTimeEvolution H hH (-s) Y)
    have hgrowth := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall Y (-s)
    change ‖kmsCommutatorVector ρ C (physicalRealTimeEvolution H hH (-s) Y)‖ ≤
      κ * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution H hH (-s) Y)‖ at hfirst
    change ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution H hH (-s) Y)‖ ≤
      Real.exp (κ * |-s|) * B at hgrowth
    calc
      _ ≤ κ * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution H hH (-s) Y)‖ := hfirst
      _ ≤ κ * (Real.exp (κ * |-s|) * B) :=
        mul_le_mul_of_nonneg_left hgrowth (Real.sqrt_nonneg _)
      _ = _ := by rw [abs_neg]; ring
  have h := norm_curve_sub_le_exponential f fd hf hfd κ B hbound t
  have h0 : f 0 = kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y := by
    dsimp only [f]
    simp only [physicalRealTimeEvolution_zero]
  rw [h0] at h
  change ‖kmsCommutatorVector ρ
    ((fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤ _
  rw [kmsCommutatorVector_sub]
  exact h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
