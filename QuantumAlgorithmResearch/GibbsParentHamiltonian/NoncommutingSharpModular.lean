import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingLocalModular
import Mathlib.Analysis.Analytic.Binomial
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

/-!
# Support-fraction local modular control and the sharp noncommuting bare rate

The true rising-product coefficient is summed by the real binomial series,
retaining support fraction ell/k. This gives the actual original-coordinate
matrix-exponential multiplier (1-2 k K |z|)^(-ell/k), including empty probes,
without a separate all-order or modular premise. At the same total-H Gibbs
quarter times, left/right word costs combine through their support sum.
The one-site multiplier M^(1/k), with M=(1-|beta| k K/2)^(-1), recovers the
analytic complete bare-gradient rate 2 sqrt(2) k K M. Every source axis and
complex input remains; no pairwise-commutation premise is introduced.
The collective second-source and centered relative filtered coercivity are
separate obligations; these bare-gradient estimates alone are not a parent
comparison or a solution of the original arbitrary-temperature D08 endpoint.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
theorem ascPochhammer_eval_eq_range_product (a : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval a = ∏ j ∈ Finset.range m, (a + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

theorem factorial_mul_multichoose_eq_range_product (a : ℝ) (m : ℕ) :
    (m.factorial : ℝ) * Ring.multichoose a m =
      ∏ j ∈ Finset.range m, (a + (j : ℝ)) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
    ascPochhammer_eval_eq_range_product] at h
  exact h

theorem hasSum_rising_product_geometric (a r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun m : ℕ => Ring.multichoose a m * r ^ m) (1 / (1 - r) ^ a) := by
  have hmem : r ∈ Metric.eball (0 : ℝ) (1 : ENNReal) := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hmem
  convert h using 1
  · funext m
    simp [FormalMultilinearSeries.ofScalars, Ring.multichoose_eq, mul_comm]
  · simp


theorem support_growth_product_eq_multichoose (ell k m : ℕ) (hk : 0 < k) :
    (∏ j ∈ Finset.range m, ((ell + j * k : ℕ) : ℝ)) =
      (k : ℝ) ^ m * ((m.factorial : ℝ) * Ring.multichoose ((ell : ℝ) / k) m) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [factorial_mul_multichoose_eq_range_product]
  calc
    _ = ∏ j ∈ Finset.range m, ((k : ℝ) * ((ell : ℝ) / k + (j : ℝ))) := by
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      field_simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

variable {n : ℕ} {ι : Type*} [Fintype ι]
/-- The exact rising-product majorant retains the support fraction ell/k,
instead of rounding it to one or an integer number of local factors. -/
theorem norm_matrixExp_conj_pauliProduct_le_localRpow
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell)
    (z : ℂ) (hz : 2 * (k : ℝ) * K * ‖z‖ < 1) :
    ‖NormedSpace.exp (z • pauliProductHamiltonian w J) * pauliProduct L *
        NormedSpace.exp ((-z) • pauliProductHamiltonian w J)‖ ≤
      1 / (1 - 2 * (k : ℝ) * K * ‖z‖) ^ ((ell : ℝ) / k) := by
  have hr0 : 0 ≤ 2 * (k : ℝ) * K * ‖z‖ := by positivity
  apply (hasSum_hamiltonianCommutatorIterate (pauliProductHamiltonian w J) hH
    (pauliProduct L) z).norm_le_of_bounded
      (hasSum_rising_product_geometric ((ell : ℝ) / k) (2 * (k : ℝ) * K * ‖z‖) hr0 hz)
  intro m
  rw [norm_smul, norm_div, norm_pow]
  have hfac : ‖(m.factorial : ℂ)‖ = (m.factorial : ℝ) := by simp
  rw [hfac]
  calc
    _ ≤ (‖z‖ ^ m / (m.factorial : ℝ)) *
        ((2 * K) ^ m * ∏ j ∈ Finset.range m, ((ell + j * k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support w J K hK0 k hk hK m ell L hL)
        (by positivity)
    _ = _ := by
      rw [support_growth_product_eq_multichoose ell k m hk1]
      simp only [mul_pow]
      have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      field_simp


private theorem inverse_local_radius_rpow (β K : ℝ) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K < 2) (a : ℝ) :
    1 / (1 - 2 * (k : ℝ) * K * (|β| / 4)) ^ a =
      noncommutingPauliLocalModularConstant β K k ^ a := by
  have hd : 0 ≤ 1 - |β| * (k : ℝ) * K / 2 := by linarith
  rw [show 1 - 2 * (k : ℝ) * K * (|β| / 4) = 1 - |β| * (k : ℝ) * K / 2 by ring]
  rw [one_div, ← Real.inv_rpow hd]
  rfl

/-- Actual sharp multiplication keeps the input support exponent ell/k. -/
theorem norm_sharp_pauliProduct_le_noncommuting_rpow
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ ≤
      noncommutingPauliLocalModularConstant β K k ^ ((ell : ℝ) / k) := by
  have hz : ‖(((-β / 4 : ℝ) : ℂ))‖ = |β| / 4 := by simp
  have hr : 2 * (k : ℝ) * K * ‖(((-β / 4 : ℝ) : ℂ))‖ < 1 := by rw [hz]; nlinarith
  have h := norm_matrixExp_conj_pauliProduct_le_localRpow w J hH K hK0 k hk1 hk hK ell L hL
    (((-β / 4 : ℝ) : ℂ)) hr
  have hneg : -(((-β / 4 : ℝ) : ℂ)) = (((β / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [hneg, hz, inverse_local_radius_rpow β K k hsmall] at h
  rw [sharp_hermGibbs_eq_matrixExp_conj]
  exact h

/-- The opposite quarter-Gibbs conjugation obeys the same support-fraction
bound, even for non-Hermitian ordered probe words. -/
theorem norm_flat_pauliProduct_le_noncommuting_rpow
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell) :
    ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ ≤
      noncommutingPauliLocalModularConstant β K k ^ ((ell : ℝ) / k) := by
  have hz : ‖(((β / 4 : ℝ) : ℂ))‖ = |β| / 4 := by simp
  have hr : 2 * (k : ℝ) * K * ‖(((β / 4 : ℝ) : ℂ))‖ < 1 := by rw [hz]; nlinarith
  have h := norm_matrixExp_conj_pauliProduct_le_localRpow w J hH K hK0 k hk1 hk hK ell L hL
    (((β / 4 : ℝ) : ℂ)) hr
  have hneg : -(((β / 4 : ℝ) : ℂ)) = (((-β / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [hneg, hz, inverse_local_radius_rpow β K k hsmall] at h
  rw [flat_hermGibbs_eq_matrixExp_conj]
  exact h

/-- Prefix and suffix costs are charged jointly. No disjointness premise
is needed when the sum of their input-support bounds is at most k. -/
theorem norm_sharp_mul_norm_flat_le_noncommuting_joint_support
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ellL ellR : ℕ) (L R : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ellL)
    (hR : (pauliProductSupport R).card ≤ ellR) (hjoint : ellL + ellR ≤ k) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ *
        ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct R)‖ ≤
      noncommutingPauliLocalModularConstant β K k := by
  let M := noncommutingPauliLocalModularConstant β K k
  have hM : 1 ≤ M := one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hfrac : (ellL : ℝ) / k + (ellR : ℝ) / k ≤ 1 := by
    rw [← add_div]
    apply (div_le_one hkp).mpr
    exact_mod_cast hjoint
  calc
    _ ≤ M ^ ((ellL : ℝ) / k) * M ^ ((ellR : ℝ) / k) :=
      mul_le_mul
        (norm_sharp_pauliProduct_le_noncommuting_rpow w J hH β K hK0 k hk1 hk hK hsmall ellL L hL)
        (norm_flat_pauliProduct_le_noncommuting_rpow w J hH β K hK0 k hk1 hk hK hsmall ellR R hR)
        (norm_nonneg _) (Real.rpow_nonneg hM0 _)
    _ = M ^ ((ellL : ℝ) / k + (ellR : ℝ) / k) := (Real.rpow_add hMp _ _).symm
    _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM hfrac
    _ = M := Real.rpow_one M

/-- Actual same-Gibbs two-sided multiplication with the combined local cost. -/
theorem kmsNorm_pauliProduct_sandwich_le_noncommuting_joint_support
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ellL ellR : ℕ) (L R : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ellL)
    (hR : (pauliProductSupport R).card ≤ ellR) (hjoint : ellL + ellR ≤ k)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L * Y * pauliProduct R) ≤
      noncommutingPauliLocalModularConstant β K k *
        kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β) Y := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  have hρ : ρ.PosDef := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef _ hH β
  calc
    _ ≤ ‖flat ρ (pauliProduct R)‖ * kmsNorm ρ (pauliProduct L * Y) :=
      kmsNorm_mul_right_le_flat hρ (pauliProduct R) _
    _ ≤ ‖flat ρ (pauliProduct R)‖ * (‖sharp ρ (pauliProduct L)‖ * kmsNorm ρ Y) :=
      mul_le_mul_of_nonneg_left (kmsNorm_mul_left_le_sharp hρ (pauliProduct L) Y) (norm_nonneg _)
    _ = (‖sharp ρ (pauliProduct L)‖ * ‖flat ρ (pauliProduct R)‖) * kmsNorm ρ Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (norm_sharp_mul_norm_flat_le_noncommuting_joint_support w J hH β K hK0 k hk1 hk hK
        hsmall ellL ellR L R hL hR hjoint) (Real.sqrt_nonneg _)

noncomputable def noncommutingPauliSingleSiteModularConstant (β K : ℝ) (k : ℕ) : ℝ :=
  noncommutingPauliLocalModularConstant β K k ^ (1 / (k : ℝ))

theorem one_le_noncommutingPauliSingleSiteModularConstant
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hsmall : |β| * (k : ℝ) * K < 2) :
    1 ≤ noncommutingPauliSingleSiteModularConstant β K k :=
  Real.one_le_rpow (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall) (by positivity)

/-- The normalized word telescoping cost is at most one joint M factor. -/
theorem noncommutingSingleSiteModular_wordCost_le
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    noncommutingPauliSingleSiteModularConstant β K k ^ (k - 1) ≤
      noncommutingPauliLocalModularConstant β K k := by
  let M := noncommutingPauliLocalModularConstant β K k
  have hM : 1 ≤ M := one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hfrac : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    apply (div_le_one hkp).mpr
    exact_mod_cast Nat.sub_le k 1
  have heq : noncommutingPauliSingleSiteModularConstant β K k ^ (k - 1) =
      M ^ (((k - 1 : ℕ) : ℝ) / k) := by
    unfold noncommutingPauliSingleSiteModularConstant
    rw [← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul hM0]
    congr 1
    ring
  rw [heq]
  exact (Real.rpow_le_rpow_of_exponent_le hM hfrac).trans_eq (Real.rpow_one M)


/-- The single-site multiplier uses the actual 1/k exponent. -/
theorem norm_sharp_localPauli_le_noncommuting_singleSiteRpow
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2) (p : Fin n × Fin 3) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤
      noncommutingPauliSingleSiteModularConstant β K k := by
  have hL : (pauliProductSupport [p]).card ≤ 1 := by simp [pauliProductSupport]
  have h := norm_sharp_pauliProduct_le_noncommuting_rpow w J hH β K hK0 k hk1 hk hK hsmall
    1 [p] hL
  simpa [pauliProduct, noncommutingPauliSingleSiteModularConstant] using h

theorem norm_flat_localPauli_le_noncommuting_singleSiteRpow
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2) (p : Fin n × Fin 3) :
    ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤
      noncommutingPauliSingleSiteModularConstant β K k := by
  rw [norm_flat_eq_norm_sharp_of_isHermitian _ _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)]
  exact norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall p

private theorem noncommutingSharpIncidence_le (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk1 : 0 < k) (hsmall : |β| * (k : ℝ) * K < 2) :
    8 * (k : ℝ) ^ 2 * K ^ 2 * (noncommutingPauliSingleSiteModularConstant β K k ^ (k - 1)) ^ 2 ≤
      8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2 := by
  have hM0 : 0 ≤ noncommutingPauliSingleSiteModularConstant β K k :=
    le_trans zero_le_one (one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (pow_nonneg hM0 _)
    (noncommutingSingleSiteModular_wordCost_le β K hK0 k hk1 hsmall) 2

/-- The sharp support-fraction multiplier recovers the analytic all-axis
incidence coefficient 8 k² K² M², without an external multiplier premise. -/
theorem physicalPauliDoubleCommutatorGradient_le_of_sharp_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  have h := physicalGibbs_noncommutingDoubleCommutatorGradient_le w J hH β K
    (noncommutingPauliSingleSiteModularConstant β K k) hK0
    (one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall) Y
  exact h.trans (mul_le_mul_of_nonneg_right
    (noncommutingSharpIncidence_le β K hK0 k hk1 hsmall)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Actual complete noncommuting gradient propagation at the analytic bare
rate 2 sqrt(2) k K M, from original local strength alone. -/
theorem physicalNoncommutingPauliGradientSq_growth_of_sharp_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  have h := physicalNoncommutingPauliGradientSq_growth w J hH β K
    (noncommutingPauliSingleSiteModularConstant β K k) hK0
    (one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall) Y t
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sqrt_le_sqrt (noncommutingSharpIncidence_le β K hK0 k hk1 hsmall)

/-- The opposite time direction has the same sharp local rate. -/
theorem physicalNoncommutingPauliGradientSq_reverse_growth_of_sharp_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  have h := physicalNoncommutingPauliGradientSq_reverse_growth w J hH β K
    (noncommutingPauliSingleSiteModularConstant β K k) hK0
    (one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall) Y t
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sqrt_le_sqrt (noncommutingSharpIncidence_le β K hK0 k hk1 hsmall)

/-- The square-root coefficient equals the analytic bare-gradient rate. -/
theorem noncommutingSharpGradientRate_eq (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2) =
      2 * Real.sqrt 2 * (k : ℝ) * K * noncommutingPauliLocalModularConstant β K k := by
  have hM : 0 ≤ noncommutingPauliLocalModularConstant β K k :=
    le_trans zero_le_one (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hright : 0 ≤ 2 * Real.sqrt 2 * (k : ℝ) * K * noncommutingPauliLocalModularConstant β K k := by
    positivity
  have heq : 8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2 =
      (2 * Real.sqrt 2 * (k : ℝ) * K * noncommutingPauliLocalModularConstant β K k) ^ 2 := by
    simp only [mul_pow, hsq]
    ring
  rw [heq, Real.sqrt_sq_eq_abs, abs_of_nonneg hright]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
