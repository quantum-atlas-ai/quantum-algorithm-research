import QuantumAlgorithmResearch.GibbsParentHamiltonian.BalancedCarGradientGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Fixed-boundary CAR recovery with a real temperature-dependent path exponent.
The local path coefficients and actual Gaussian source certificates remain explicit. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {D : ℕ}

/-- The actual quadratic commutator envelope at dimensionless temperature theta. -/
noncomputable def carTemperatureKappa (θ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cosh (θ/2)^2

/-- The real path exponent retains the exact temperature dependence. -/
noncomputable def carTemperaturePathPower (θ : ℝ) : ℝ :=
  1/2+2*Real.log (Real.cosh (θ/2))/Real.log 2

/-- The original physical normalization adds one power of the chain length. -/
noncomputable def carTemperatureGapPower (θ : ℝ) : ℝ :=
  4+4*Real.log (Real.cosh (θ/2))/Real.log 2

theorem carTemperatureGapPower_eq (θ : ℝ) :
    carTemperatureGapPower θ=2*carTemperaturePathPower θ+3 := by
  unfold carTemperatureGapPower carTemperaturePathPower
  ring

theorem carTemperaturePathPower_ge_half (θ : ℝ) :
    (1/2:ℝ)≤carTemperaturePathPower θ := by
  have hc : 0≤Real.log (Real.cosh (θ/2)) :=
    Real.log_nonneg (Real.one_le_cosh _)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold carTemperaturePathPower
  have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hc) hl.le
  linarith only [h]

theorem carTemperaturePathPower_log (θ : ℝ) :
    carTemperaturePathPower θ=Real.log (carTemperatureKappa θ)/Real.log 2 := by
  have hs : Real.sqrt (2:ℝ)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : Real.cosh (θ/2)^2≠0 := pow_ne_zero _ (ne_of_gt (Real.cosh_pos _))
  have hl : Real.log (2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold carTemperatureKappa carTemperaturePathPower
  rw [Real.log_mul hs hc, Real.log_sqrt (by norm_num : (0:ℝ)≤2), Real.log_pow]
  field_simp
  ring

theorem carTemperatureKappa_ge_one (θ : ℝ) : 1≤carTemperatureKappa θ := by
  have hc := Real.one_le_cosh (θ/2)
  have hs : 1≤Real.sqrt (2:ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp := Real.sqrt_nonneg (2:ℝ)
    nlinarith
  have hc2 : 1≤Real.cosh (θ/2)^2 := by nlinarith only [hc]
  unfold carTemperatureKappa
  nlinarith only [mul_le_mul hs hc2 (by norm_num : (0:ℝ)≤1) (by positivity)]

/-- A rational exponential certificate proves the whole theta<=1 commutator cap. -/
theorem carTemperatureKappa_le_nine_fifths (θ : ℝ) (hθ : |θ|≤1) :
    carTemperatureKappa θ≤9/5 := by
  have heL : (27/10:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have heU : Real.exp 1≤(2719/1000:ℝ) := by linarith only [Real.exp_one_lt_d9]
  have hinv : (Real.exp 1)⁻¹≤(10/27:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<27/10) heL
    norm_num only [one_div, inv_div, inv_inv] at h ⊢
    exact h
  have hc1 : Real.cosh 1≤(309/200:ℝ) := by
    rw [Real.cosh_eq, Real.exp_neg]
    linarith only [heU,hinv]
  have hcθ : Real.cosh θ≤Real.cosh 1 :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_one] using hθ)
  have hdouble := Real.cosh_two_mul (θ/2)
  have hidentity := Real.cosh_sq_sub_sinh_sq (θ/2)
  have harg : 2*(θ/2)=θ := by ring
  rw [harg] at hdouble
  have hc2 : Real.cosh (θ/2)^2≤(509/400:ℝ) := by
    nlinarith only [hc1,hcθ,hdouble,hidentity]
  have hs : Real.sqrt (2:ℝ)≤99/70 := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp := Real.sqrt_nonneg (2:ℝ)
    nlinarith
  have hp := mul_le_mul hs hc2 (sq_nonneg _) (by norm_num : (0:ℝ)≤99/70)
  unfold carTemperatureKappa
  norm_num at hp ⊢
  linarith only [hp]

/-- The fixed overlap delta/2 yields the original raw-seed coefficient. -/
theorem car_fixed_anchor_coefficient (b δ : ℝ) (hb : 8≤b) (hδ : 0<δ) :
    (16+6*b)/(δ/2)≤16*b/δ := by
  have hnum : 32+12*b≤16*b := by linarith only [hb]
  have h := div_le_div_of_nonneg_right hnum hδ.le
  convert h using 1
  ring

/-- The power identity also covers a zero-length anchor path. -/
theorem car_rpow_square_mul (ell p : ℝ) (hell : 0≤ell) (hp : 0≤p) :
    (ell^p)^2*ell=ell^(2*p+1) := by
  calc
    (ell^p)^2*ell = ell^(p*2)*ell^(1:ℝ) := by
      rw [Real.rpow_mul hell,Real.rpow_two,Real.rpow_one]
    _ = ell^(p*2+1) := (Real.rpow_add_of_nonneg hell (by positivity) (by norm_num)).symm
    _ = ell^(2*p+1) := by congr 1; ring

/-- The local paired path estimate retains its specified longitudinal interval. -/
theorem car_temperature_path_sq
    {ι : Type*} (z w : ι → ℝ) (I : Finset ι) (k b σ ell p : ℝ)
    (hz : ∀ i, 0≤z i) (hk : 0≤k)
    (hell : 0≤ell) (hp : 0≤p) (hcard : (I.card:ℝ)≤2*ell)
    (hw : ∀ i∈I, w i≤12*b*ell^p/σ)
    (hpath : k≤Real.sqrt 2*∑ i∈I, w i*z i) :
    k^2≤(576*b^2/σ^2)*ell^(2*p+1)*∑ i∈I, z i^2 := by
  have hsum : ∑ i∈I, w i*z i≤(12*b*ell^p/σ)*∑ i∈I, z i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hw i hi) (hz i))
  have hbound := hpath.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ hk hbound 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ : ι => (1:ℝ)) z
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hc' : (∑ i∈I, z i)^2≤2*ell*∑ i∈I, z i^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hfac := mul_le_mul_of_nonneg_left hc' (sq_nonneg (12*b*ell^p/σ))
  have hroot : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hrewrite : (12*b*ell^p/σ)^2*(2*ell*∑ i∈I,z i^2)=
      (288*b^2/σ^2)*ell^(2*p+1)*∑ i∈I,z i^2 := by
    rw [←car_rpow_square_mul ell p hell hp]
    ring
  rw [hrewrite] at hfac
  simp only [mul_pow,hroot] at hsq
  calc
    k^2 ≤ 2*((12*b*ell^p/σ)^2*(∑ i∈I,z i)^2) := hsq
    _ ≤ 2*((288*b^2/σ^2)*ell^(2*p+1)*∑ i∈I,z i^2) :=
      mul_le_mul_of_nonneg_left hfac (by norm_num)
    _ = _ := by ring

/-- At most n paths with distance at most n/2 have the required real-power mass. -/
theorem car_temperature_distance_sum {n : ℕ} (hn : 2≤n)
    (ell : Fin n → ℝ) (p : ℝ) (hp : (1/2:ℝ)≤p)
    (hell : ∀ i, 0≤ell i) (hle : ∀ i, ell i≤(n:ℝ)/2) :
    ∑ i, (ell i)^(2*p+1)≤(n:ℝ)^(2*p+2)/4 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hq : (2:ℝ)≤2*p+1 := by linarith only [hp]
  have hden : (4:ℝ)≤(2:ℝ)^(2*p+1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hq
    norm_num only [Real.rpow_two, show (2:ℝ)^2=4 by norm_num] at h
    exact h
  calc
    ∑ i, (ell i)^(2*p+1) ≤ ∑ _i : Fin n, ((n:ℝ)/2)^(2*p+1) := by
      exact Finset.sum_le_sum (fun i _ =>
        Real.rpow_le_rpow (hell i) (hle i) (by linarith only [hp]))
    _ = (n:ℝ)*((n:ℝ)^(2*p+1)/(2:ℝ)^(2*p+1)) := by
      rw [Real.div_rpow hn0.le (by norm_num)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (n:ℝ)*((n:ℝ)^(2*p+1)/4) := by
      apply mul_le_mul_of_nonneg_left _ hn0.le
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn0.le _) (by norm_num) hden
    _ = (n:ℝ)^(2*p+2)/4 := by
      have heq : (n:ℝ)^(2*p+2)=(n:ℝ)^(2*p+1)*(n:ℝ) := by
        rw [show 2*p+2=(2*p+1)+1 by ring]
        exact Real.rpow_add_one hn0.ne' (2*p+1)
      rw [heq]
      ring

/-- The n-fold anchor cost is absorbed by the same real-power mass. -/
theorem car_temperature_anchor_mass (N p : ℝ) (hN : 2≤N) (hp : (1/2:ℝ)≤p) :
    N≤N^(2*p+2)/4 := by
  have hN0 : 0<N := by linarith only [hN]
  have hN2 : 4≤N^2 := by nlinarith only [hN]
  have hpow : N^3≤N^(2*p+2) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN] : 1≤N)
      (show (3:ℝ)≤2*p+2 by linarith only [hp])
    simpa only [Real.rpow_ofNat] using h
  have hN3 : 4*N≤N^3 := by
    have h := mul_le_mul_of_nonneg_right hN2 hN0.le
    nlinarith only [h]
  linarith only [hN3,hpow]


/-- A local interval certificate for the actual paired quadratic gradients.
Its size-dependent square budget is derived from these linear rows. -/
structure TemperatureCarPathSourceData
    {n : ℕ} {ρ : Operator D} {Q : Fin n × Fin 3 → Operator D}
    {C : Fin n → Operator D} {U A : Matrix (Fin n) (Fin n) ℂ}
    {b κ M η : ℝ} (d : CarAnchorSourceData ρ Q C U A b κ M η) (σ p : ℝ) where
  length : Fin n → ℕ
  length_le : ∀ i, 2*length i≤n
  interval : Fin n → Finset (Fin n)
  card_le : ∀ i, ((interval i).card:ℝ)≤2*(length i:ℝ)
  coefficient : Fin n → Fin n → ℝ
  coefficient_le : ∀ i, ∀ a∈interval i,
    coefficient i a≤12*b*(length i:ℝ)^p/σ
  paid : ∀ Y i, d.transportGradient Y i≤
    Real.sqrt 2*∑ a∈interval i, coefficient i a*carLongitudinalGradient ρ Q Y a

namespace TemperatureCarPathSourceData

variable {n : ℕ} {ρ : Operator D} {Q : Fin n × Fin 3 → Operator D}
  {C : Fin n → Operator D} {U A : Matrix (Fin n) (Fin n) ℂ}
  {b κ M η σ p : ℝ} {d : CarAnchorSourceData ρ Q C U A b κ M η}

theorem row_sq (q : TemperatureCarPathSourceData d σ p) (hp : 0≤p)
    (Y : Operator D) (i : Fin n) :
    d.transportGradient Y i^2≤(576*b^2/σ^2)*(q.length i:ℝ)^(2*p+1)*
      ∑ a∈q.interval i, carLongitudinalGradient ρ Q Y a^2 :=
  car_temperature_path_sq
    (carLongitudinalGradient ρ Q Y) (q.coefficient i) (q.interval i)
    (d.transportGradient Y i) b σ (q.length i:ℝ) p
    (fun _ => Real.sqrt_nonneg _) (d.transportGradient_nonneg Y i)
    (Nat.cast_nonneg _) hp (q.card_le i) (q.coefficient_le i) (q.paid Y i)

/-- Summing the real-power row estimates gives the explicit constant 144. -/
theorem sum_sq (q : TemperatureCarPathSourceData d σ p) (hn : 2≤n)
    (hp : (1/2:ℝ)≤p) (Y : Operator D) :
    ∑ i, d.transportGradient Y i^2≤
      (144*b^2*(n:ℝ)^(2*p+2)/σ^2)*carSourceGradient ρ Q Y^2 := by
  have hsum := car_temperature_distance_sum hn (fun i => (q.length i:ℝ)) p hp
    (fun _ => Nat.cast_nonneg _)
    (fun i => by have h : (2:ℝ)*(q.length i:ℝ)≤n := by exact_mod_cast q.length_le i
                 linarith only [h])
  have hcoefficient : (0:ℝ)≤576*b^2/σ^2 := by positivity
  have hZ : ∑ i, carLongitudinalGradient ρ Q Y i^2≤carSourceGradient ρ Q Y^2 :=
    carLongitudinalGradient_sq_sum ρ Q Y
  calc
    ∑ i, d.transportGradient Y i^2 ≤
        ∑ i, (576*b^2/σ^2)*(q.length i:ℝ)^(2*p+1)*
          ∑ a∈q.interval i, carLongitudinalGradient ρ Q Y a^2 :=
      Finset.sum_le_sum (fun i _ => q.row_sq (by linarith only [hp]) Y i)
    _ ≤ ∑ i, (576*b^2/σ^2)*(q.length i:ℝ)^(2*p+1)*carSourceGradient ρ Q Y^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg hcoefficient (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact (Finset.sum_le_univ_sum_of_nonneg
        (fun a => sq_nonneg (carLongitudinalGradient ρ Q Y a))).trans hZ
    _ = (576*b^2/σ^2)*(∑ i, (q.length i:ℝ)^(2*p+1))*carSourceGradient ρ Q Y^2 := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    _ ≤ (576*b^2/σ^2)*((n:ℝ)^(2*p+2)/4)*carSourceGradient ρ Q Y^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hcoefficient)
        (sq_nonneg _)
    _ = _ := by ring

end TemperatureCarPathSourceData

/-- The exact anchor and path constants give 25632 before dyadic rounding. -/
theorem car_temperature_square_budget
    (b κ σ δ M N p : ℝ)
    (hN : 2≤N) (hp : (1/2:ℝ)≤p) (hκ : 0≤κ) (hκcap : κ≤9/5)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M) :
    (400/9:ℝ)*(2*κ^2*N*(16*b/δ)^2+
      4*M^2*(144*b^2*N^(2*p+2)/σ^2))≤
      25632*b^2*M^2*N^(2*p+2)/(σ^2*δ^2) := by
  have hN0 : 0<N := by linarith only [hN]
  have hmass : 4*N≤N^(2*p+2) := by
    have h := car_temperature_anchor_mass N p hN hp
    linarith only [h]
  have hκ2 : κ^2≤81/25 := by nlinarith only [hκ,hκcap]
  have hσ2 : σ^2≤1/576 := by nlinarith only [hσ,hσcap]
  have hδ2 : δ^2≤1 := by nlinarith only [hδ,hδcap]
  have hM2 : 1≤M^2 := by nlinarith only [hM]
  have hproduct := mul_le_mul hκ2 hσ2 (sq_nonneg σ) (by norm_num : (0:ℝ)≤81/25)
  have hcore : 512*κ^2*N*σ^2≤(18/25:ℝ)*M^2*N^(2*p+2) := by
    have h1 := mul_le_mul_of_nonneg_right hproduct hN0.le
    have h2 := mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ)≤18/25)
    have h3 := mul_le_mul_of_nonneg_right hM2
      (mul_nonneg (by norm_num : (0:ℝ)≤18/25) (Real.rpow_nonneg hN0.le (2*p+2)))
    nlinarith only [h1,h2,h3]
  have hcommon : 0≤b^2*M^2*N^(2*p+2)/(σ^2*δ^2) := by positivity
  have hanchor :
      2*κ^2*N*(16*b/δ)^2≤(18/25:ℝ)*(b^2*M^2*N^(2*p+2)/(σ^2*δ^2)) := by
    calc
      2*κ^2*N*(16*b/δ)^2 = (512*κ^2*N*σ^2)*(b^2/(σ^2*δ^2)) := by
        field_simp
        ring
      _ ≤ ((18/25:ℝ)*M^2*N^(2*p+2))*(b^2/(σ^2*δ^2)) :=
        mul_le_mul_of_nonneg_right hcore (by positivity)
      _ = _ := by ring
  have hpath :
      4*M^2*(144*b^2*N^(2*p+2)/σ^2)≤
        576*(b^2*M^2*N^(2*p+2)/(σ^2*δ^2)) := by
    calc
      4*M^2*(144*b^2*N^(2*p+2)/σ^2) =
          δ^2*(576*(b^2*M^2*N^(2*p+2)/(σ^2*δ^2))) := by
        field_simp
        ring
      _ ≤ 1*(576*(b^2*M^2*N^(2*p+2)/(σ^2*δ^2))) :=
        mul_le_mul_of_nonneg_right hδ2 (mul_nonneg (by norm_num) hcommon)
      _ = _ := one_mul _
  have h := mul_le_mul_of_nonneg_left (add_le_add hanchor hpath)
    (by norm_num : (0:ℝ)≤400/9)
  convert h using 1
  ring

/-- The b=2^38 budget retains the exponent in the dyadic physical floor. -/
theorem car_temperature_square_budget_dyadic
    (κ σ δ M N p : ℝ)
    (hN : 2≤N) (hp : (1/2:ℝ)≤p) (hκ : 0≤κ) (hκcap : κ≤9/5)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M) :
    (400/9:ℝ)*(2*κ^2*N*(16*2^38/δ)^2+
      4*M^2*(144*(2^38)^2*N^(2*p+2)/σ^2))≤
      2^93*M^2*N^(2*p+2)/(3*σ^2*δ^2) := by
  apply (car_temperature_square_budget (2^38) κ σ δ M N p
    hN hp hκ hκcap hσ hσcap hδ hδcap hM).trans
  have hnum : (25632:ℝ)*(2^38)^2≤2^93/3 := by norm_num
  have h := mul_le_mul_of_nonneg_right hnum
    (show 0≤M^2*N^(2*p+2)/(σ^2*δ^2) by positivity)
  convert h using 1 <;> ring


/-- The rational cap yields the strict uniform exponent 47/10. -/
theorem carTemperatureGapPower_lt (θ : ℝ) (hθ : |θ|≤1) :
    carTemperatureGapPower θ<47/10 := by
  have hκ : 0<carTemperatureKappa θ := lt_of_lt_of_le (by norm_num) (carTemperatureKappa_ge_one θ)
  have hpow : carTemperatureKappa θ^20<(2:ℝ)^17 := by
    calc
      carTemperatureKappa θ^20 ≤ (9/5:ℝ)^20 :=
        pow_le_pow_left₀ hκ.le (carTemperatureKappa_le_nine_fifths θ hθ) _
      _ < (2:ℝ)^17 := by norm_num
  have hlog := Real.log_lt_log (pow_pos hκ 20) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp : carTemperaturePathPower θ<17/20 := by
    rw [carTemperaturePathPower_log]
    apply (div_lt_iff₀ hl).mpr
    nlinarith only [hlog]
  rw [carTemperatureGapPower_eq]
  linarith only [hp]

/-- The exact squared budget and original 1/(6n) normalization give the same
physical form and its actual minimum positive eigenvalue. -/
theorem physicalDllPlain_temperature_exact_of_carSource
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (b κ σ δ M p : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n a))
      C U A b κ M (δ/2))
    (q : TemperatureCarPathSourceData d σ p)
    (hb : 8≤b) (hp : (1/2:ℝ)≤p) (hκ : 1≤κ) (hκcap : κ≤9/5)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (σ^2*δ^2/(76896*b^2*M^2*(n:ℝ)^(2*p+3))) ∧
    σ^2*δ^2/(76896*b^2*M^2*(n:ℝ)^(2*p+3))≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hb0 : 0<b := by linarith only [hb]
  have hM0 : 0<M := by linarith only [hM]
  have hκ0 : 0≤κ := by linarith only [hκ]
  have hη : 0<δ/2 := by positivity
  have hB : 0<25632*b^2*M^2*(n:ℝ)^(2*p+2)/(σ^2*δ^2) := by positivity
  have hbudget := car_temperature_square_budget b κ σ δ M (n:ℝ) p
    hn2 hp hκ0 hκcap hσ hσcap hδ hδcap hM
  have hform := physicalDllPlain_formGap_of_carAnchorSource hn0 H hH β C U A
    b κ M (δ/2) (16*b/δ) (144*b^2*(n:ℝ)^(2*p+2)/σ^2)
    (25632*b^2*M^2*(n:ℝ)^(2*p+2)/(σ^2*δ^2)) d
    hb0.le hη hκ hM0.le (car_fixed_anchor_coefficient b δ hb hδ) hB
    hbudget (q.sum_sq hn hp) hcar
  have hpow : (n:ℝ)^(2*p+3)=(n:ℝ)^(2*p+2)*(n:ℝ) := by
    rw [show 2*p+3=(2*p+2)+1 by ring]
    exact Real.rpow_add_one hnR.ne' (2*p+2)
  have heq :
      1/(3*(n:ℝ)*(25632*b^2*M^2*(n:ℝ)^(2*p+2)/(σ^2*δ^2)))=
      σ^2*δ^2/(76896*b^2*M^2*(n:ℝ)^(2*p+3)) := by
    rw [hpow]
    field_simp
    norm_num
  rw [heq] at hform
  exact ⟨hform,physicalDllPlainPositiveGap_ge_formGap hn0 H hH β _ (by positivity) hform⟩

/-- Rounding the exact constant gives the sigma-delta floor with denominator 2^93. -/
theorem car_temperature_dyadic_floor (σ δ M N g : ℝ) (hM : 0<M) (hN : 0<N) :
    σ^2*δ^2/(2^93*M^2*N^g)≤
      σ^2*δ^2/(76896*(2^38)^2*M^2*N^g) := by
  apply div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ)<76896*(2^38)^2*M^2*N^g)
  have hnum : (76896:ℝ)*(2^38)^2≤2^93 := by norm_num
  have h := mul_le_mul_of_nonneg_right hnum
    (show 0≤M^2*N^g by positivity)
  convert h using 1 <;> ring

/-- The original overlap cost is paid before rounding the arbitrary-field floor. -/
theorem car_temperature_parameter_floor
    (β Jmin σ δ M N g : ℝ) (hM : 0<M) (hN : 0<N)
    (hσcost : β^2*Jmin^2≤24*σ) :
    β^4*Jmin^4*δ^2/(2^102*M^2*N^g)≤
      σ^2*δ^2/(76896*(2^38)^2*M^2*N^g) := by
  have hcost := pow_le_pow_left₀ (show 0≤β^2*Jmin^2 by positivity) hσcost 2
  have hnum : (76896:ℝ)*(2^38)^2*576≤2^102 := by norm_num
  have hcore : 76896*(2^38)^2*β^4*Jmin^4≤2^102*σ^2 := by
    have h1 := mul_le_mul_of_nonneg_left hcost (by positivity : (0:ℝ)≤76896*(2^38)^2)
    have h2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg σ)
    nlinarith only [h1,h2]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2^102*M^2*N^g)
    (by positivity : (0:ℝ)<76896*(2^38)^2*M^2*N^g)).mpr
  have h := mul_le_mul_of_nonneg_right hcore
    (show 0≤δ^2*M^2*N^g by positivity)
  nlinarith only [h]

/-- The bounded-field loss twelve is applied to the exact constant. -/
theorem car_temperature_bounded_parameter_floor
    (β Jmin σ δ M N g : ℝ) (hM : 0<M) (hN : 0<N)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2) :
    β^4*Jmin^4/(2^105*N^g)≤
      σ^2*δ^2/(76896*(2^38)^2*M^2*N^g) := by
  have hcost := pow_le_pow_left₀ (show 0≤β^2*Jmin^2 by positivity) hσcost 2
  have hpair := mul_le_mul hfield hcost
    (sq_nonneg (β^2*Jmin^2)) (show 0≤12*δ^2 by positivity)
  have hnum : (76896:ℝ)*(2^38)^2*12*576≤2^105 := by norm_num
  have hcore : 76896*(2^38)^2*M^2*β^4*Jmin^4≤2^105*σ^2*δ^2 := by
    have h1 := mul_le_mul_of_nonneg_left hpair (by positivity : (0:ℝ)≤76896*(2^38)^2)
    have h2 := mul_le_mul_of_nonneg_right hnum (show 0≤σ^2*δ^2 by positivity)
    nlinarith only [h1,h2]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2^105*N^g)
    (by positivity : (0:ℝ)<76896*(2^38)^2*M^2*N^g)).mpr
  have h := mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hN.le g)
  nlinarith only [h]

/-- The literal temperature exponent specializes the original physical source
consumer using the proved scalar kappa cap and half-power lower bound. -/
theorem physicalDllPlain_temperature_exact
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β J : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n a))
      C U A (2^38) (carTemperatureKappa (β*J)) M (δ/2))
    (q : TemperatureCarPathSourceData d σ (carTemperaturePathPower (β*J)))
    (hθ : |β*J|≤1)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (σ^2*δ^2/(76896*(2^38)^2*M^2*(n:ℝ)^carTemperatureGapPower (β*J))) ∧
    σ^2*δ^2/(76896*(2^38)^2*M^2*(n:ℝ)^carTemperatureGapPower (β*J))≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  simpa only [carTemperatureGapPower_eq] using
    physicalDllPlain_temperature_exact_of_carSource hn H hH β C U A
      (2^38) (carTemperatureKappa (β*J)) σ δ M (carTemperaturePathPower (β*J))
      d q (by norm_num) (carTemperaturePathPower_ge_half _) (carTemperatureKappa_ge_one _)
      (carTemperatureKappa_le_nine_fifths _ hθ) hσ hσcap hδ hδcap hM hcar

/-- The arbitrary finite uniform-field scalar parameters retain their explicit
delta and M factors at the original physical spectral endpoint. -/
theorem physicalDllPlain_temperature_parameter
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β J Jmin : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n a))
      C U A (2^38) (carTemperatureKappa (β*J)) M (δ/2))
    (q : TemperatureCarPathSourceData d σ (carTemperaturePathPower (β*J)))
    (hθ : |β*J|≤1)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hσcost : β^2*Jmin^2≤24*σ)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (β^4*Jmin^4*δ^2/(2^102*M^2*(n:ℝ)^carTemperatureGapPower (β*J))) ∧
    β^4*Jmin^4*δ^2/(2^102*M^2*(n:ℝ)^carTemperatureGapPower (β*J))≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have h := physicalDllPlain_temperature_exact hn H hH β J C U A σ δ M
    d q hθ hσ hσcap hδ hδcap hM hcar
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hle := car_temperature_parameter_floor β Jmin σ δ M (n:ℝ)
    (carTemperatureGapPower (β*J)) (by linarith only [hM]) hn0 hσcost
  refine ⟨car_formGap_weaken _ _ _ _ (by positivity) hle ?_ h.1,hle.trans h.2⟩
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X

/-- The bounded-field physical floor has denominator 2^105 and the literal
temperature-dependent exponent, with every local analytic input explicit. -/
theorem physicalDllPlain_temperature_bounded
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β J Jmin : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n a))
      C U A (2^38) (carTemperatureKappa (β*J)) M (δ/2))
    (q : TemperatureCarPathSourceData d σ (carTemperaturePathPower (β*J)))
    (hθ : |β*J|≤1)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (β^4*Jmin^4/(2^105*(n:ℝ)^carTemperatureGapPower (β*J))) ∧
    β^4*Jmin^4/(2^105*(n:ℝ)^carTemperatureGapPower (β*J))≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have h := physicalDllPlain_temperature_exact hn H hH β J C U A σ δ M
    d q hθ hσ hσcap hδ hδcap hM hcar
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hle := car_temperature_bounded_parameter_floor β Jmin σ δ M (n:ℝ)
    (carTemperatureGapPower (β*J)) (by linarith only [hM]) hn0 hσcost hfield
  refine ⟨car_formGap_weaken _ _ _ _ (by positivity) hle ?_ h.1,hle.trans h.2⟩
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X


/-- The strict exponent cap gives the uniform 47/10 scalar floor. -/
theorem car_temperature_uniform_floor (β Jmin N θ : ℝ)
    (hN : 1≤N) (hθ : |θ|≤1) :
    β^4*Jmin^4/(2^105*N^(47/10:ℝ))≤
      β^4*Jmin^4/(2^105*N^carTemperatureGapPower θ) := by
  have hN0 : 0<N := by linarith only [hN]
  apply div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ)<2^105*N^carTemperatureGapPower θ)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (carTemperatureGapPower_lt θ hθ).le)
    (by positivity)

/-- The complete physical source also has the uniform 47/10 bounded-field floor. -/
theorem physicalDllPlain_temperature_bounded_uniform
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β J Jmin : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun a => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n a))
      C U A (2^38) (carTemperatureKappa (β*J)) M (δ/2))
    (q : TemperatureCarPathSourceData d σ (carTemperaturePathPower (β*J)))
    (hθ : |β*J|≤1)
    (hσ : 0<σ) (hσcap : σ≤1/24) (hδ : 0<δ) (hδcap : δ≤1) (hM : 1≤M)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (β^4*Jmin^4/(2^105*(n:ℝ)^(47/10:ℝ))) ∧
    β^4*Jmin^4/(2^105*(n:ℝ)^(47/10:ℝ))≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have h := physicalDllPlain_temperature_bounded hn H hH β J Jmin C U A σ δ M
    d q hθ hσ hσcap hδ hδcap hM hσcost hfield hcar
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hle := car_temperature_uniform_floor β Jmin (n:ℝ) (β*J) hn1 hθ
  refine ⟨car_formGap_weaken _ _ _ _ (by positivity) hle ?_ h.1,hle.trans h.2⟩
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
