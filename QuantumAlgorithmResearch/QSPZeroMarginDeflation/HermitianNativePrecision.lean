import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Executable fixed-grid numerical precision selection

Only rational coefficient/endpoint words, natural arithmetic and their binary
lengths are read. Real logarithms and norms below are proof objects. Grid and
locator/annulus selection, original-target rates and all-stage fees remain
separate. The selector is not a claim that its large integer controls are free.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Binary payload bound for a positive rational's real logarithm. -/
def hermitianNativeRationalLogCap (q : ℚ) : ℕ := q.num.natAbs.size+q.den.size

/-- Integer numerator mass bounds each literal rational bin; no norm oracle. -/
def hermitianNativeCoefficientCap {n : ℕ} (a : Vector GaussianRat (n+1)) : ℕ :=
  ∑ i : Fin (n+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs)

structure HermitianNativePrecisions where
  coefficientCap : ℕ
  logCap : ℕ
  expCap : ℕ
  finalFFT : ℕ
  logarithm : ℕ
  sampling : ℕ
  deriving Repr, DecidableEq

/-- These are ordinary finite parameters, selected without log/sample/factor
accuracy witnesses. s controls numerical coefficient error on a FIXED grid. -/
def hermitianNativePrecisions {n : ℕ} (k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) :
    HermitianNativePrecisions :=
  let M := hermitianNativeCoefficientCap a
  let L := hermitianNativeRationalLogCap α+hermitianNativeRationalLogCap β
  let R := 2^k*L
  let u := gaussianFFTPrecision k (2^(2*R)) s
  let h := u+2*R+4
  let t := gaussianFFTPrecision k L (h+2*k+2)
  let b := gaussianFFTPrecision k M (t+α.den.size+2)
  ⟨M,L,R,u,t,b⟩

/-- The actual existing integer/log/exp program uses the selected parameters. -/
def hermitianNativeSelectedExp {n : ℕ} (k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) :
    HermitianNativeExpRun n k :=
  let p := hermitianNativePrecisions k s a α β
  hermitianNativeExp p.sampling k p.logarithm p.expCap p.finalFFT a

noncomputable section

private theorem nat_log_bit_bound (n : ℕ) (hn : 0<n) :
    0≤Real.log (n:ℝ) ∧ Real.log (n:ℝ)≤(n.size:ℝ) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : (n:ℝ)≤(2:ℝ)^n.size := by exact_mod_cast (Nat.lt_size_self n).le
  have hh := Real.log_le_log (Nat.cast_pos.mpr hn) hp
  rw [Real.log_pow] at hh
  have htwo : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  refine ⟨Real.log_nonneg hn1,?_⟩
  exact hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg n.size))

/-- Positive endpoint bit lengths bound log magnitude, including values >1. -/
theorem hermitian_native_rational_log_cap (q : ℚ) (hq : 0<q) :
    |Real.log (q:ℝ)|≤(hermitianNativeRationalLogCap q:ℝ) := by
  have hn : 0<q.num := Rat.num_pos.mpr hq
  have he : (q.num.natAbs:ℤ)=q.num := by rw [Int.natCast_natAbs,abs_of_pos hn]
  have heR : (q.num.natAbs:ℝ)=(q.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) he
  have hp : 0<q.num.natAbs := by omega
  have hN := nat_log_bit_bound q.num.natAbs hp
  have hD := nat_log_bit_bound q.den q.den_pos
  rw [Rat.cast_def,← heR,Real.log_div (by positivity) (by positivity)]
  unfold hermitianNativeRationalLogCap
  push_cast
  exact abs_le.mpr ⟨by linarith [hN.1,hD.2],by linarith [hN.2,hD.1]⟩

/-- A positive rational endpoint supplies a dyadic lower bound from its own
encoded denominator, not a supplied inverse-condition number. -/
theorem hermitian_native_rational_lower (q : ℚ) (hq : 0<q) :
    1/(2:ℝ)^q.den.size≤(q:ℝ) := by
  have hn : (1:ℝ)≤(q.num:ℝ) := by exact_mod_cast (Rat.num_pos.mpr hq)
  have hD : (q.den:ℝ)≤(2:ℝ)^q.den.size := by exact_mod_cast (Nat.lt_size_self q.den).le
  have hDp : (0:ℝ)<q.den := Nat.cast_pos.mpr q.den_pos
  rw [Rat.cast_def]
  calc
    _ ≤ 1/(q.den:ℝ) := (div_le_div_iff₀ (by positivity) hDp).mpr (by simpa using hD)
    _ ≤ _ := div_le_div_of_nonneg_right hn hDp.le

private theorem rational_abs_numerator (q : ℚ) : |(q:ℝ)|≤(q.num.natAbs:ℝ) := by
  have hN : |(q.num:ℝ)|=(q.num.natAbs:ℝ) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs q.num)
    simpa only [Int.cast_natCast,Int.cast_abs] using h.symm
  rw [Rat.cast_def,abs_div]
  rw [show |(q.den:ℝ)|=(q.den:ℝ) from abs_of_nonneg (Nat.cast_nonneg q.den),hN]
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)

private theorem pair_numerator_bound (q : GaussianRat) :
    ‖gaussianRatComplex q‖≤((q.1.num.natAbs+q.2.num.natAbs:ℕ):ℝ) := by
  have hnorm : ‖gaussianRatComplex q‖≤|(q.1:ℝ)|+|(q.2:ℝ)| := by
    simpa [gaussianRatComplex] using Complex.norm_le_abs_re_add_abs_im (gaussianRatComplex q)
  exact hnorm.trans (by push_cast;exact add_le_add (rational_abs_numerator q.1) (rational_abs_numerator q.2))

private theorem coefficient_cap_bound (n : ℕ) (a : Vector GaussianRat (n+1)) (i : Fin (n+1)) :
    ‖gaussianRatComplex a[i.val]‖≤(hermitianNativeCoefficientCap a:ℝ) := by
  have hi : a[i.val].1.num.natAbs+a[i.val].2.num.natAbs≤hermitianNativeCoefficientCap a :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a[j.val].1.num.natAbs+a[j.val].2.num.natAbs)) (Finset.mem_univ i)
  exact (pair_numerator_bound a[i.val]).trans (by exact_mod_cast hi)

/-- The actual coefficient norm SUM also fits the integer numerator cap.
This is stronger than separately bounding every coefficient by the same cap. -/
theorem hermitian_native_sum_norm_cap (n : ℕ) (a : Vector GaussianRat (n+1)) :
    (∑ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖)≤(hermitianNativeCoefficientCap a:ℝ) := by
  calc
    _ ≤ ∑ i : Fin (n+1), ((a[i.val].1.num.natAbs+a[i.val].2.num.natAbs:ℕ):ℝ) :=
      Finset.sum_le_sum (fun i _ => pair_numerator_bound a[i.val])
    _ = _ := by simp only [hermitianNativeCoefficientCap,Nat.cast_sum]

/-- A route diagnostic: N times the ACTUAL scalar Taylor cutoff for a
successful selected tail has a quadratic lower bound. This is a recurrence-
term budget, not a theorem about host time, bits, live space or failed guards. -/
theorem hermitian_native_selected_exp_terms_lower (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) :
    let p := hermitianNativePrecisions k s a α β
    4*(2^k)^2*p.logCap≤2^k*gaussianExpTerms (p.expCap+1) (p.finalFFT+2) := by
  dsimp only
  let p := hermitianNativePrecisions k s a α β
  have hs := gaussian_exp_scale_bound (p.expCap+1)
  have ht : 4*p.expCap≤gaussianExpTerms (p.expCap+1) (p.finalFFT+2) := by
    unfold gaussianExpTerms
    omega
  calc
    _ = 2^k*(4*p.expCap) := by dsimp [p,hermitianNativePrecisions];ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

private theorem half_budget_domination (k t L : ℕ) (window η : ℝ)
    (hw0 : 0≤window) (hw : window≤(L:ℝ)) (hη0 : 0≤η) (hη : η≤2*(2/(2:ℝ)^t)) :
    hermitianNativeHalfBudget k t window η≤
      2*(3:ℝ)^k*((3:ℝ)^k*(2/(2:ℝ)^t+(k:ℝ)*((L:ℝ)+1)*(2/(2:ℝ)^t))) := by
  let A := (3:ℝ)^k
  let δ := 2/(2:ℝ)^t
  let C := (k:ℝ)*((L:ℝ)+1)*δ
  have hA : 1≤A := one_le_pow₀ (by norm_num)
  have hC : 0≤C := by dsimp [C,δ];positivity
  have hδ : 0≤δ := by dsimp [δ];positivity
  have hterm : (k:ℝ)*(window+1)*δ≤C := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) hδ
  have hcoef : hermitianNativeCoefficientBudget k t window η≤A*(2*δ+C) := by
    have hnonneg : 0≤A*(η+(k:ℝ)*(window+1)*δ) := by positivity
    calc
      _ = (A*(η+(k:ℝ)*(window+1)*δ))/(2:ℝ)^k := rfl
      _ ≤ A*(η+(k:ℝ)*(window+1)*δ) := div_le_self hnonneg (one_le_pow₀ (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hη hterm) (by dsimp [A];positivity)
  have hsmall : 2/(2:ℝ)^(t+k+1)≤δ := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hthird : (k:ℝ)*(window+1)*(2/(2:ℝ)^(t+k+1))≤C :=
    (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hterm
  have hCA : C≤A*C := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hC]
  calc
    _ ≤ A*(A*(2*δ+C)+C) := mul_le_mul_of_nonneg_left (add_le_add hcoef hthird) (by dsimp [A];positivity)
    _ ≤ A*(A*(2*δ+C)+A*C) := mul_le_mul_of_nonneg_left (add_le_add (le_refl (A*(2*δ+C))) hCA) (by dsimp [A];positivity)
    _ = _ := by dsimp [A,δ,C];ring

/-- Shared finite-word selection for an arbitrary requested HALF-error exponent.
The target is a natural work control, not an intermediate accuracy witness. -/
theorem hermitian_native_half_precision_budget (n k h : ℕ) (a : Vector GaussianRat (n+1))
    (α β : ℚ) (hα : 0<α) (hβ : 0<β) :
    let M := hermitianNativeCoefficientCap a
    let l := hermitianNativeRationalLogCap α+hermitianNativeRationalLogCap β
    let t := gaussianFFTPrecision k l (h+2*k+2)
    let b := gaussianFFTPrecision k M (t+α.den.size+2)
    let E := hermitianNativeSampleBudget k b (M:ℝ)
    let L := hermitianNativeLogWindow (α:ℝ) (β:ℝ)
    let η := hermitianNativeLogBudget k b t (M:ℝ) (α:ℝ)
    1≤b ∧ 1≤t ∧ (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤(M:ℝ)) ∧
    E<(α:ℝ) ∧ L≤(l:ℝ) ∧ hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^h := by
  let M := hermitianNativeCoefficientCap a
  let l := hermitianNativeRationalLogCap α+hermitianNativeRationalLogCap β
  let t := gaussianFFTPrecision k l (h+2*k+2)
  let b := gaussianFFTPrecision k M (t+α.den.size+2)
  let E := hermitianNativeSampleBudget k b (M:ℝ)
  let L := hermitianNativeLogWindow (α:ℝ) (β:ℝ)
  let η := hermitianNativeLogBudget k b t (M:ℝ) (α:ℝ)
  change 1≤b ∧ 1≤t ∧ (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤(M:ℝ)) ∧
    E<(α:ℝ) ∧ L≤(l:ℝ) ∧ hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^h
  have hb : 1≤b := by dsimp [b,gaussianFFTPrecision];omega
  have ht : 1≤t := by dsimp [t,gaussianFFTPrecision];omega
  have hαR : (0:ℝ)<α := by exact_mod_cast hα
  have hL : L≤(l:ℝ) := by
    apply max_le
    · have hc := hermitian_native_rational_log_cap α hα
      have hl : hermitianNativeRationalLogCap α≤l := by dsimp [l];omega
      exact hc.trans (by exact_mod_cast hl)
    · have hc := hermitian_native_rational_log_cap β hβ
      have hl : hermitianNativeRationalLogCap β≤l := by dsimp [l];omega
      exact hc.trans (by exact_mod_cast hl)
  have hL0 : 0≤L := (abs_nonneg (Real.log (α:ℝ))).trans (le_max_left _ _)
  have hE0 : 0≤E := by dsimp [E,hermitianNativeSampleBudget];positivity
  have hE := gaussian_fft_precision_budget k M (t+α.den.size+2)
  change E≤1/(2:ℝ)^(t+α.den.size+2) at hE
  have hrelative : E≤(α:ℝ)/(2:ℝ)^(t+2) := by
    calc
      _ ≤ 1/(2:ℝ)^(t+α.den.size+2) := hE
      _ = (1/(2:ℝ)^α.den.size)/(2:ℝ)^(t+2) := by
        rw [show t+α.den.size+2=α.den.size+(t+2) by omega,pow_add]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (hermitian_native_rational_lower α hα) (by positivity)
  have hpow4 : (4:ℝ)≤(2:ℝ)^(t+2) := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hquarter : E≤(α:ℝ)/4 := hrelative.trans
    (div_le_div_of_nonneg_left hαR.le (by norm_num) hpow4)
  have hguard : E<(α:ℝ) := by linarith
  have hgap : (α:ℝ)/2≤(α:ℝ)-E := by linarith
  have hgapPos : 0<(α:ℝ)-E := by linarith
  have hratio : E/((α:ℝ)-E)≤2/(2:ℝ)^t := by
    calc
      _ ≤ E/((α:ℝ)/2) := div_le_div_of_nonneg_left hE0 (by positivity) hgap
      _ ≤ ((α:ℝ)/(2:ℝ)^(t+2))/((α:ℝ)/2) :=
        div_le_div_of_nonneg_right hrelative (by positivity)
      _ = (1/2:ℝ)/(2:ℝ)^t := by rw [pow_add];norm_num;field_simp [hαR.ne'];ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1/2:ℝ)≤2) (by positivity)
  have hη : η≤2*(2/(2:ℝ)^t) := by dsimp [η,hermitianNativeLogBudget];linarith
  have hη0 : 0≤η := by dsimp [η,hermitianNativeLogBudget];positivity
  have hhalf := half_budget_domination k t l L η hL0 hL hη0 hη
  have hG := gaussian_fft_precision_budget k l (h+2*k+2)
  change (3:ℝ)^k*(2/(2:ℝ)^t+(k:ℝ)*((l:ℝ)+1)*(2/(2:ℝ)^t))≤
    1/(2:ℝ)^(h+2*k+2) at hG
  have h3 : (3:ℝ)^k≤(2:ℝ)^(2*k) := by
    calc
      _ ≤ ((2:ℝ)^2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := by rw [← pow_mul]
  have hH : hermitianNativeHalfBudget k t L η≤1/(2:ℝ)^h := by
    calc
      _ ≤ 2*(3:ℝ)^k*((3:ℝ)^k*(2/(2:ℝ)^t+(k:ℝ)*((l:ℝ)+1)*(2/(2:ℝ)^t))) := hhalf
      _ ≤ 2*(3:ℝ)^k*(1/(2:ℝ)^(h+2*k+2)) := mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ 2*(2:ℝ)^(2*k)*(1/(2:ℝ)^(h+2*k+2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = (1/2:ℝ)/(2:ℝ)^h := by rw [pow_add,pow_add];norm_num;field_simp;ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1/2:ℝ)≤1) (by positivity)
  exact ⟨hb,ht,coefficient_cap_bound n a,hguard,hL,hH⟩

/-- The original full-norm selector retains its exact public contract. Its
half-precision proof now shares the same input-word lemma as the split route. -/
theorem hermitian_native_selected_budgets (n k s : ℕ) (a : Vector GaussianRat (n+1))
    (α β : ℚ) (hα : 0<α) (hβ : 0<β) :
    let p := hermitianNativePrecisions k s a α β
    let E := hermitianNativeSampleBudget k p.sampling (p.coefficientCap:ℝ)
    let L := hermitianNativeLogWindow (α:ℝ) (β:ℝ)
    let η := hermitianNativeLogBudget k p.sampling p.logarithm (p.coefficientCap:ℝ) (α:ℝ)
    1≤p.sampling ∧ 1≤p.logarithm ∧ 1≤p.finalFFT ∧
    (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤(p.coefficientCap:ℝ)) ∧
    E<(α:ℝ) ∧ (2:ℝ)^k*L≤(p.expCap:ℝ) ∧
    hermitianNativeHalfBudget k p.logarithm L η≤1/(2:ℝ)^(p.finalFFT+2*p.expCap+4) ∧
    hermitianNativeFinalBudget k p.expCap p.finalFFT≤1/(2:ℝ)^(s+k) := by
  let p := hermitianNativePrecisions k s a α β
  obtain ⟨hb,ht,ha,hguard,hL,hH⟩ := hermitian_native_half_precision_budget n k
    (p.finalFFT+2*p.expCap+4) a α β hα hβ
  have hu : 1≤p.finalFFT := by dsimp [p,hermitianNativePrecisions,gaussianFFTPrecision];omega
  have hR : (2:ℝ)^k*hermitianNativeLogWindow (α:ℝ) (β:ℝ)≤(p.expCap:ℝ) := by
    calc
      _ ≤ (2:ℝ)^k*(p.logCap:ℝ) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by dsimp [p,hermitianNativePrecisions];push_cast;rfl
  have hfinal := gaussian_fft_precision_budget k (2^(2*p.expCap)) s
  have hfinalFFT : p.finalFFT = gaussianFFTPrecision k (2^(2*p.expCap)) s := rfl
  have hF : hermitianNativeFinalBudget k p.expCap p.finalFFT≤1/(2:ℝ)^(s+k) := by
    calc
      _ ≤ (1/(2:ℝ)^s)/(2:ℝ)^k := by
        apply div_le_div_of_nonneg_right ?_ (by positivity)
        simpa only [hfinalFFT,Nat.cast_pow,Nat.cast_ofNat] using hfinal
      _ = _ := by rw [pow_add];field_simp
  exact ⟨hb,ht,hu,ha,hguard,hR,hH,hF⟩

/-- The selected numerical parameters make the actual finite producer succeed
for the original rational profile class on the fixed fitting grid. There are no
caller-supplied FFT/log/half/exp accuracy or precision-budget hypotheses. -/
theorem hermitian_native_selected_exp_correct (n k s : ℕ) (a : Vector GaussianRat (n+1))
    (α β : ℚ) (hα : 0<α) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      (α:ℝ)≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤(β:ℝ)) :
    let p := hermitianNativePrecisions k s a α β
    let run := hermitianNativeSelectedExp k s a α β
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n p.logarithm k p.expCap p.finalFFT half ∧
      data.output.precision=p.finalFFT+k ∧
      ∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (p.finalFFT+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤1/(2:ℝ)^(s+k) := by
  dsimp only
  let p := hermitianNativePrecisions k s a α β
  have hαβ : α≤β := by
    have h := (hprofile 1 (by norm_num)).1.trans (hprofile 1 (by norm_num)).2
    exact_mod_cast h
  have hβ : 0<β := hα.trans_le hαβ
  obtain ⟨hb,ht,hu,ha,hguard,hR,hH,hF⟩ := hermitian_native_selected_budgets n k s a α β hα hβ
  obtain ⟨half,data,hhalf,htail,hdata,hprecision,hcoeff⟩ :=
    hermitian_native_exp_correct n k p.sampling p.logarithm p.expCap p.finalFFT a
      (p.coefficientCap:ℝ) (α:ℝ) (β:ℝ) hb ht hu (Nat.cast_nonneg _) ha hfit hprofile hguard hR hH
  refine ⟨half,data,hhalf,htail,hdata,hprecision,?_⟩
  intro i
  exact ⟨(hcoeff i).1,((hcoeff i).2).trans hF⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
