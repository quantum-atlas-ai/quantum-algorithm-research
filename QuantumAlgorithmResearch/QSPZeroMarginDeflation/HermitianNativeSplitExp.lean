import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativePrecision
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Real-window counted finite exp for native Hermitian profiles

This is a NEW native tail branch, not a change to the old source completion.
The existing generic real-half and counted split-exp interfaces are reused.
No actual FFT imaginary component is assumed zero. Counts are scheduled
series terms of the same executions, not whole bit/live or host-time fees.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure HermitianNativeSplitExpData (n k : ℕ) where
  scalarRuns : Vector GaussianSplitExpRun (2^k)
  value : HermitianNativeExpData n k

/-- Count each split exp once, extract those SAME values for the last FFT,
then materialize n+1 integer pairs with exact normalization exponent u+k. -/
def hermitianNativeSplitExpTransforms (n t k l u : ℕ) (half : HermitianNativeHalfData k) :
    HermitianNativeSplitExpData n k :=
  let scalarRuns := half.samples.values.map (fun x => gaussianCountedSplitExp (t+k+1) x (l+1) u)
  let values := scalarRuns.map (fun r => r.value)
  let coefficients := gaussianDyadicFFT u k (gaussianDirectTwiddles u k) (fun j => values[j.val])
  let output : GaussianDyadicArray n := ⟨u+k,Vector.ofFn (fun i : Fin (n+1) =>
    coefficients.values[(Fin.ofNat (2^k) i.val).val])⟩
  ⟨scalarRuns,⟨values,coefficients,output⟩⟩

/-- expCap here is the REAL log-window cap l, not the old full-norm N*l. -/
def hermitianNativeSplitPrecisions {n : ℕ} (k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) :
    HermitianNativePrecisions :=
  let M := hermitianNativeCoefficientCap a
  let l := hermitianNativeRationalLogCap α+hermitianNativeRationalLogCap β
  let u := gaussianFFTPrecision k (2^(2*l)) (s+1)
  let h := u+2*l+3
  let t := gaussianFFTPrecision k l (h+2*k+2)
  let b := gaussianFFTPrecision k M (t+α.den.size+2)
  ⟨M,l,l,u,t,b⟩

structure HermitianNativeSplitRun (n k : ℕ) where
  parameters : HermitianNativePrecisions
  halfRun : HermitianNativeHalfRun k
  tail : Option (HermitianNativeSplitExpData n k)

def hermitianNativeSplitExp {n : ℕ} (k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) :
    HermitianNativeSplitRun n k :=
  let p := hermitianNativeSplitPrecisions k s a α β
  let half := hermitianNativeHalf p.sampling k p.logarithm a
  ⟨p,half,half.projection.map (hermitianNativeSplitExpTransforms n p.logarithm k p.logCap p.finalFFT)⟩

def hermitianNativeSplitSeries {n k : ℕ} (data : HermitianNativeSplitExpData n k) : ℕ :=
  ∑ j : Fin (2^k), (data.scalarRuns[j.val].realTerms+data.scalarRuns[j.val].phaseTerms+data.scalarRuns[j.val].piTerms)

noncomputable section

def hermitianNativeSplitFinalBudget (k l u : ℕ) : ℝ :=
  ((3:ℝ)^k*(3/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*l)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k

private theorem split_input_bounds (k t l u : ℕ) (half : HermitianNativeHalfData k)
    (f : Fin (2^k) → ℂ) (hreal : ∀ j, (f j).im=0) (hf : ∀ j, ‖f j‖≤(l:ℝ))
    (he : ∀ j, ‖gaussianScalarDecode (t+k+1) half.samples.values[j.val]-
      (sampleHalfProjectionRun k f).1 j‖≤1/(2:ℝ)^(u+2*l+3)) (j : Fin (2^k)) :
    let x := half.samples.values[j.val]
    let z := (sampleHalfProjectionRun k f).1 j
    ‖gaussianScalarDecode u (gaussianCountedSplitExp (t+k+1) x (l+1) u).value-Complex.exp z‖≤3/(2:ℝ)^u ∧
    ‖Complex.exp z‖≤(2:ℝ)^(2*l) ∧
    x.2.natAbs.size≤t+k+1+(2^k*l+1).size := by
  dsimp only
  let x := half.samples.values[j.val]
  let z := (sampleHalfProjectionRun k f).1 j
  let E := 1/(2:ℝ)^(u+2*l+3)
  have hE : E≤1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hzreal : |z.re|≤(l:ℝ) := gaussian_half_real_bound k f (l:ℝ) (Nat.cast_nonneg l) hreal hf j
  have hactual : |(gaussianScalarDecode (t+k+1) x).re|≤((l+1:ℕ):ℝ) := by
    have h := gaussian_real_abs_transfer (gaussianScalarDecode (t+k+1) x) z (l:ℝ) E hzreal (he j)
    push_cast;linarith
  have hlocal := gaussian_split_exp_error (t+k+1) (l+1) u x hactual
  have htransport : ‖Complex.exp (gaussianScalarDecode (t+k+1) x)-Complex.exp z‖≤(1/4:ℝ)/(2:ℝ)^u := by
    have h := gaussian_exp_error_of_real_bound z (gaussianScalarDecode (t+k+1) x) (l:ℝ) E
      ((le_abs_self _).trans hzreal) (he j) hE
    apply h.trans
    calc
      _ ≤ 2*(2:ℝ)^(2*l)*E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gaussian_exp_nat_real_bound l) (by norm_num)) (by dsimp [E];positivity)
      _ = _ := by dsimp [E];rw [pow_add,pow_add];norm_num;field_simp;ring
  have hpoint : ‖gaussianScalarDecode u (gaussianCountedSplitExp (t+k+1) x (l+1) u).value-Complex.exp z‖≤3/(2:ℝ)^u := by
    rw [(gaussian_counted_split_exp_correct (t+k+1) (l+1) u x).1]
    calc
      _ ≤ ‖gaussianScalarDecode u (gaussianSplitExp (t+k+1) x (l+1) u)-
          Complex.exp (gaussianScalarDecode (t+k+1) x)‖+
          ‖Complex.exp (gaussianScalarDecode (t+k+1) x)-Complex.exp z‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (gaussianScalarDecode u (gaussianSplitExp (t+k+1) x (l+1) u))
          (Complex.exp (gaussianScalarDecode (t+k+1) x)) (Complex.exp z)
      _ ≤ 2/(2:ℝ)^u+(1/4:ℝ)/(2:ℝ)^u := add_le_add hlocal htransport
      _ = (9/4:ℝ)/(2:ℝ)^u := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (9/4:ℝ)≤3) (by positivity)
  have hnorm : ‖Complex.exp z‖≤(2:ℝ)^(2*l) := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hzreal)).trans (gaussian_exp_nat_real_bound l)
  have hz : ‖z‖≤(2:ℝ)^k*(l:ℝ) :=
    gaussian_positive_fft_norm k (gaussianHalfReference k (radixTwoNormalisedFourier k f).1) (l:ℝ)
      (gaussian_half_reference_norm k _ (l:ℝ) (Nat.cast_nonneg l) (gaussian_normalised_fft_norm k f (l:ℝ) hf)) j
  have hx : ‖gaussianScalarDecode (t+k+1) x‖≤((2^k*l+1:ℕ):ℝ) := by
    have h := norm_le_norm_sub_add (gaussianScalarDecode (t+k+1) x) z
    have hh := he j
    push_cast;linarith
  have hnum := (gaussian_scalar_numerator_bound (t+k+1) (2^k*l+1) x hx).2
  have hwidth : x.2.natAbs.size≤t+k+1+(2^k*l+1).size := by
    apply Nat.size_le.mpr
    calc
      _ ≤ 2^(t+k+1)*(2^k*l+1) := hnum
      _ < 2^(t+k+1)*2^(2^k*l+1).size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  exact ⟨hpoint,hnorm,hwidth⟩

private theorem split_final_budget (k l s : ℕ) :
    let u := gaussianFFTPrecision k (2^(2*l)) (s+1)
    1≤u ∧ hermitianNativeSplitFinalBudget k l u≤1/(2:ℝ)^(s+k) := by
  dsimp only
  let u := gaussianFFTPrecision k (2^(2*l)) (s+1)
  have hu : 1≤u := by dsimp [u,gaussianFFTPrecision];omega
  have h := gaussian_fft_precision_budget k (2^(2*l)) (s+1)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  let C := (k:ℝ)*((2:ℝ)^(2*l)+1)*(2/(2:ℝ)^u)
  have hC : 0≤C := by dsimp [C];positivity
  have hraw : (3:ℝ)^k*(3/(2:ℝ)^u+C)≤2*((3:ℝ)^k*(2/(2:ℝ)^u+C)) := by
    have hi : 3/(2:ℝ)^u+C≤2*(2/(2:ℝ)^u+C) := by
      calc
        _ ≤ 4/(2:ℝ)^u+2*C := add_le_add
          (div_le_div_of_nonneg_right (by norm_num : (3:ℝ)≤4) (by positivity)) (by linarith)
        _ = _ := by ring
    calc
      _ ≤ (3:ℝ)^k*(2*(2/(2:ℝ)^u+C)) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring
  refine ⟨hu,?_⟩
  calc
    _ ≤ (2*((3:ℝ)^k*(2/(2:ℝ)^u+C)))/(2:ℝ)^k := div_le_div_of_nonneg_right hraw (by positivity)
    _ ≤ (2*(1/(2:ℝ)^(s+1)))/(2:ℝ)^k := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
    _ = _ := by rw [pow_add,pow_add];norm_num;field_simp

private theorem split_transforms_correct (n k t l u : ℕ) (half : HermitianNativeHalfData k)
    (f : Fin (2^k) → ℂ) (hu : 1≤u) (hreal : ∀ j, (f j).im=0) (hf : ∀ j, ‖f j‖≤(l:ℝ))
    (he : ∀ j, ‖gaussianScalarDecode (t+k+1) half.samples.values[j.val]-
      (sampleHalfProjectionRun k f).1 j‖≤1/(2:ℝ)^(u+2*l+3)) :
    let data := hermitianNativeSplitExpTransforms n t k l u half
    data.value.output.precision=u+k ∧
    (∀ i : Fin (n+1), ‖gaussianScalarDecode (u+k) data.value.output.coefficients[i.val]-
      (radixTwoNormalisedFourier k (fun j => Complex.exp ((sampleHalfProjectionRun k f).1 j))).1
        (Fin.ofNat (2^k) i.val)‖≤hermitianNativeSplitFinalBudget k l u) ∧
    (∀ j : Fin (2^k), data.value.exponentials[j.val]=data.scalarRuns[j.val].value ∧
      data.scalarRuns[j.val].value=gaussianSplitExp (t+k+1) half.samples.values[j.val] (l+1) u) ∧
    hermitianNativeSplitSeries data≤2^k*(4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128) := by
  dsimp only
  let data := hermitianNativeSplitExpTransforms n t k l u half
  let ref := fun j => Complex.exp ((sampleHalfProjectionRun k f).1 j)
  have hb (j : Fin (2^k)) := split_input_bounds k t l u half f hreal hf he j
  have hpoint (j : Fin (2^k)) : ‖gaussianScalarDecode u data.value.exponentials[j.val]-ref j‖≤3/(2:ℝ)^u := by
    simpa only [data,hermitianNativeSplitExpTransforms,Vector.getElem_map] using (hb j).1
  have hnorm (j : Fin (2^k)) : ‖ref j‖≤(2:ℝ)^(2*l) := (hb j).2.1
  have hraw := gaussian_dyadic_fft_error u k (gaussianDirectTwiddles u k)
    (fun j => data.value.exponentials[j.val]) ref ((2:ℝ)^(2*l)) (3/(2:ℝ)^u)
    hu (by positivity) (by positivity) hnorm hpoint (fun l j => (gaussian_direct_twiddles_error u k l j).1)
  have hfinal := gaussian_dyadic_normalised_fft_transport u k (gaussianDirectTwiddles u k)
    (fun j => data.value.exponentials[j.val]) ref _ hraw
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    simpa only [data,ref,hermitianNativeSplitExpTransforms,hermitianNativeSplitFinalBudget,
      Vector.getElem_ofFn] using hfinal (Fin.ofNat (2^k) i.val)
  · intro j
    constructor
    · simp only [hermitianNativeSplitExpTransforms,Vector.getElem_map]
    · simp only [hermitianNativeSplitExpTransforms,Vector.getElem_map]
      exact (gaussian_counted_split_exp_correct (t+k+1) (l+1) u half.samples.values[j.val]).1
  · have hterms (j : Fin (2^k)) : data.scalarRuns[j.val].realTerms+
        data.scalarRuns[j.val].phaseTerms+data.scalarRuns[j.val].piTerms≤
        4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128 := by
      have ht := gaussian_split_exp_terms_bound (t+k+1) (l+1) u half.samples.values[j.val]
      have hw := (hb j).2.2
      have hbound : (gaussianCountedSplitExp (t+k+1) half.samples.values[j.val] (l+1) u).realTerms+
          (gaussianCountedSplitExp (t+k+1) half.samples.values[j.val] (l+1) u).phaseTerms+
          (gaussianCountedSplitExp (t+k+1) half.samples.values[j.val] (l+1) u).piTerms≤
          4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128 := by omega
      simpa only [data,hermitianNativeSplitExpTransforms,Vector.getElem_map] using hbound
    calc
      _ ≤ ∑ _j : Fin (2^k), (4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128) :=
        Finset.sum_le_sum (fun j _ => hterms j)
      _ = _ := by simp

/-- Eliminate intermediate work precisions and the numeric N*l from the
series bound. Only binary sizes remain. This is still not a total bit tariff. -/
theorem hermitian_native_split_series_parameter_bound (k l s : ℕ) :
    let u := gaussianFFTPrecision k (2^(2*l)) (s+1)
    let t := gaussianFFTPrecision k l (u+2*l+3+2*k+2)
    2^k*(4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128)≤
      2^k*(6*s+24*k+36*l+8*(k+1).size+2*(l+1).size+2*l.size+196) := by
  dsimp only
  let u := gaussianFFTPrecision k (2^(2*l)) (s+1)
  let t := gaussianFFTPrecision k l (u+2*l+3+2*k+2)
  have hD : (2^(2*l)+1).size≤2*l+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    norm_num
    have hp : 0<(2:ℕ)^(2*l) := by positivity
    omega
  have hE : (2^k*l+1).size≤k+l.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ,pow_add]
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self l) (by positivity : 0<(2:ℕ)^k)
    have hp : 0<(2:ℕ)^k*2^l.size := by positivity
    omega
  have hu : u ≤ s + 2*k + 2*l + (k+1).size + 5 := by dsimp [u,gaussianFFTPrecision];omega
  have ht : t = u + 2*l + 4*k + (k+1).size + (l+1).size + 7 := by dsimp [t,gaussianFFTPrecision];omega
  refine Nat.mul_le_mul_left _ ?_
  dsimp only [t,u] at hu ht ⊢
  omega

/-- Actual counted split tail for the original unrounded QQ-profile class.
Numerical controls are selected, and the uniform actual-word bit bound pays for
finite-pi series. It is not a source/whole-circle/bit-time theorem for this new branch. -/
theorem hermitian_native_split_exp_correct (n k s : ℕ) (a : Vector GaussianRat (n+1))
    (α β : ℚ) (hα : 0<α) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      (α:ℝ)≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤(β:ℝ)) :
    let p := hermitianNativeSplitPrecisions k s a α β
    let run := hermitianNativeSplitExp k s a α β
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeSplitExpData n k,
      run.parameters=p ∧ run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeSplitExpTransforms n p.logarithm k p.logCap p.finalFFT half ∧
      data.value.output.precision=p.finalFFT+k ∧
      (∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (p.finalFFT+k) data.value.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤1/(2:ℝ)^(s+k)) ∧
      (∀ j : Fin (2^k), data.value.exponentials[j.val]=data.scalarRuns[j.val].value ∧
        data.scalarRuns[j.val].value=gaussianSplitExp (p.logarithm+k+1) half.samples.values[j.val] (p.logCap+1) p.finalFFT) ∧
      hermitianNativeSplitSeries data≤2^k*(4*p.finalFFT+20*(p.logCap+1)+
        2*(p.logarithm+k+1+(2^k*p.logCap+1).size)+128) := by
  dsimp only
  let p := hermitianNativeSplitPrecisions k s a α β
  have hαβ : α≤β := by
    have h := (hprofile 1 (by norm_num)).1.trans (hprofile 1 (by norm_num)).2
    exact_mod_cast h
  have hβ : 0<β := hα.trans_le hαβ
  obtain ⟨hb,ht,ha,hguard,hL,hH⟩ := hermitian_native_half_precision_budget n k
    (p.finalFFT+2*p.logCap+3) a α β hα hβ
  obtain ⟨hu,hF⟩ := split_final_budget k p.logCap s
  obtain ⟨logs,half,hlogs,hhalf,hdata,herror⟩ := hermitian_native_half_correct n k p.sampling p.logarithm
    a (p.coefficientCap:ℝ) (α:ℝ) (β:ℝ) hb ht (Nat.cast_nonneg _) ha hfit hprofile hguard
  let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
  let f := fun j : Fin (2^k) => ((Real.log (complexLaurentEval c
    ((Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val)).re:ℝ):ℂ)
  have hαR : (0:ℝ)<α := by exact_mod_cast hα
  have hf (j : Fin (2^k)) : ‖f j‖≤(p.logCap:ℝ) := by
    have hz : ‖(Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val‖=1 := by
      rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]
    have hlo := Real.log_le_log hαR (hprofile _ hz).1
    have hhi := Real.log_le_log (hαR.trans_le (hprofile _ hz).1) (hprofile _ hz).2
    have hwindow : ‖f j‖≤hermitianNativeLogWindow (α:ℝ) (β:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by dsimp [hermitianNativeLogWindow];linarith [neg_abs_le (Real.log (α:ℝ)),le_max_left |Real.log (α:ℝ)| |Real.log (β:ℝ)|],
        by dsimp [hermitianNativeLogWindow];linarith [le_abs_self (Real.log (β:ℝ)),le_max_right |Real.log (α:ℝ)| |Real.log (β:ℝ)|]⟩
    exact hwindow.trans hL
  have hc := split_transforms_correct n k p.logarithm p.logCap p.finalFFT half f hu
    (fun _ => Complex.ofReal_im _) hf (fun j => ((herror j).2).trans hH)
  refine ⟨half,hermitianNativeSplitExpTransforms n p.logarithm k p.logCap p.finalFFT half,
    rfl,hhalf,?_,rfl,hc.1,?_,hc.2.2.1,hc.2.2.2⟩
  · change Option.map (hermitianNativeSplitExpTransforms n p.logarithm k p.logCap p.finalFFT)
      (hermitianNativeHalf p.sampling k p.logarithm a).projection=_
    rw [hhalf];rfl
  · intro i
    exact ⟨by have hi := i.isLt;omega,(hc.2.1 i).trans hF⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
