import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSplitExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativeSplitExp
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Shared HALF-target budget is independently expanded, with no hidden
sample/half accuracy certificate. The old full-norm consumers also still build. -/
example : ∀ (n k h : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ), 0<α → 0<β →
    let M := ∑ i : Fin (n+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs)
    let l := α.num.natAbs.size+α.den.size+(β.num.natAbs.size+β.den.size)
    let t := 2*k+(h+2*k+2)+(k+1).size+(l+1).size+2
    let b := 2*k+(t+α.den.size+2)+(k+1).size+(M+1).size+2
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*((M:ℝ)+1)*(2/(2:ℝ)^b))
    let L := max |Real.log (α:ℝ)| |Real.log (β:ℝ)|
    let η := 2/(2:ℝ)^t+E/((α:ℝ)-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    1≤b ∧ 1≤t ∧ (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤(M:ℝ)) ∧
    E<(α:ℝ) ∧ L≤(l:ℝ) ∧ H≤1/(2:ℝ)^h := hermitian_native_half_precision_budget

/-- Actual new counted branch: input words/class only; no free numerical
parameters, actual real-strip certificate or imaginary-word width assumption. -/
example : ∀ (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ), 0<α → 2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 →
      (α:ℝ)≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤(β:ℝ)) →
    let M := ∑ i : Fin (n+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs)
    let l := α.num.natAbs.size+α.den.size+(β.num.natAbs.size+β.den.size)
    let u := 2*k+(s+1)+(k+1).size+(2^(2*l)+1).size+2
    let h := u+2*l+3
    let t := 2*k+(h+2*k+2)+(k+1).size+(l+1).size+2
    let b := 2*k+(t+α.den.size+2)+(k+1).size+(M+1).size+2
    let run := hermitianNativeSplitExp k s a α β
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeSplitExpData n k,
      run.parameters=⟨M,l,l,u,t,b⟩ ∧ run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeSplitExpTransforms n t k l u half ∧ data.value.output.precision=u+k ∧
      (∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (u+k) data.value.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤1/(2:ℝ)^(s+k)) ∧
      (∀ j : Fin (2^k), data.value.exponentials[j.val]=data.scalarRuns[j.val].value ∧
        data.scalarRuns[j.val].value=gaussianSplitExp (t+k+1) half.samples.values[j.val] (l+1) u) ∧
      (∑ j : Fin (2^k), (data.scalarRuns[j.val].realTerms+data.scalarRuns[j.val].phaseTerms+data.scalarRuns[j.val].piTerms))≤
        2^k*(4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128) := hermitian_native_split_exp_correct

/-- The NEW budget has three ulps for exp samples/final FFT input, not the
old two-ulp budget. Half-to-exp input error is a separate smaller quantity. -/
example (k l u : ℕ) : hermitianNativeSplitFinalBudget k l u=
    ((3:ℝ)^k*(3/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*l)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k := rfl

/-- Independent elimination of u/t and the numeric angle factor; all Nat
boundary cases are included. This remains a scalar-series, not bit-time bound. -/
example : ∀ (k l s : ℕ),
    let u := 2*k+(s+1)+(k+1).size+(2^(2*l)+1).size+2
    let t := 2*k+(u+2*l+3+2*k+2)+(k+1).size+(l+1).size+2
    2^k*(4*u+20*(l+1)+2*(t+k+1+(2^k*l+1).size)+128)≤
      2^k*(6*s+24*k+36*l+8*(k+1).size+2*(l+1).size+2*l.size+196) :=
  hermitian_native_split_series_parameter_bound

/-- Zero boundary of the Nat parameter inequality only; positive rational
endpoint metadata need not realize l=0, and no such profile is asserted. -/
example : let u := gaussianFFTPrecision 0 1 1
    let t := gaussianFFTPrecision 0 0 (u+5)
    4*u+20+2*(t+2)+128=206 := by decide

/-- Closed series budget for an actual successful output of the new producer. -/
example (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ) (hα : 0<α) (hfit : 2*n<2^k)
    (hprofile : ∀ z : ℂ, ‖z‖=1 →
      (α:ℝ)≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤(β:ℝ)) :
    let p := hermitianNativeSplitPrecisions k s a α β
    ∃ data : HermitianNativeSplitExpData n k, (hermitianNativeSplitExp k s a α β).tail=some data ∧
      hermitianNativeSplitSeries data≤2^k*(6*s+24*k+36*p.logCap+8*(k+1).size+
        2*(p.logCap+1).size+2*p.logCap.size+196) := by
  obtain ⟨half,data,hparams,hhalf,htail,hdata,hprecision,hcoeff,hvalues,hseries⟩ :=
    hermitian_native_split_exp_correct n k s a α β hα hfit hprofile
  exact ⟨data,htail,hseries.trans (hermitian_native_split_series_parameter_bound k
    (hermitianNativeSplitPrecisions k s a α β).logCap s)⟩

private def singletonHalf : Vector GaussianRat 1 := Vector.ofFn (fun _ => ((1:ℚ),0))

/-- Actual finite parameter arithmetic only, not an executed FFT benchmark. -/
example : hermitianNativeSplitPrecisions 3 0 singletonHalf 1 1=⟨1,4,4,21,54,70⟩ := by decide
example : hermitianNativeSplitPrecisions 6 0 singletonHalf 1 1=⟨1,4,4,27,72,94⟩ := by decide

/-- Counts refer to the actual counted scalar value. The phase word may be
arbitrarily signed/large; the finite-pi term count retains its INTEGER bit size. -/
example (a : ℕ) (y : ℤ) :
    let r := gaussianCountedSplitExp a (0,y) 0 0
    r.realTerms=19 ∧ r.phaseTerms=81 ∧ r.piTerms=2*(y.natAbs.size+9) := by
  have h := gaussian_counted_split_exp_correct a 0 0 (0,y)
  dsimp only [gaussianSplitPrecision] at h ⊢
  norm_num [gaussianExpTerms,show gaussianExpScale 0=2 by decide] at h
  exact ⟨h.2.1,h.2.2.1,by simpa only [show 4+y.natAbs.size+5=y.natAbs.size+9 by omega] using h.2.2.2⟩

/-- A class instantiation of actual successful output and its bound, not a
kernel execution of all N=64 FFT/exp arrays or a host-time measurement. -/
example : ∃ half : HermitianNativeHalfData 6, ∃ data : HermitianNativeSplitExpData 0 6,
    (hermitianNativeSplitExp 6 0 singletonHalf 1 1).halfRun.projection=some half ∧
    (hermitianNativeSplitExp 6 0 singletonHalf 1 1).tail=some data ∧
    data.value.output.precision=33 ∧ hermitianNativeSplitSeries data≤32768 := by
  have hclass : ∀ z : ℂ, ‖z‖=1 →
      (1:ℝ)≤(complexLaurentEval (fun i : Fin 1 => gaussianRatComplex singletonHalf[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin 1 => gaussianRatComplex singletonHalf[i.val]) z).re≤(1:ℝ) := by
    intro z _hz
    norm_num [complexLaurentEval,complexLaurentCoefficient,singletonHalf,Vector.getElem_ofFn,gaussianRatComplex]
  obtain ⟨half,data,hparams,hhalf,htail,hdata,hprecision,hcoeff,hvalues,hseries⟩ :=
    hermitian_native_split_exp_correct 0 6 0 singletonHalf 1 1 (by norm_num) (by norm_num)
      (by simpa only [Rat.cast_one] using hclass)
  have hp : hermitianNativeSplitPrecisions 6 0 singletonHalf 1 1=⟨1,4,4,27,72,94⟩ := by decide
  rw [hp] at hprecision hseries
  refine ⟨half,data,hhalf,htail,hprecision,?_⟩
  norm_num [show (257:ℕ).size=9 by decide] at hseries
  exact hseries

/-- Real guard failure retains the same half-prefix; this is a boundary
implication, not a claimed executed full-source failure fixture. -/
example (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ)
    (h : (hermitianNativeSplitExp k s a α β).halfRun.projection=none) :
    (hermitianNativeSplitExp k s a α β).tail=none := by
  change Option.map _ (hermitianNativeSplitExp k s a α β).halfRun.projection=none
  rw [h];rfl

end QuantumAlgorithmResearchTests.QSPHermitianNativeSplitExp
