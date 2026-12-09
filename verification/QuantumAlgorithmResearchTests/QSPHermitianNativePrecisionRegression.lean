import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativePrecision
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPHermitianNativePrecision
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Both signs of log and positive endpoints above/below one are included. -/
example : ∀ q : ℚ, 0<q → |Real.log (q:ℝ)|≤((q.num.natAbs.size+q.den.size:ℕ):ℝ) :=
  hermitian_native_rational_log_cap
example : ∀ q : ℚ, 0<q → 1/(2:ℝ)^q.den.size≤(q:ℝ) := hermitian_native_rational_lower
example : hermitianNativeRationalLogCap (1/8)=5 ∧ hermitianNativeRationalLogCap 8=5 := by
  norm_num [hermitianNativeRationalLogCap,show (8:ℕ).size=4 by decide]

private def signedOddHalf : Vector GaussianRat 2 :=
  Vector.ofFn (fun i => if i.val=0 then ((1/3:ℚ),(-2/5:ℚ)) else ((-7/2:ℚ),(1/11:ℚ)))

/-- Executed integer metadata, not complex norms, ceiled logarithms or FFT data. -/
example : hermitianNativeCoefficientCap signedOddHalf=11 := by
  norm_num [hermitianNativeCoefficientCap,signedOddHalf,Fin.sum_univ_succ,Vector.getElem_ofFn]

private def singletonHalf : Vector GaussianRat 1 := Vector.ofFn (fun _ => ((1:ℚ),0))

/-- Actual finite parameter selection only; this does not run a large FFT or
claim these integers are a whole-program fee/operand-width measurement. -/
example : hermitianNativePrecisions 0 0 singletonHalf 1 1=
    ⟨1,4,4,12,32,40⟩ := by decide

/-- Independently expanded selector and every sufficient numerical budget. -/
example : ∀ (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ), 0<α → 0<β →
    let M := ∑ i : Fin (n+1), (a[i.val].1.num.natAbs+a[i.val].2.num.natAbs)
    let l := α.num.natAbs.size+α.den.size+(β.num.natAbs.size+β.den.size)
    let R := 2^k*l
    let u := 2*k+s+(k+1).size+(2^(2*R)+1).size+2
    let h := u+2*R+4
    let t := 2*k+(h+2*k+2)+(k+1).size+(l+1).size+2
    let b := 2*k+(t+α.den.size+2)+(k+1).size+(M+1).size+2
    let E := (3:ℝ)^k*(2/(2:ℝ)^b+(k:ℝ)*((M:ℝ)+1)*(2/(2:ℝ)^b))
    let L := max |Real.log (α:ℝ)| |Real.log (β:ℝ)|
    let η := 2/(2:ℝ)^t+E/((α:ℝ)-E)
    let D := ((3:ℝ)^k*(η+(k:ℝ)*(L+1)*(2/(2:ℝ)^t)))/(2:ℝ)^k
    let H := (3:ℝ)^k*(D+(k:ℝ)*(L+1)*(2/(2:ℝ)^(t+k+1)))
    let F := ((3:ℝ)^k*(2/(2:ℝ)^u+(k:ℝ)*((2:ℝ)^(2*R)+1)*(2/(2:ℝ)^u)))/(2:ℝ)^k
    1≤b ∧ 1≤t ∧ 1≤u ∧
    (∀ i : Fin (n+1), ‖gaussianRatComplex a[i.val]‖≤(M:ℝ)) ∧
    E<(α:ℝ) ∧ (2:ℝ)^k*L≤(R:ℝ) ∧ H≤1/(2:ℝ)^h ∧ F≤1/(2:ℝ)^(s+k) :=
  hermitian_native_selected_budgets

/-- Literal class/fit consumer of the ACTUAL selected finite producer. There
are no free M/b/t/R/u, successful-sample or intermediate-error hypotheses. -/
example : ∀ (n k s : ℕ) (a : Vector GaussianRat (n+1)) (α β : ℚ), 0<α → 2*n<2^k →
    (∀ z : ℂ, ‖z‖=1 →
      (α:ℝ)≤(complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re ∧
      (complexLaurentEval (fun i : Fin (n+1) => gaussianRatComplex a[i.val]) z).re≤(β:ℝ)) →
    let p := hermitianNativePrecisions k s a α β
    let run := hermitianNativeSelectedExp k s a α β
    let c := fun i : Fin (n+1) => gaussianRatComplex a[i.val]
    ∃ half : HermitianNativeHalfData k, ∃ data : HermitianNativeExpData n k,
      run.halfRun.projection=some half ∧ run.tail=some data ∧
      data=hermitianNativeExpTransforms n p.logarithm k p.expCap p.finalFFT half ∧
      data.output.precision=p.finalFFT+k ∧
      ∀ i : Fin (n+1), i.val<2^k ∧
        ‖gaussianScalarDecode (p.finalFFT+k) data.output.coefficients[i.val]-
          hermitianProfileFFT c k (Fin.ofNat (2^k) i.val)‖≤1/(2:ℝ)^(s+k) :=
  hermitian_native_selected_exp_correct

end QuantumAlgorithmResearchTests.QSPHermitianNativePrecision
