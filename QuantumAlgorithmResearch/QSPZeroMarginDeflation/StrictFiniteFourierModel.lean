module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteLogModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Finite zero-floor four-FFT producer with generated tables, live integer
logs, split exponentials and an explicit returned coefficient array. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure StrictFiniteHalfRun (k : ℕ) where
  logPrecision : ℕ
  precision : ℕ
  logRun : StrictFiniteLogRun k
  second : GaussianDyadicFFTRun k
  bins : Vector GaussianDyadicScalar (2^k)
  third : GaussianDyadicFFTRun k

def strictFiniteHalfRun (d k u w : ℕ) (input : GaussianDyadicInput d) : StrictFiniteHalfRun k :=
  let r := gaussianFFTPrecision k (u+1) w
  let b := gaussianFFTPrecision k (u+1) r
  let c := b+k+1
  let logs := strictFiniteLogRun d k u b input
  let second := gaussianDyadicFFT b k (gaussianDirectTwiddles b k) (fun j => logs.values[j.val])
  let bins := gaussianHalfBins k second.values
  let third := gaussianDyadicPositiveFFT c k (gaussianDirectTwiddles c k) (fun j => bins[j.val])
  ⟨b,c,logs,second,bins,third⟩

structure StrictFiniteFourierRun (d k : ℕ) where
  precisions : GaussianFourierPrecisions
  half : StrictFiniteHalfRun k
  samples : Vector GaussianDyadicScalar (2^k)
  fourth : GaussianDyadicFFTRun k
  output : GaussianDyadicInput d

def strictFiniteFourierRun (d k u v : ℕ) (input : GaussianDyadicInput d) : StrictFiniteFourierRun d k :=
  let P := gaussianOptimizedPrecisions k u v
  let half := strictFiniteHalfRun d k u (P.last+2*(u+1)+3) input
  let samples := half.third.values.map (fun x => gaussianSplitExp P.half x (u+2) P.last)
  let fourth := gaussianDyadicFFT P.last k (gaussianDirectTwiddles P.last k) (fun j => samples[j.val])
  let output : GaussianDyadicInput d :=
    ⟨P.last+k,fun i => fourth.values[(Fin.ofNat (2^k) i.val).val].1,
      fun i => fourth.values[(Fin.ofNat (2^k) i.val).val].2⟩
  ⟨P,half,samples,fourth,output⟩

/-- Target bits pay separate analytic and arithmetic margins. -/
def strictFiniteOutput (d u t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicArray d :=
  let k := strictGramUniformGrid d u (t+2)
  let v := t+(d+1).size+4
  gaussianArrayMaterialize (strictFiniteFourierRun d k u v input).output

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
