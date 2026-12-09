import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWKernelSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedSourceModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure RHWScheduledWords where
  words : RHWDyadicPhaseWords
  kernelCharge : ℕ
  scheduleCharge : ℕ

/-- This child consumes the supplied shared K, not a fresh condition scan. -/
def rhwScheduledWords (d k s K : ℕ) (a : GaussianDyadicArray d) : RHWScheduledWords :=
  let plan := rhwParameterSchedule d k s K
  let p := plan.value
  let run := rhwKernelLoop d k a p.condition p.precision p.iterations
  let out : RHWFixedResult d k := ⟨p.condition,p.iterations,p.precision,run.value⟩
  ⟨rhwFixedPhaseWords out,run.charge,plan.charge⟩

structure RHWPlannedSourceView (d u t : ℕ) where
  previous : RHWKernelSourceView d u t
  condition : GaussianScanResult ℕ
  scheduleCharges : Vector ℕ (d+1)
  parameterCharge : ℕ

/-- One Fourier producer, one projection and ONE condition scan; every actual
schedule and charged iteration then supplies the materialized finite angles. -/
def rhwPlannedSourceRun (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    RHWPlannedSourceView d u (rhwHankelTarget d u (rhwQSPBridgeTarget d (s+2))) :=
  let q := rhwQSPBridgeTarget d (s+2)
  let t := rhwHankelTarget d u q
  let previous := paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)
  let data : GaussianDyadicArray d := ⟨previous.output.precision,Vector.ofFn
    (fun j : Fin (d+1) => previous.output.coefficients[d+j.val]'(by have := j.isLt; omega))⟩
  let projection := rhwHankelProjection d data
  let condition := rhwParameterCondition d projection.output
  let runs := Vector.ofFn (fun k : Fin (d+1) => rhwScheduledWords d k.val q condition.value projection.output)
  let words := runs.map RHWScheduledWords.words
  let kernels := runs.map RHWScheduledWords.kernelCharge
  let schedules := runs.map RHWScheduledWords.scheduleCharge
  ⟨⟨⟨previous,data,projection,words,rhwFiniteAtanArray q words⟩,kernels,
      ∑ j : Fin (d+1),kernels[j.val]⟩,
    condition,schedules,condition.charge+∑ j : Fin (d+1),schedules[j.val]⟩

def rhwParameterSourceBudget (d s : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  (2:ℕ)^24*(rhwParameterInputWords d a)^3+
    ∑ j : Fin (d+1),(2:ℕ)^24*(d.size+j.val.size+s.size+(rhwDyadicCondition d a).size+16)^2

structure RHWPlannedClosedView (d s : ℕ) where
  previous : RHWClosedSourceView d s
  planned : RHWPlannedSourceView d (s+1)
    (rhwHankelTarget d (s+1) (rhwQSPBridgeTarget d ((s+1)+2)))

/-- The target-dependent scaling is the R113 operation, not a new root claim. -/
def rhwPlannedClosedRun (d b s : ℕ) (w : Vector ℤ (d+1)) : RHWPlannedClosedView d s :=
  let v := s+1
  let scaled := rhwClosedScaleWords v w
  let run := rhwPlannedSourceRun d (b+v) v (s+1) scaled
  ⟨⟨scaled,run.previous.previous⟩,run⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
