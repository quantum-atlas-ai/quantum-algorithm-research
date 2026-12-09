import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstWork
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableFirstWork
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole control record, not merely returned values. Both fee fields survive
this exact structural erasure. Generic padding itself needs no degree fit. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source[j.val]'h else (0,0))
    (tableExpPreparedStages d p source).first=
      gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins := table_exp_prepared_first_record

/-- The source conversion and first FFT belong to the same actual retained run. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let source := gaussianBinarySourceArray d p.first input
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source.values[j.val]'h else (0,0))
    w.previous.previous.1.2.1=source ∧
      (tableExpRetainedStages d t input).first=
        gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins := table_exp_retained_first_source

/-- Full literal contract: source and table RAW numerator caps, conjugated
padded input and all recursive FFT integer work, same source value and fee,
and the first call's binary+control charge. These do not count initial padding,
table/denominator setup, the other three FFTs or global live/heap resources. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let source := gaussianBinarySourceArray d p.first input
    let stages := tableExpRetainedStages d t input
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source.values[j.val]'h else (0,0))
    let W := 2*p.first+2*p.k+5
    w.previous.previous.1.2.1=source ∧
    stages.first=gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins ∧
    source.values=Vector.ofFn (gaussianShortShiftReencode (gaussianArrayInput input) p.first) ∧
    (∀ i : Fin (d+1), GaussianScalarBound source.values[i.val] (2^(p.first+2))) ∧
    (∀ j : Fin (2^p.k), GaussianScalarBound (gaussianScalarConj bins[j.val]) (2^(p.first+2))) ∧
    (∀ (l : Fin p.k) (j : Fin (2^l.val)), GaussianScalarBound (gaussianDirectTwiddles p.first p.k l j) (2^p.first)) ∧
    GaussianFFTIntegerBounded ((2:ℤ)^p.first) p.k (gaussianDirectTwiddles p.first p.k)
      (fun j => gaussianScalarConj bins[j.val]) (2^W-1) ∧
    source.charge≤8192*(gaussianArrayPayload input+p.first+8)^2 ∧
    stages.first.binary.charge+stages.first.controlCharge≤16384*(p.k+1)*2^p.k*(W+p.k+2)^2 ∧
    source.charge+stages.first.binary.charge+stages.first.controlCharge≤
      8192*(gaussianArrayPayload input+p.first+8)^2+16384*(p.k+1)*2^p.k*(W+p.k+2)^2 := table_exp_noisy_first_work

/-- Inspecting only the binary run would lose fee information. The complete
control-record identity legitimately transports both actual charge fields. -/
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)) :
    let bins := Vector.ofFn (fun j : Fin (2^p.k) =>
      if h : j.val<d+1 then source[j.val]'h else (0,0))
    (tableExpPreparedStages d p source).first.binary.charge+
      (tableExpPreparedStages d p source).first.controlCharge=
    (gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins).binary.charge+
      (gaussianFFTControlPositive (2^p.first) p.k (gaussianFFTDirectStorage p.first p.k) bins).controlCharge := by
  rw [table_exp_prepared_first_record]

/-- Isolated N=1 call with supplied empty table and denominator. Even zero
words pay both numerical conjugation passes and control/header scans. This
is not the full paid plan or a claim that table/denominator setup is free. -/
example :
    let tab : GaussianFFTStoredTable 0 := Vector.ofFn (Fin.elim0 : Fin 0 → Array GaussianDyadicScalar)
    let xs : Vector GaussianDyadicScalar (2^0) := Vector.ofFn (fun _ => (0,0))
    let r := gaussianFFTControlPositive 1 0 tab xs
    r.binary.charge=2 ∧ r.controlCharge=152 := by
  norm_num [gaussianFFTControlPositive,gaussianFFTControl,gaussianFFTMoveCharge,
    gaussianFFTHeaderCharge,gaussianScalarConj,Vector.getElem_ofFn,Vector.getElem_map]

end QuantumAlgorithmResearchTests.QSPNoisyTableFirstWork
