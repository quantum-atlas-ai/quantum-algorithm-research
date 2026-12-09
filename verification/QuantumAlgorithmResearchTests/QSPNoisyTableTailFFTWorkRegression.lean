import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableTailFFTWork
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableTailFFTWork
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact WHOLE negative log FFT, not only its numerical run. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs := table_exp_prepared_second_record

/-- Exact WHOLE positive call on the same second output's half BINS. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins := table_exp_prepared_third_record

/-- Exact WHOLE negative call on the real LIVE array's returned values. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values := table_exp_prepared_fourth_record

/-- No true-polynomial/accuracy premise is needed for the same-record ties. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs ∧
    stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins ∧
    stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values := table_exp_retained_tail_records

/-- Full literal actual-input contract. c=b+k+1 is a conclusion, not an
accurate-bin callback. The third audit conjugates its HALF-BIN INPUT; neither
negative audit conjugates. Fourth input precision is last, not last+k. All
three fees include binary+control once, but NOT their input producers. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let W₂ := 2*p.log+2*p.k+p.s+6
    let W₃ := 2*p.half+2*p.k+p.s+5
    let W₄ := 2*p.last+2*p.k+2*p.s+6
    p.half=p.log+p.k+1 ∧
    (stages.second=gaussianFFTControl (2^p.log) p.k (gaussianFFTDirectStorage p.log p.k) logs ∧
      stages.third=gaussianFFTControlPositive (2^p.half) p.k (gaussianFFTDirectStorage p.half p.k) bins ∧
      stages.fourth=gaussianFFTControl (2^p.last) p.k (gaussianFFTDirectStorage p.last p.k) values) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound logs[j.val] (2^(p.log+p.s+3))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.log) p.k (gaussianDirectTwiddles p.log p.k)
        (fun j => logs[j.val]) (2^W₂-1) ∧
      stages.second.binary.charge+stages.second.controlCharge≤16384*(p.k+1)*2^p.k*(W₂+p.k+2)^2) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound bins[j.val] (2^(p.half+p.s+2))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.half) p.k (gaussianDirectTwiddles p.half p.k)
        (fun j => gaussianScalarConj bins[j.val]) (2^W₃-1) ∧
      stages.third.binary.charge+stages.third.controlCharge≤16384*(p.k+1)*2^p.k*(W₃+p.k+2)^2) ∧
    ((∀ j : Fin (2^p.k), GaussianScalarBound values[j.val] (2^(p.last+2*p.s+3))) ∧
      GaussianFFTIntegerBounded ((2:ℤ)^p.last) p.k (gaussianDirectTwiddles p.last p.k)
        (fun j => values[j.val]) (2^W₄-1) ∧
      stages.fourth.binary.charge+stages.fourth.controlCharge≤16384*(p.k+1)*2^p.k*(W₄+p.k+2)^2) := table_exp_noisy_tail_fft_work

/-- A sum of these three CALL charges, not a whole-ledger/producer price. -/
example (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let st := tableExpRetainedStages d t input
    let W₂ := 2*p.log+2*p.k+p.s+6
    let W₃ := 2*p.half+2*p.k+p.s+5
    let W₄ := 2*p.last+2*p.k+2*p.s+6
    ((st.second.binary.charge+st.second.controlCharge)+(st.third.binary.charge+st.third.controlCharge))+
      (st.fourth.binary.charge+st.fourth.controlCharge)≤
      (16384*(p.k+1)*2^p.k*(W₂+p.k+2)^2+16384*(p.k+1)*2^p.k*(W₃+p.k+2)^2)+
        16384*(p.k+1)*2^p.k*(W₄+p.k+2)^2 := by
  have h := table_exp_noisy_tail_fft_work d t input P δ hδ hdegree hP hnoise hbudget
  exact Nat.add_le_add (Nat.add_le_add h.2.2.1.2.2 h.2.2.2.1.2.2) h.2.2.2.2.2.2

/-- Supplied N=1 input/table/denominator: negative call is not the positive
conjugation wrapper. These are isolated component checks, not paid-plan runs. -/
example :
    let tab : GaussianFFTStoredTable 0 := Vector.ofFn (Fin.elim0 : Fin 0 → Array GaussianDyadicScalar)
    let xs : Vector GaussianDyadicScalar (2^0) := Vector.ofFn (fun _ => (0,0))
    let n := gaussianFFTControl 1 0 tab xs
    let p := gaussianFFTControlPositive 1 0 tab xs
    n.binary.charge=0 ∧ n.controlCharge=104 ∧ p.binary.charge=2 ∧ p.controlCharge=152 := by
  norm_num [gaussianFFTControlPositive,gaussianFFTControl,gaussianFFTMoveCharge,
    gaussianFFTHeaderCharge,gaussianScalarConj,Vector.getElem_ofFn,Vector.getElem_map]

/-- Generic exp-envelope edge arithmetic, not an actual s=0 paid plan. -/
example : (2:ℝ)^(2*(0+1))=4 ∧ (4:ℝ)+3≤2*4 := by norm_num

end QuantumAlgorithmResearchTests.QSPNoisyTableTailFFTWork
