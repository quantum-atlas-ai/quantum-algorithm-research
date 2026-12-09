import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableFirstLog
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableFirstLog
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Same executable precision, including k/B/r zero boundaries. -/
example : ∀ k B r : ℕ,
    let a := gaussianFFTPrecision k B r
    (3:ℝ)^k*(2/(2:ℝ)^a+(k:ℝ)*((B:ℝ)+1)*(2/(2:ℝ)^a))≤1/(2:ℝ)^(r+1) :=
  gaussian_fft_precision_half_budget
example : ∀ k r : ℕ, gaussianFFTPrecision k 2 r=gaussianFFTPrecision k 1 r := noisy_first_precision_cap_eq

/-- Generated-table and actual-source errors are internal, not caller accuracy
certificates. Noise enters once AFTER the numerical FFT on the WORD polynomial. -/
example : ∀ (d k r : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → δ≤1 → d+1≤2^k → P.natDegree≤d →
    (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    let a := gaussianFFTPrecision k 1 r
    let first := generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k)
      (gaussianShortShiftReencode (gaussianArrayInput input) a)
    ∀ j : Fin (2^k),
      let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
      ‖gaussianScalarDecode a first.values[j.val]-P.eval z‖≤δ+1/(2:ℝ)^(r+1) := noisy_word_first_samples

/-- Literal structural view of ONE actual live-table prepared record. -/
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)) :
    tableExpPreparedStages d p source=
      let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous
      r.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages := rfl

example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    (tableExpPreparedStages d p source).first.binary.run=
      generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
        (fun i => source[i.val]) := table_exp_prepared_first_value

/-- Logs are the program's local feed VALUES, not an invented stored field or
an independent accurate oracle. This identity holds even for bad inputs. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let logs := stages.first.binary.run.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    stages.second.binary.run=gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k)
      (fun j => logs[j.val]) := table_exp_prepared_second_value

example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → d+1≤2^k → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^(s+(gaussianOptimizedPrecisions k s v).log+7) →
    let prec := gaussianOptimizedPrecisions k s v
    let first := generalFloorIntegerSamples d k prec.first (gaussianDirectTwiddles prec.first k)
      (gaussianShortShiftReencode (gaussianArrayInput input) prec.first)
    let logs := first.values.map (fun x =>
      gaussianDyadicLog (2*prec.first+s) (gaussianIntegerDefect prec.first s x).toNat prec.log)
    ∀ j : Fin (2^k),
      let z := (Complex.exp ((2*Real.pi/(2^k:ℕ):ℝ)*Complex.I))^j.val
      let D := gaussianIntegerDefect prec.first s first.values[j.val]
      ‖gaussianScalarDecode prec.first first.values[j.val]-P.eval z‖≤1/(2:ℝ)^(s+prec.log+6) ∧
      0<D ∧ (D.toNat:ℤ)=D ∧ (1/(2:ℝ)^s)/2≤(D:ℝ)/(2:ℝ)^(2*prec.first+s) ∧
      ‖gaussianScalarDecode prec.log logs[j.val]-
        ((Real.log (1+1/(2:ℝ)^s-‖P.eval z‖^2):ℝ):ℂ)‖≤2/(2:ℝ)^prec.log := noisy_word_first_log

example (d t : ℕ) (input : GaussianDyadicArray d) :
    tableExpRetainedStages d t input=
      let w := tableExpRetainedRun d t input
      let prep := w.previous.previous.1
      let view := prep.2.2.previous.previous.previous.previous
      view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages := rfl

example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    tableExpRetainedStages d t input=tableExpPreparedStages d (gramCauchyDegreePlan d t).value
      (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values := table_exp_retained_stages_value

/-- Full literal actual-paid-plan contract. No observed-word norm<=1 is an
input. Seventeen coverage is structural, NOT the old conditional numeric bill. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let first := stages.first.binary.run
    let logs := first.values.map (fun x =>
      gaussianDyadicLog (2*p.first+p.s) (gaussianIntegerDefect p.first p.s x).toNat p.log)
    p.s=t+5 ∧ p.precisions=gaussianOptimizedPrecisions p.k p.s p.v ∧
    first=generalFloorIntegerSamples d p.k p.first (gaussianDirectTwiddles p.first p.k)
      (gaussianShortShiftReencode (gaussianArrayInput input) p.first) ∧
    stages.second.binary.run=gaussianDyadicFFT p.log p.k (gaussianDirectTwiddles p.log p.k)
      (fun j => logs[j.val]) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      let z := (Complex.exp ((2*Real.pi/(2^p.k:ℕ):ℝ)*Complex.I))^j.val
      let D := gaussianIntegerDefect p.first p.s first.values[j.val]
      ‖gaussianScalarDecode p.first first.values[j.val]-P.eval z‖≤1/(2:ℝ)^(p.s+p.log+6) ∧
      0<D ∧ (D.toNat:ℤ)=D ∧ (1/(2:ℝ)^p.s)/2≤(D:ℝ)/(2:ℝ)^(2*p.first+p.s) ∧
      ‖gaussianScalarDecode p.log logs[j.val]-
        ((Real.log (1+1/(2:ℝ)^p.s-‖P.eval z‖^2):ℝ):ℂ)‖≤2/(2:ℝ)^p.log := table_exp_noisy_first_log

/-- Small metadata only. No generated table or FFT vector is evaluated. -/
example : gaussianFFTPrecision 0 1 0=5 ∧ gaussianFFTPrecision 0 2 0=5 := by decide
example : (3:ℝ)^0*(2/(2:ℝ)^5+(0:ℝ)*(2+1)*(2/(2:ℝ)^5))≤1/(2:ℝ)^(0+1) := by norm_num

/-- SCALAR boundary counterexample, NOT an actual full-FFT experiment:
true sample 1, computed scalar 17/16, floor 1/8 gives negative defect.
The total implementation clamps it to 0; positivity needs a noise budget. -/
example : ‖gaussianScalarDecode 4 (17,0)-(1:ℂ)‖=(1/16:ℝ) := by
  have hsqrt : Real.sqrt (256 : ℝ) = 16 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [gaussianScalarDecode,Complex.norm_def,Complex.normSq_apply,hsqrt]
example : gaussianIntegerDefect 4 3 (17,0)=(-8:ℤ) ∧
    (gaussianIntegerDefect 4 3 (17,0)).toNat=0 := by decide

end QuantumAlgorithmResearchTests.QSPNoisyTableFirstLog
