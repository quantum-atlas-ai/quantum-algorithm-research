import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableExp
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableExp
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact LIVE-array returned values, no accuracy or nonempty premise. -/
example : ∀ (a B b : ℕ) (m : ℕ) (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.values=
      xs.map (fun x => gaussianSplitExp a x B b) := table_exp_live_split_values

/-- The cap is the actual paid setup's word, not a caller replacement. -/
example : ∀ p : GaussianParameterValues,
    (gaussianOuterSetupLifetime p).previous.value.splitBound=p.s+2 := table_exp_setup_split_bound

/-- Full body-local LIVE array and its feed into the SAME actual fourth FFT.
No scalar map is substituted for an unproved runtime return value. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last) ∧
    stages.fourth.binary.run=gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k)
      (fun j => values[j.val]) := table_exp_prepared_fourth_value

/-- Complete literal original-P noisy-word consumer: same source budget, TRUE
floored-log half, actual LIVE values, actual fourth FFT, actual decoder exponent,
all metadata and structural coverage. No observed unit bound/accurate vector. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let L := generalFloorLogReference p.k p.s (fun i : Fin (d+1) => P.coeff i.val)
    let f : Fin (2^p.k) → ℂ := fun j => Complex.exp ((sampleHalfProjectionRun p.k L).1 j)
    let M := 2^(2*(p.s+1))
    let b₀ := gaussianFFTPrecision p.k M p.v
    setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x (p.s+2) p.last) ∧
    stages.fourth.binary.run=gaussianDyadicFFT p.last p.k (gaussianDirectTwiddles p.last p.k)
      (fun j => values[j.val]) ∧
    p.last=b₀+1 ∧ p.exponent=p.last+p.k ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode p.last values[j.val]-f j‖≤3/(2:ℝ)^p.last ∧
      ‖gaussianScalarDecode p.exponent stages.fourth.binary.run.values[j.val]-
        (radixTwoNormalisedFourier p.k f).1 j‖≤1/(2:ℝ)^(p.v+p.k) := table_exp_noisy_exp_fourier

/-- Zero input length is covered by the returned-value identity; no scalar
exponential, generated table or FFT vector is evaluated by this check. -/
example (a B b : ℕ) :
    (gaussianExpLiveSplitArray a B b (Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar))).previous.previous.previous.previous.previous.previous.values=
      Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar) := by
  rw [table_exp_live_split_values]
  apply Vector.ext
  intro i hi
  omega

/-- Small selector/ulp arithmetic only. Do not replace the executed last=7
by the proof budget's b0=6 decoder or infer this is an actual paid-plan run. -/
example : (gaussianOptimizedPrecisions 0 0 0).last=7 ∧
    gaussianFFTPrecision 0 (2^(2*(0+1))) 0=6 := by decide
example : (3:ℝ)/(2:ℝ)^7≤2/(2:ℝ)^6 := by norm_num

end QuantumAlgorithmResearchTests.QSPNoisyTableExp
