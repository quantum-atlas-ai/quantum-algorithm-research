import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitWork
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableSplitWork
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Both final positive-third output words, not the input-bin raw cap.
The original source class is unchanged; no caller output-width certificate. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let W := 2*p.half+2*p.k+p.s+5
    ∀ j : Fin (2^p.k), GaussianScalarBits stages.third.binary.run.values[j.val] W := table_exp_noisy_third_output_bits

/-- Complete literal split-work contract: actual setup and LIVE returned
value identity, same third output, both bit bounds, real strip, eliminated
Size and the ENTIRE nine-part exposed numerical-work predicate. This is not
an operation ledger, primitive-internal memory or producer/array fee bound. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last stages.third.binary.run.values
    let values := samples.previous.previous.previous.previous.previous.previous.values
    let W := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+W+82
    p.half=p.log+p.k+1 ∧ setup.splitBound=p.s+2 ∧
    values=stages.third.binary.run.values.map (fun x => gaussianSplitExp p.half x setup.splitBound p.last) ∧
    ∀ j : Fin (2^p.k),
      let x := stages.third.binary.run.values[j.val]
      GaussianScalarBits x W ∧
      |(gaussianScalarDecode p.half x).re|≤((p.s+2:ℕ):ℝ) ∧
      gaussianSplitSize p.half setup.splitBound p.last x≤S ∧
      GaussianSplitAllWorkBounded p.half x setup.splitBound p.last (65536*S^3) := table_exp_noisy_split_work

/-- A concrete clause consumer: phase-finish precision drops/clamps and
final split products are both covered, not only exponential loop returns. -/
example (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d) (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let B := (gaussianOuterSetupLifetime p).previous.value.splitBound
    let W := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+W+82
    ∀ j : Fin (2^p.k),
      let x := stages.third.binary.run.values[j.val]
      (∀ z ∈ gaussianPhaseFinishWork p.half x.2 (gaussianSplitPrecision B p.last), z.natAbs.size≤65536*S^3) ∧
      (∀ z ∈ gaussianSplitProductWork p.half x B p.last, z.natAbs.size≤65536*S^3) := by
  have h := table_exp_noisy_split_work d t input P δ hδ hdegree hP hnoise hbudget
  dsimp only
  intro j
  have hw := (h.2.2.2 j).2.2.2
  exact ⟨hw.2.2.2.2.2.2.2.1,hw.2.2.2.2.2.2.2.2⟩

/-- Final output conjugation preserves imaginary numerator size even for a
negative input; this scalar fixture is not a full paid-plan execution. -/
example :
    (gaussianScalarConj ((7:ℤ),(-8:ℤ))).2.natAbs.size=4 ∧
    gaussianSplitSize 0 2 0 ((7:ℤ),(-8:ℤ))=86 := by decide

/-- The uniform Size really retains the numerical working precisions and
FFT depth, not just their encoded lengths or the input-bin bit cap. -/
example (c ell k s : ℕ) :
    c+ell+s+(2*c+2*k+s+5)+82=3*c+ell+2*k+2*s+87 := by omega

end QuantumAlgorithmResearchTests.QSPNoisyTableSplitWork
