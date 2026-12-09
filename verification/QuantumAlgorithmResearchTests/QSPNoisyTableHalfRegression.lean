import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableHalf
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableHalf
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- The actual third transform reads the SAME actual second transform's half
bins. This VALUE identity is independent of mathematical accuracy promises. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    stages.third.binary.run=gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k)
      (fun j => (gaussianHalfBins p.k stages.second.binary.run.values)[j.val]) := table_exp_prepared_third_value

/-- Complete literal noisy-input contract, NOT a caller half-accuracy premise.
Both intermediate error and exact half representation are kept, with degree,
true-P boundedness, source accuracy and fixed metadata noise budget intact. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let U := p.last+2*(p.s+1)+3
    let R := gaussianFFTPrecision p.k (p.s+1) U
    let L := generalFloorLogReference p.k p.s (fun i : Fin (d+1) => P.coeff i.val)
    let coeff := (radixTwoNormalisedFourier p.k L).1
    let bins := gaussianHalfBins p.k stages.second.binary.run.values
    p.log=gaussianFFTPrecision p.k (p.s+1) R ∧ p.half=p.log+p.k+1 ∧
    stages.third.binary.run=gaussianDyadicPositiveFFT p.half p.k (gaussianDirectTwiddles p.half p.k)
      (fun j => bins[j.val]) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[j.val]-coeff j‖≤1/(2:ℝ)^(R+p.k) ∧
      gaussianScalarDecode p.half bins[j.val]=
        gaussianHalfReference p.k (fun i => gaussianScalarDecode (p.log+p.k) stages.second.binary.run.values[i.val]) j ∧
      ‖gaussianScalarDecode p.half bins[j.val]-gaussianHalfReference p.k coeff j‖≤1/(2:ℝ)^(R+p.k) ∧
      ‖gaussianScalarDecode p.half stages.third.binary.run.values[j.val]-(sampleHalfProjectionRun p.k L).1 j‖≤1/(2:ℝ)^U ∧
      |(gaussianScalarDecode p.half stages.third.binary.run.values[j.val]).re|≤(p.s:ℝ)+2 := table_exp_noisy_half

/-- Same actual third word and TRUE-P discrete half-reference already match the
existing scalar split-exp interface. This is NOT an actual exp-array value or
fourth-FFT theorem; that still requires its own returned-value connection. -/
example (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ)
    (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let L := generalFloorLogReference p.k p.s (fun i : Fin (d+1) => P.coeff i.val)
    ∀ j : Fin (2^p.k),
      ‖gaussianScalarDecode p.last (gaussianSplitExp p.half stages.third.binary.run.values[j.val] (p.s+2) p.last)-
        Complex.exp ((sampleHalfProjectionRun p.k L).1 j)‖≤3/(2:ℝ)^p.last := by
  have h := table_exp_noisy_half d t input P δ hδ hdegree hP hnoise hbudget
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  intro j
  exact gaussian_split_exp_of_half_approx d p.k p.s p.half p.last pt hpt j _ (h.2.2.2.2 j).2.2.2.1

/-- Small finite half-BIN checks, not generated tables or whole FFT runs.
DC is half weight by increasing the decoder precision; positive frequencies
and Nyquist are FULL weight, high bins are zero. Complex words are preserved. -/
example : gaussianHalfBins 2 (Vector.ofFn (![(2,0),(1,1),(2,0),(1,-1)] : Fin 4 → GaussianDyadicScalar))=
    Vector.ofFn (![(2,0),(2,2),(4,0),(0,0)] : Fin 4 → GaussianDyadicScalar) := by decide
example : gaussianHalfBins 0 (Vector.ofFn (![(3,4)] : Fin 1 → GaussianDyadicScalar))=
    Vector.ofFn (![(3,4)] : Fin 1 → GaussianDyadicScalar) := by decide

/-- Exact decoder law at k=0, with no artificial k>=1 premise. -/
example (b : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode (b+1) (gaussianHalfBins 0 (Vector.ofFn (![x] : Fin 1 → GaussianDyadicScalar)))[0]=
      (2:ℂ)⁻¹*gaussianScalarDecode b x := by
  have hsingle (i : Fin 1) : (![x] : Fin 1 → GaussianDyadicScalar) i = x := by
    fin_cases i
    rfl
  simpa only [gaussianHalfReference,Fin.val_zero,ite_true,Vector.getElem_ofFn,hsingle] using
    gaussian_half_bins_exact b 0 (Vector.ofFn (![x] : Fin 1 → GaussianDyadicScalar)) 0

end QuantumAlgorithmResearchTests.QSPNoisyTableHalf
