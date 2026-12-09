import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyLocatorGapFamily
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyLocatorGapFamily
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Literal original exact-word class, not an assumed accurate factor or free P. -/
example : ∀ (b : ℚ), 0<b → b≤1/2 →
    let xs : List GaussianRat := [((1-b)/2,0),(b,0),((1-b)/2,0)]
    let P := dataPolynomial xs
    let h : Fin 2 → ℂ := ![(((1-(b:ℝ)^2)/2:ℝ):ℂ),(((1-(b:ℝ))^2/4:ℝ):ℂ)]
    let κ := b*(1-b)
    xs.length=3 ∧ P.natDegree≤2 ∧ 0<κ ∧ κ≤1 ∧ (h 0).im=0 ∧
    (∑ i : Fin 3, ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)=0 ∧
    noisyPacketMass 2 xs=1 ∧
    (∀ z : ℂ, ‖z‖=1 →
      ‖P.eval z‖^2+‖z-1‖^2*(complexLaurentEval h z).re=1 ∧
      (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤1) ∧
    (complexLaurentEval h (-1)).re=(κ:ℝ) ∧ (complexLaurentEval h 1).re=1-(b:ℝ) :=
  noisy_locator_gap_family

example : ∀ (b ρ : ℚ), 0<b → b≤1/2 →
    noisyProfileNativeGamma [((1-b)/2,0),(b,0),((1-b)/2,0)] 2 1 ρ 0=36*ρ :=
  noisy_locator_gap_gamma

/-- Raw schedule dependence already present without a Gamma-admissibility premise. -/
example : ∀ (b ρ : ℚ), 0<b → b≤1/2 → 0<ρ → ρ≤1 → ∀ k s v : ℕ,
    let out := noisyProfileNativeSplitCompletion [((1-b)/2,0),(b,0),((1-b)/2,0)]
      2 1 (b*(1-b)) 1 ρ 0 k s v
    Nat.ceil ((2:ℚ)/(b*(1-b)))≤out.run.previous.source.locator.gridSize :=
  noisy_locator_gap_raw_grid

/-- Actual source prefix, its exact counters and unit/near correctness. The
source's literal Gamma condition is rewritten to 36*rho inside this consumer. -/
example (b ρ : ℚ) (hb : 0<b) (hbhalf : b≤1/2) (hρ : 0<ρ) (hΓ : 36*ρ≤b*(1-b)/2)
    (k s v : ℕ) :
    let xs : List GaussianRat := [((1-b)/2,0),(b,0),((1-b)/2,0)]
    let κ := b*(1-b)
    let out := noisyProfileNativeSplitCompletion xs 2 1 κ 1 ρ 0 k s v
    let loc := out.run.previous.source.locator
    let G := Nat.ceil (2/(κ*ρ))
    let L := Nat.ceil (144/κ^2)
    loc=countedNoisyContactLocator xs κ 1 ρ ∧
    loc.gridSize=G ∧ L≤loc.gridSize ∧ loc.sampleVisits=4*G+2 ∧
    loc.hornerCoefficientVisits=3*(4*G+2) ∧
    4*L+2≤loc.sampleVisits ∧ 3*(4*L+2)≤loc.hornerCoefficientVisits ∧
    ‖gaussianRatComplex loc.selected‖=1 ∧ ‖gaussianRatComplex loc.selected-1‖<(ρ:ℝ) := by
  have hadmit : noisyProfileNativeGamma (noisyLocatorGapWords b) 2 1 ρ 0≤noisyLocatorGapKappa b/2 := by
    rw [noisy_locator_gap_gamma b ρ hb hbhalf]
    exact hΓ
  simpa only [noisyLocatorGapWords,noisyLocatorGapKappa,noisyCircleGridSize,mul_one] using
    noisy_locator_gap_source_counts b ρ hb hbhalf hρ hadmit k s v

/-- Same exact data are independently recognized by the OLD convex program;
this theorem says nothing about an unknown true P at positive noise. -/
example : ∀ (b : ℚ), 0<b → b≤1/2 →
    let xs : List GaussianRat := [((1-b)/2,0),(b,0),((1-b)/2,0)]
    let p : Fin 3 → ℚ := fun i => (xs.getD i.val gzero).1
    convexInput p=dataPolynomial xs ∧ convexAccept p=true ∧ convexRootLocator p=some 1 :=
  noisy_locator_gap_convex

/-- Literal finite integer word representation, not a redefined payload model. -/
example (q : ℕ) : noisyLocatorGapArray q=
    ⟨q+1,Vector.ofFn (fun i : Fin 3 => if i.val=1 then (2,0) else (((2^q-1:ℕ):ℤ),0))⟩ := rfl

example : ∀ (q : ℕ), 1≤q →
    let w : Fin 3 → GaussianDyadicScalar := fun i =>
      if i.val=1 then (2,0) else (((2^q-1:ℕ):ℤ),0)
    (q+1).size+(∑ i : Fin 3, ((w i).1.natAbs.size+(w i).2.natAbs.size+2))≤
      3*q+9+(q+1).size := noisy_locator_gap_array_payload

example : ∀ (q : ℕ) (i : Fin 3),
    ((((noisyLocatorGapArray q).coefficients[i.val].1:ℚ)/(2:ℚ)^(q+1)),
      (((noisyLocatorGapArray q).coefficients[i.val].2:ℚ)/(2:ℚ)^(q+1)))=
      ([((1-1/(2:ℚ)^q)/2,0),(1/(2:ℚ)^q,0),((1-1/(2:ℚ)^q)/2,0)] : List GaussianRat).getD i.val gzero :=
  noisy_locator_gap_array_words

/-- Exact q-family visit theorem: no scan benchmark, tail success, oracle cost
or all-algorithm lower bound is smuggled into these natural counters. -/
example : ∀ (q : ℕ), 1≤q → ∀ (ρ : ℚ), 0<ρ →
    noisyProfileNativeGamma [((1-1/(2:ℚ)^q)/2,0),(1/(2:ℚ)^q,0),((1-1/(2:ℚ)^q)/2,0)] 2 1 ρ 0≤
      (1/(2:ℚ)^q)*(1-1/(2:ℚ)^q)/2 → ∀ k s v : ℕ,
    let b : ℚ := 1/2^q
    let out := noisyProfileNativeSplitCompletion [((1-b)/2,0),(b,0),((1-b)/2,0)]
      2 1 (b*(1-b)) 1 ρ 0 k s v
    144*4^q≤out.run.previous.source.locator.gridSize ∧
    576*4^q+2≤out.run.previous.source.locator.sampleVisits ∧
    1728*4^q+6≤out.run.previous.source.locator.hornerCoefficientVisits := noisy_locator_gap_dyadic_counts

/-- Explicit admissible controls, so the q-family count statement is not a
conditional on an uninhabited Gamma promise. Still only source-prefix counts. -/
example : ∀ (q : ℕ), 1≤q → ∀ k s v : ℕ,
    let b : ℚ := 1/2^q
    let κ := b*(1-b)
    let ρ := κ/72
    let xs : List GaussianRat := [((1-b)/2,0),(b,0),((1-b)/2,0)]
    let out := noisyProfileNativeSplitCompletion xs 2 1 κ 1 ρ 0 k s v
    gaussianArrayPayload (noisyLocatorGapArray q)≤3*q+9+(q+1).size ∧
    0<ρ ∧ noisyProfileNativeGamma xs 2 1 ρ 0=κ/2 ∧
    144*4^q≤out.run.previous.source.locator.gridSize ∧
    576*4^q+2≤out.run.previous.source.locator.sampleVisits ∧
    1728*4^q+6≤out.run.previous.source.locator.hornerCoefficientVisits := noisy_locator_gap_dyadic_admissible

/-- Kernel metadata arithmetic only: these do not execute the 4096-grid scan. -/
example : noisyCircleGridSize (3/16) 1 (1/384)=4096 := by norm_num [noisyCircleGridSize]
example : noisyProfileNativeGamma (noisyLocatorGapWords (1/4)) 2 1 (1/384) 0=3/32 := by
  rw [noisy_locator_gap_gamma (1/4) (1/384) (by norm_num) (by norm_num)]
  norm_num
example : gaussianArrayPayload (noisyLocatorGapArray 2)=14 := by decide
example : convexRootLocator (noisyLocatorGapRealInput (1/4))=some 1 :=
  (noisy_locator_gap_convex (1/4) (by norm_num) (by norm_num)).2.2
example : noisyLocatorGapKappa 0=0 ∧ convexRootLocator (noisyLocatorGapRealInput 0)=none := by
  norm_num [noisyLocatorGapKappa,convexRootLocator,convexAccept,noisyLocatorGapRealInput,noisyLocatorGapWords]

/-- Symbolic actual-program instantiation, NOT execution of its full scan. -/
example (k s v : ℕ) :
    let out := noisyProfileNativeSplitCompletion (noisyLocatorGapWords (1/4)) 2 1 (3/16) 1 (1/384) 0 k s v
    out.run.previous.source.locator.sampleVisits=16386 := by
  have hc := noisy_locator_gap_source_counts (1/4) (1/384) (by norm_num) (by norm_num) (by norm_num)
    (by rw [noisy_locator_gap_gamma (1/4) (1/384) (by norm_num) (by norm_num)];norm_num [noisyLocatorGapKappa]) k s v
  have hkappa : noisyLocatorGapKappa (1/4)=3/16 := by norm_num [noisyLocatorGapKappa]
  have hg : noisyCircleGridSize (3/16) 1 (1/384)=4096 := by norm_num [noisyCircleGridSize]
  simpa only [hkappa,hg,show 4*4096+2=16386 by decide] using hc.2.2.2.1

end QuantumAlgorithmResearchTests.QSPNoisyLocatorGapFamily
