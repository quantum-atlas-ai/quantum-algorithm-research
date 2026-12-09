import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSoundness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableSourceArena
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Two actual producers on the SAME degree-two input. This is not an equality
of outputs, a transfer of root preservation to FFT, or a transfer of SOURCE
fees to Cayley. The exact adapter explicitly expands the input denominator. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryCayleyArenaIntegrationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Polynomial
open scoped Classical

private def toCayley (a : GaussianDyadicArray 2) : BoundaryCayleyInput :=
  ⟨a.coefficients[0].1, a.coefficients[0].2,
    a.coefficients[1].1, a.coefficients[1].2,
    a.coefficients[2].1, a.coefficients[2].2, 2^a.precision⟩

-- This bridge is exact but NOT compact-exponent cost preserving.
theorem adapter_denominator_bits (a : GaussianDyadicArray 2) :
    (toCayley a).denominator.size = a.precision + 1 := by
  exact Nat.size_pow

private theorem same_input (a : GaussianDyadicArray 2) :
    boundaryCayleyInputPolynomial (toCayley a) = boundaryCayleyArrayPolynomial a := by
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyInputPolynomial, toCayley, boundaryCayleyArrayPolynomial,
    generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ,
    Complex.mk_eq_add_mul_I, div_eq_mul_inv]
  ring

private theorem squared_norm_comparison (P Q R : Polynomial ℂ) (z : ℂ) (e : ℝ)
    (hQ : circleResidual P Q z ≤ e) (hR : circleResidual P R z ≤ e) :
    |‖Q.eval z‖^2 - ‖R.eval z‖^2| ≤ 2*e := by
  rw [circleResidual, abs_le] at hQ hR
  rw [abs_le]
  constructor <;> linarith

/-- Both algorithms consume the same original input; only Cayley contributes
exact boundary roots, and only the FFT wrapper contributes its own arena bound. -/
theorem same_input_distinct_outputs (a : GaussianDyadicArray 2)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyArrayPolynomial a).eval z‖ ≤ 1)
    (h1 : ‖(boundaryCayleyArrayPolynomial a).eval 1‖ = 1) (t : ℕ) :
    ∃ r : BoundaryCayleyKnownPoleResult,
      boundaryCayleyKnownPoleRun (toCayley a) t = some r ∧
      let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
      let wrapper := tableSourceArenaRun 2 t a
      let F := boundaryCayleyArrayPolynomial wrapper.previous.previous.previous.previous.2.2.value
      let s := t + 5
      let k := gramCauchyDegreeGrid 2 s
      let A := k + s + (s + (2 + 1).size + 2) + 16
      W.eval 1 = 0 ∧
      W.roots.filter (fun z => ‖z‖ = 1) =
        (boundaryCayleyKnownPoleReference (toCayley a)).roots.filter (fun z => ‖z‖ = 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (boundaryCayleyArrayPolynomial a) W z ≤ 1/(2:ℝ)^t ∧
        circleResidual (boundaryCayleyArrayPolynomial a) F z ≤ 1/(2:ℝ)^t ∧
        |‖W.eval z‖^2-‖F.eval z‖^2| ≤ 2/(2:ℝ)^t) ∧
      wrapper.sourcePeakBits = wrapper.sourceInitialBits + wrapper.sourceAllocatedBits ∧
      wrapper.sourcePeakBits ≤ 2^54 * ((gaussianArrayPayload a)^2 + A^2) := by
  have hp : boundaryCayleyKnownPoleAdmissible (toCayley a) := by
    refine ⟨by change 0 < 2^a.precision; positivity, ?_, ?_⟩
    · simpa only [same_input] using hP
    · simpa only [same_input] using h1
  obtain ⟨r, hr⟩ := boundary_cayley_known_pole_complete_certificate (toCayley a) hp t
  have hc := boundary_cayley_known_pole_soundness_certificate (toCayley a) t r hr
  have hf := table_source_arena_endpoint 2 t a (by decide) hP
  dsimp only at hc hf ⊢
  obtain ⟨_, _, _, _, hroots, _, hcircle, hpole, _⟩ := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hfft, _, hsum, hspace⟩ := hf
  refine ⟨r, hr, hpole, hroots, ?_, hsum, hspace⟩
  intro z hz
  have hc := hcircle z hz
  rw [same_input] at hc
  have hf := (hfft z hz).1
  refine ⟨hc, hf, ?_⟩
  simpa only [boundaryCayleyArrayPolynomial,mul_one_div] using
    squared_norm_comparison _ _ _ z _ hc hf

private def poleInput : GaussianDyadicArray 2 := ⟨1, #v[(1,0),(0,0),(1,0)]⟩

private theorem pole_eval (z : ℂ) :
    (boundaryCayleyArrayPolynomial poleInput).eval z = (1+z^2)/2 := by
  simp [boundaryCayleyArrayPolynomial, poleInput, generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ,
    Complex.mk_eq_add_mul_I]
  ring

private theorem pole_bound (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyArrayPolynomial poleInput).eval z‖ ≤ 1 := by
  rw [pole_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1:ℂ) (z^2)
  simp only [norm_one, norm_pow, hz, one_pow] at h
  linarith

-- A genuine saturated two-boundary-root input, not a strict-margin fixture.
example : ‖(boundaryCayleyArrayPolynomial poleInput).eval 1‖ = 1 := by
  rw [pole_eval]; norm_num
example : ‖(boundaryCayleyArrayPolynomial poleInput).eval (-1)‖ = 1 := by
  rw [pole_eval]; norm_num
example : toCayley poleInput = ⟨1,0,0,0,1,0,2⟩ := by decide

-- Instantiate the joint theorem without executing the enormous full FFT.
example (t : ℕ) : ∃ r, boundaryCayleyKnownPoleRun (toCayley poleInput) t = some r ∧
    (boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)).eval 1 = 0 := by
  obtain ⟨r, hr, hpole, _⟩ := same_input_distinct_outputs poleInput pole_bound
    (by rw [pole_eval]; norm_num) t
  exact ⟨r, hr, hpole⟩

-- Residual agreement alone does not identify coefficients, even at zero loss.
example : circleResidual (0 : Polynomial ℂ) 1 1 =
    circleResidual (0 : Polynomial ℂ) (-1) 1 ∧
    (1 : Polynomial ℂ) ≠ -1 := by
  constructor
  · norm_num [circleResidual]
  · intro h
    have he := congrArg (fun P : Polynomial ℂ => P.eval 0) h
    norm_num at he

-- Even exact modulus agreement need not identify roots away from the circle.
example : (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (0 : Polynomial ℂ) 1 z = circleResidual 0 X z) ∧
    (1 : Polynomial ℂ).eval 0 ≠ 0 ∧ (X : Polynomial ℂ).eval 0 = 0 := by
  refine ⟨?_, by simp, by simp⟩
  intro z hz
  simp [circleResidual, hz]

#print axioms same_input
#print axioms adapter_denominator_bits
#print axioms same_input_distinct_outputs
#print axioms squared_norm_comparison

end Qatlib.Tests.QSPBoundaryCayleyArenaIntegrationRegression
