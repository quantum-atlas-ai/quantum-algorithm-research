import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeEndpoint
import Qatlib.Papers.InfiniteQSP26.MainResults
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPGates
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost

/-! The real finite Gaussian Fourier output and its projected Hankel systems
supply approximate phase parameters for the actual source QSP matrices.
Inverse/atan remain mathematical; only the explicitly retained producer and
projection fees are claimed. The original factor precedes every precision. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Qatlib Polynomial Matrix
open scoped Matrix.Norms.L2Operator

theorem rhw_qsp_bridge_target_budget (d s : ℕ) :
    ((2*d+1:ℕ):ℝ)*(1/(2:ℝ)^(rhwQSPBridgeTarget d s))≤1/(2:ℝ)^s := by
  have hN : ((2*d+1:ℕ):ℝ)≤(2:ℝ)^(2*d+1).size := by
    exact_mod_cast (Nat.lt_size_self (2*d+1)).le
  dsimp only [rhwQSPBridgeTarget]
  rw [pow_add,mul_one_div]
  calc
    _ ≤ (2:ℝ)^(2*d+1).size/((2:ℝ)^s*(2:ℝ)^(2*d+1).size) :=
      div_le_div_of_nonneg_right hN (by positivity)
    _ = _ := by field_simp

theorem rhw_qsp_bridge_approximate_response (ψ χ : ℕ → ℝ) (d s : ℕ)
    (f : ℝ → ℝ)
    (hf : ∀ x : ℝ,0≤x → x≤1 → (rhwQSPBridgeOperator ψ x d false false).im=f x)
    (h : ∀ k≤d,|χ k-ψ k|≤1/(2:ℝ)^(rhwQSPBridgeTarget d s)) :
    ∀ x : ℝ,0≤x → x≤1 → rhwQSPBridgeOperator χ x d∈Matrix.unitaryGroup Bool ℂ ∧
    ‖rhwQSPBridgeOperator χ x d-rhwQSPBridgeOperator ψ x d‖≤1/(2:ℝ)^s ∧
    |(rhwQSPBridgeOperator χ x d false false).im-f x|≤1/(2:ℝ)^s := by
  intro x hx hx1
  have he := (Qatlib.Papers.InfiniteQSP26.MainResults.rhw_qsp_bridge_qsp_difference χ ψ d x _ hx hx1 (by positivity) h).trans
    (rhw_qsp_bridge_target_budget d s)
  refine ⟨rhw_qsp_bridge_qsp_unitary χ x d hx hx1,he,?_⟩
  have hh := Complex.abs_im_le_norm ((rhwQSPBridgeOperator χ x d-rhwQSPBridgeOperator ψ x d) false false)
  have hb := Qatlib.Papers.InfiniteQSP26.MainResults.rhw_qsp_bridge_entry_bound (rhwQSPBridgeOperator χ x d-rhwQSPBridgeOperator ψ x d) false false
  have hs := hh.trans (hb.trans he)
  simpa only [Matrix.sub_apply,Complex.sub_im,hf x hx hx1] using hs

/-- G612: one original reference factor, actual finite data, actual QSP response. -/
theorem rhw_qsp_bridge_finite_data_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ x : ℝ,0≤x → x≤1 →
      (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d false false).im=rhwEvenChebyshevFunction d a x) ∧
    ∀ s : ℕ,
      let q := rhwQSPBridgeTarget d s
      let t := rhwHankelTarget d u q
      let r := paidFiniteRatioRun (2*d) u t original
      let input := rhwFiniteChebyshevHankelData d b u t w
      let p := rhwHankelProjection d input
      let c' := rhwHankelDecoded p.output
      let χ := fun k => rhwHankelAngle d k c'
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      input.precision=r.output.precision ∧
      (∀ j : Fin (d+1),input.coefficients[j.val]=r.output.coefficients[d+j.val]'(by have := j.isLt; omega)) ∧
      p.output.precision=input.precision ∧
      (∀ j : Fin (d+1),c' j=rhwHankelDecoded input j ∧
        (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
      p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
      (∀ k≤d,rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
        0<rhwHankelA d k c' ∧ |χ k-rhwQSPBridgeActualPhases d β R k|≤1/(2:ℝ)^q) ∧
      (∀ x : ℝ,0≤x → x≤1 → rhwQSPBridgeOperator χ x d∈Matrix.unitaryGroup Bool ℂ ∧
        ‖rhwQSPBridgeOperator χ x d-rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
        |(rhwQSPBridgeOperator χ x d false false).im-rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  obtain ⟨R,hR,_hc,_hpal,_hrec,hall⟩ := rhw_original_chebyshev_finite_data_certificate d b u w hd hgap
  have hs : ∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|<1 := by
    intro x hx hx1
    exact (hgap x hx hx1).trans_lt (sub_lt_self _ (by positivity))
  have hf := rhw_qsp_bridge_original_response d a R hs hR
  refine ⟨R,hR,hf,?_⟩
  intro s
  have he := hall (rhwQSPBridgeTarget d s)
  dsimp only at he ⊢
  generalize ht : rhwHankelTarget d u (rhwQSPBridgeTarget d s)=t at he ⊢
  let input := rhwFiniteChebyshevHankelData d b u t w
  let p := rhwHankelProjection d input
  let c' := rhwHankelDecoded p.output
  let χ := fun k => rhwHankelAngle d k c'
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := he
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_,?_⟩
  · simpa only [rhwQSPBridgeActualPhases] using h8
  · have hphase : ∀ k≤d,|χ k-rhwQSPBridgeActualPhases d β R k|≤1/(2:ℝ)^(rhwQSPBridgeTarget d s) :=
      fun k hk => (h8 k hk).2.2
    exact rhw_qsp_bridge_approximate_response (rhwQSPBridgeActualPhases d β R) χ d s
      (rhwEvenChebyshevFunction d a) hf hphase

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
