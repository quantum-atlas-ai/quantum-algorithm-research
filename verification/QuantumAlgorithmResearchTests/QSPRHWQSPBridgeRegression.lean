import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeFiniteData
import Qatlib.Papers.InfiniteQSP26.MainResults
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPGates
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LaurentPolys.FiniteBitCost

set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWQSPBridgeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Qatlib Polynomial Matrix
open scoped Matrix.Norms.L2Operator

example : (∀ φ : ℝ, rhwQSPBridgePhase φ∈Matrix.unitaryGroup Bool ℂ) ∧
  (∀ x : ℝ, 0≤x → x≤1 → rhwQSPBridgeSignal x∈Matrix.unitaryGroup Bool ℂ) ∧
  (∀ θ : ℝ, θ∈Set.Icc (0:ℝ) (Real.pi/2) →
    Hadamard*rhwQSPBridgeDiagonal (Complex.exp ((θ:ℂ)*Complex.I))*Hadamard=
      rhwQSPBridgeSignal (Real.cos θ)) := rhw_qsp_bridge_gate_certificate
#print axioms rhw_qsp_bridge_gate_certificate

example : ∀ φ : ℝ, φ∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) →
  (Real.sqrt (1+Complex.normSq (rhwQSPBridgeCoefficient φ)))⁻¹=Real.cos φ ∧
  rhwQSPBridgeFactor (rhwQSPBridgeCoefficient φ)=
    rhwQSPBridgeMatrix (Real.cos φ:ℂ) (Complex.I*(Real.sin φ:ℂ))
      (Complex.I*(Real.sin φ:ℂ)) (Real.cos φ:ℂ) ∧
  Hadamard*rhwQSPBridgeFactor (rhwQSPBridgeCoefficient φ)*Hadamard=rhwQSPBridgePhase φ := rhw_qsp_bridge_factor_certificate
#print axioms rhw_qsp_bridge_factor_certificate

example : ∀ (gs : List ℂ) (w : ℂ), ‖w‖=1 →
  rhwQSPBridgePair gs (w^2)*(rhwQSPBridgeDiagonal w)^gs.length=
    rhwQSPBridgeWord w gs*rhwQSPBridgeDiagonal w ∧
  (gs≠[] → rhwQSPBridgeWord w gs=
    rhwQSPBridgePair gs (w^2)*(rhwQSPBridgeDiagonal w)^(gs.length-1)) ∧
  (∀ d : ℕ, (rhwQSPBridgeDiagonal w)^d*rhwQSPBridgeCentered d gs (w^2)*
    (rhwQSPBridgeDiagonal w)^d=rhwQSPBridgePair gs (w^2)*(rhwQSPBridgeDiagonal w)^(2*d)) := rhw_qsp_bridge_transfer_certificate
#print axioms rhw_qsp_bridge_transfer_certificate

example : ∀ (ψ : ℕ → ℝ) (d : ℕ) (θ : ℝ),
  θ∈Set.Icc (0:ℝ) (Real.pi/2) →
  (∀ k≤d,ψ k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) →
  let w := Complex.exp ((θ:ℂ)*Complex.I)
  (rhwQSPBridgeGammas ψ d).length=2*d+1 ∧
  (∀ k≤d, (rhwQSPBridgeGammas ψ d).getD (d-k) 0=rhwQSPBridgeCoefficient (ψ k) ∧
    (rhwQSPBridgeGammas ψ d).getD (d+k) 0=rhwQSPBridgeCoefficient (ψ k)) ∧
  rhwQSPBridgeOperator ψ (Real.cos θ) d=
    Hadamard*(rhwQSPBridgeDiagonal w)^d*
      rhwQSPBridgeCentered d (rhwQSPBridgeGammas ψ d) (w^2)*(rhwQSPBridgeDiagonal w)^d*Hadamard := rhw_qsp_bridge_operator_certificate
#print axioms rhw_qsp_bridge_operator_certificate

example : ∀ (ψ : ℕ → ℝ) (d : ℕ) (θ : ℝ),
  θ∈Set.Icc (0:ℝ) (Real.pi/2) →
  (∀ k≤d,ψ k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) →
  let z := Complex.exp (((2*θ:ℝ):ℂ)*Complex.I)
  (rhwQSPBridgeOperator ψ (Real.cos θ) d).transpose=rhwQSPBridgeOperator ψ (Real.cos θ) d ∧
  Complex.I*((rhwQSPBridgeOperator ψ (Real.cos θ) d) false false).im=
    (z^d)⁻¹*(nlftSU2 (rhwQSPBridgeGammas ψ d)).2.eval z := rhw_qsp_bridge_observable_certificate
#print axioms rhw_qsp_bridge_observable_certificate

example : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i,(β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ i : Fin (2*d+1),β ⟨2*d-i.val,by omega⟩=β i) →
  let ψ := rhwQSPBridgeActualPhases d β R
  (∀ k≤d,ψ k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
    ψ k=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
  rhwQSPBridgeGammas ψ d=rhwSuffixReferenceGammas d β R ∧
  nlftSU2 (rhwQSPBridgeGammas ψ d)=(rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
  (∀ θ : ℝ, θ∈Set.Icc (0:ℝ) (Real.pi/2) →
    let w := Complex.exp ((θ:ℂ)*Complex.I)
    rhwQSPBridgeOperator ψ (Real.cos θ) d=Hadamard*(rhwQSPBridgeDiagonal w)^d*
      rhwQSPBridgeCentered d (rhwSuffixReferenceGammas d β R) (w^2)*
      (rhwQSPBridgeDiagonal w)^d*Hadamard ∧
    Complex.I*((rhwQSPBridgeOperator ψ (Real.cos θ) d) false false).im=
      strictRatioLaurentInput d β (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))) := rhw_qsp_bridge_actual_reference_certificate
#print axioms rhw_qsp_bridge_actual_reference_certificate

example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ k≤d,rhwQSPBridgeActualPhases d β R k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
      rhwQSPBridgeActualPhases d β R k=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
    rhwQSPBridgeGammas (rhwQSPBridgeActualPhases d β R) d=rhwSuffixReferenceGammas d β R ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d∈Matrix.unitaryGroup Bool ℂ ∧
      (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d false false).im=rhwEvenChebyshevFunction d a x) := rhw_qsp_bridge_original_function_certificate
#print axioms rhw_qsp_bridge_original_function_certificate

example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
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
        |(rhwQSPBridgeOperator χ x d false false).im-rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := rhw_qsp_bridge_finite_data_certificate
#print axioms rhw_qsp_bridge_finite_data_certificate


private def signedWords : Vector ℤ 2 := #v[1,-1]
private theorem signed_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x=(1-x^2)/2 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,signedWords,
    Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
  ring
private theorem signed_bound : ∀ x : ℝ,0≤x → x≤1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x|≤1-1/(2:ℝ)^1 := by
  intro x hx hx1
  rw [signed_function,abs_of_nonneg (by nlinarith)]
  norm_num
  nlinarith

-- The words really represent a nonconstant input, not the zero-angle fixture.
example : rhwFiniteChebyshevInput 1 2 signedWords=
    (⟨3,#v[((0:ℤ),-1),(0,2),(0,-1)]⟩:GaussianDyadicArray 2) := by decide

example : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
    ∀ x : ℝ,0≤x → x≤1 →
      (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
        (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1 false false).im=(1-x^2)/2 := by
  obtain ⟨R,hR,_hb,_hg,hf⟩ := rhw_qsp_bridge_original_function_certificate 1 2 1 signedWords (by decide) signed_bound
  exact ⟨R,hR,fun x hx hx1 => ((hf x hx hx1).2).trans (signed_function x)⟩

-- One R for every tolerance, actual finite-data phases and all signal inputs.
-- Their own producer/projection charges accompany, not replace, operator accuracy.
example :
  let d : ℕ := 1
  let b : ℕ := 2
  let u : ℕ := 1
  let original := rhwFiniteChebyshevInput d b signedWords
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b signedWords)
  ∃ R : Polynomial ℂ,strictRatioOuterSpec β R ∧
  ∀ s : ℕ,
    let q := rhwQSPBridgeTarget d s
    let t := rhwHankelTarget d u q
    let r := paidFiniteRatioRun (2*d) u t original
    let input := rhwFiniteChebyshevHankelData d b u t signedWords
    let p := rhwHankelProjection d input
    let c' := rhwHankelDecoded p.output
    let χ := fun k => rhwHankelAngle d k c'
    r.entries.length=19 ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
    (∀ k≤d,0<rhwHankelA d k c') ∧
    (∀ x : ℝ,0≤x → x≤1 → rhwQSPBridgeOperator χ x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator χ x d-rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator χ x d false false).im-(1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,_hf,hall⟩ := rhw_qsp_bridge_finite_data_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,?_⟩
  intro s
  have he := hall s
  dsimp only at he ⊢
  generalize ht : rhwHankelTarget 1 1 (rhwQSPBridgeTarget 1 s)=t at he ⊢
  obtain ⟨h1,h2,_h3,_h4,_h5,_h6,h7,h8,h9⟩ := he
  refine ⟨h1,h2,h7,fun k hk => (h8 k hk).2.1,?_⟩
  intro x hx hx1
  have h := h9 x hx hx1
  exact ⟨h.1,h.2.1,by simpa only [signed_function] using h.2.2⟩

-- Degree loss and zero outer coefficients are allowed without changing the nominal d.
private def loweredWords : Vector ℤ 2 := #v[1,0]
private theorem lowered_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords) x=1/4 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,loweredWords,Fin.sum_univ_succ]
example : ∃ R : Polynomial ℂ, ∀ x : ℝ,0≤x → x≤1 →
    (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
      (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords)) R) x 1 false false).im=1/4 := by
  have hgap : ∀ x : ℝ,0≤x → x≤1 →
      |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 loweredWords) x|≤1-1/(2:ℝ)^1 := by
    intro x _ _
    rw [lowered_function]
    norm_num
  obtain ⟨R,_hR,_hb,_hg,hf⟩ := rhw_qsp_bridge_original_function_certificate 1 2 1 loweredWords (by decide) hgap
  exact ⟨R,fun x hx hx1 => ((hf x hx hx1).2).trans (lowered_function x)⟩

-- d=0 is a real nonzero one-phase operator; no empty-product convention is misused.
example (φ : ℝ) (hφ : φ∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) (θ : ℝ)
    (hθ : θ∈Set.Icc (0:ℝ) (Real.pi/2)) :
    rhwQSPBridgeOperator (fun _ => φ) (Real.cos θ) 0=rhwQSPBridgePhase φ ∧
    Complex.I*((rhwQSPBridgeOperator (fun _ => φ) (Real.cos θ) 0) false false).im=
      Complex.I*(Real.sin φ:ℂ) := by
  have h := rhw_qsp_bridge_observable_certificate (fun _ => φ) 0 θ hθ (fun _ _ => hφ)
  refine ⟨rfl,?_⟩
  rw [rhwQSPBridgeOperator,rhw_qsp_bridge_phase_exp]
  simp [rhwQSPBridgeMatrix,Complex.mul_im]

-- Negative phases and both signal endpoints are covered by the full identity.
noncomputable def mixedPhases (k : ℕ) : ℝ := if k=0 then Real.arctan (-(1/2:ℝ)) else Real.arctan (1/3)
private theorem mixed_branch : ∀ k≤1,mixedPhases k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
  intro k _
  unfold mixedPhases
  split_ifs <;> exact ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
example (θ : ℝ) (hθ : θ=0 ∨ θ=Real.pi/2) :
    let w := Complex.exp ((θ:ℂ)*Complex.I)
    rhwQSPBridgeOperator mixedPhases (Real.cos θ) 1=
      Hadamard*(rhwQSPBridgeDiagonal w)^1*rhwQSPBridgeCentered 1
        (rhwQSPBridgeGammas mixedPhases 1) (w^2)*(rhwQSPBridgeDiagonal w)^1*Hadamard := by
  have ht : θ∈Set.Icc (0:ℝ) (Real.pi/2) := by
    rcases hθ with rfl|rfl <;> constructor <;> first | positivity | exact le_rfl
  exact (rhw_qsp_bridge_operator_certificate mixedPhases 1 θ ht mixed_branch).2.2

-- The singular tan boundary is not silently treated as a valid normalized dictionary input.
example : ¬(Real.pi/2∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) := by simp
example (d s : ℕ) : rhwQSPBridgeTarget d s=s+(2*d+1).size := rfl
example (ψ χ : ℕ → ℝ) (d : ℕ) (x δ : ℝ) (hx : 0≤x) (hx1 : x≤1) (hδ : 0≤δ)
    (he : ∀ k≤d,|ψ k-χ k|≤δ) :
    ‖rhwQSPBridgeOperator ψ x d-rhwQSPBridgeOperator χ x d‖≤((2*d+1:ℕ):ℝ)*δ :=
  Qatlib.Papers.InfiniteQSP26.MainResults.rhw_qsp_bridge_qsp_difference ψ χ d x δ hx hx1 hδ he

end Qatlib.Tests.QSPRHWQSPBridgeRegression
