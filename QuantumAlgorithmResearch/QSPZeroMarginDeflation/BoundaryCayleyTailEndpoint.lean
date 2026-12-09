import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailEnvelope
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual source-program metadata and signed original-input residual transport.
Only boundary roots are promised exact; a strict outer root may move. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

/-- Successful execution exposes its very own packet and actual build. -/
theorem boundary_cayley_tail_run_success (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyTailResult) (hr : boundaryCayleyTailRun p s = some r) :
    ∃ a : BoundaryCayleyTailPacket, boundaryCayleyTailRecognize p = some a ∧
      r = boundaryCayleyTailBuild a s := by
  unfold boundaryCayleyTailRun at hr
  cases h : boundaryCayleyTailRecognize p with
  | none => simp only [h] at hr; cases hr
  | some a =>
    simp only [h] at hr
    exact ⟨a,rfl,(Option.some.inj hr).symm⟩

/-- Pointwise modulus control, not a constant-scalar polynomial identity,
transports the original exact complement to a one-sided finite residual. -/
theorem boundary_cayley_tail_point_residual (P Q W : Polynomial ℂ) (s : ℕ) (z : ℂ)
    (hm : 0 ≤ 1-2*boundaryCayleyTailSlack s)
    (hPQ : ‖P.eval z‖^2+‖Q.eval z‖^2 = 1)
    (hl : (1-2*boundaryCayleyTailSlack s)*‖Q.eval z‖ ≤ ‖W.eval z‖)
    (hu : ‖W.eval z‖ ≤ ‖Q.eval z‖) :
    0 ≤ 1-‖P.eval z‖^2-‖W.eval z‖^2 ∧ circleResidual P W z ≤ 1/(2:ℝ)^s := by
  have he : 0 ≤ boundaryCayleyTailSlack s := by unfold boundaryCayleyTailSlack; positivity
  have hql := pow_le_pow_left₀ (mul_nonneg hm (norm_nonneg (Q.eval z))) hl 2
  rw [mul_pow] at hql
  have hqu := pow_le_pow_left₀ (norm_nonneg (W.eval z)) hu 2
  have hq1 : ‖Q.eval z‖^2 ≤ 1 := by nlinarith only [hPQ, sq_nonneg ‖P.eval z‖]
  have hd : 0 ≤ 1-‖P.eval z‖^2-‖W.eval z‖^2 := by linarith only [hPQ,hqu]
  have hb : 1-‖P.eval z‖^2-‖W.eval z‖^2 ≤ 4*boundaryCayleyTailSlack s := by
    calc
      _ = ‖Q.eval z‖^2-‖W.eval z‖^2 := by linarith only [hPQ]
      _ ≤ ‖Q.eval z‖^2-(1-2*boundaryCayleyTailSlack s)^2*‖Q.eval z‖^2 := by
        linarith only [hql]
      _ = (1-(1-2*boundaryCayleyTailSlack s)^2)*‖Q.eval z‖^2 := by ring
      _ ≤ (4*boundaryCayleyTailSlack s)*‖Q.eval z‖^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖Q.eval z‖)
        nlinarith only [sq_nonneg (boundaryCayleyTailSlack s)]
      _ ≤ 4*boundaryCayleyTailSlack s := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 4*boundaryCayleyTailSlack s)
  refine ⟨hd, ?_⟩
  unfold circleResidual
  rw [abs_of_nonpos (by linarith only [hd])]
  linarith only [hb, boundary_cayley_tail_slack_budget s]

/-- Complete local tail G7. Only source p and target s execute; every scalar,
strictness and error premise is discharged from that actual execution. -/
theorem boundary_cayley_tail_finite_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyTailResult),
      boundaryCayleyTailRun p s = some r →
        boundaryCayleyTailRecognize p = some r.packet ∧
        r = boundaryCayleyTailBuild r.packet s ∧
        0 < r.alphaRoot.word ∧
        r.output.precision = r.alphaRoot.precision+(s+6) ∧
        (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
        ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
        0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
        (∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0) ∧
        (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
        (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
          (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) =
            S.roots.filter (fun z => ‖z‖ = 1)) ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
            ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 ∧
          circleResidual (boundaryCayleyInputPolynomial p)
            (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) ∧
        (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 ∧
        circleResidual (boundaryCayleyInputPolynomial p)
          (boundaryCayleyArrayPolynomial r.output) 1 = 0 := by
  intro p s r hrun
  obtain ⟨a,hrec,rfl⟩ := boundary_cayley_tail_run_success p s r hrun
  have hv := (boundary_cayley_tail_recognize_certificate p a hrec).2.2.2.2.1
  have hword := (boundary_cayley_tail_sqrt_certificate a s hv).2.2.2.1
  obtain ⟨hprec,hdecode,_,hdeg,him,hpos,hopen,hroots,henv⟩ :=
    boundary_cayley_tail_envelope_certificate a s hv
  obtain ⟨hcanon,hunique⟩ := boundary_cayley_tail_source_certificate p a hrec
  have hQroots : (boundaryCayleyTailComplement a).roots.filter (fun z => ‖z‖ = 1) = {1} := by
    exact boundary_cayley_tail_pole_boundary_roots (boundaryCayleyStrictTail a)
      (boundary_cayley_tail_strict_nonzero a hv)
  have hzero : (boundaryCayleyArrayPolynomial (boundaryCayleyTailBuild a s).output).eval 1 = 0 := by
    rw [hdecode]
    simp
  have hPone : ‖(boundaryCayleyInputPolynomial p).eval 1‖^2 = 1 := by
    have he := hcanon.2.1 1 (by simp)
    simpa [boundaryCayleyTailComplement] using he
  refine ⟨hrec,rfl,hword,hprec,hdeg,him,hpos,hopen,hroots,?_,?_,hzero,?_⟩
  · intro S hS
    rw [hunique S hS]
    exact hroots.trans hQroots.symm
  · intro z hz
    have hm : 0 ≤ 1-2*boundaryCayleyTailSlack s := by
      linarith only [(boundary_cayley_tail_slack_bounds s).2]
    exact boundary_cayley_tail_point_residual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyTailComplement a)
      (boundaryCayleyArrayPolynomial (boundaryCayleyTailBuild a s).output) s z hm
      (hcanon.2.1 z hz) (henv z hz.le).1 (henv z hz.le).2
  · simp [circleResidual,hzero,hPone]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
