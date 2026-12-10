module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCertificate
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticFilter
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialCertificate
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # Finite rational certificate parameters produce the exact original-query target -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The rational scale is relative to the already proved same-domain sharp norm. -/
theorem rational_binomial_scale_eq (d z τ : ℚ) :
    (rationalBinomialScale d z τ : ℝ) =
      (1+(τ : ℝ))*quadraticBinomialScale (d : ℂ) (z : ℂ) := by
  simp [rationalBinomialScale, rationalBinomialNorm, quadraticBinomialScale]

/-- G48: no supplied H/V certificate and no approximation of the target polynomial. -/
theorem rational_binomial_filter : ∀ (d z τ : ℚ), 0 < τ → 0 < rationalBinomialNorm d z →
  (rationalBinomialScale d z τ : ℝ) =
    (1 + (τ : ℝ)) * quadraticBinomialScale (d : ℂ) (z : ℂ) ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := rationalBinomialWord (S := S) d z τ D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (rationalBinomialScale d z τ : ℂ)⁻¹ • reenteredQuadraticTarget (d : ℂ) (z : ℂ) A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  intro d z τ hτ hB
  have hc := of_decide_eq_true (rational_binomial_certificate d z τ hτ hB).1
  let β := rationalBinomialScale d z τ
  let t := rationalBinomialAmplitude d z τ
  let u := rationalBinomialInternal d z τ
  change 0 < β ∧ 0 ≤ t ∧ |u| ≤ 1 ∧ t^2 + |d/β| ≤ 1 ∧ 2*t^2*u = z/β at hc
  obtain ⟨_,ht,hu,hd,he⟩ := hc
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hu' : ‖(u : ℂ)‖ ≤ 1 := by rw [Complex.norm_ratCast]; exact_mod_cast hu
  have hd' : (t : ℝ)^2 + ‖((d/β : ℚ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_ratCast]
    exact_mod_cast hd
  have he' : 2*((t : ℝ) : ℂ)^2*(u : ℂ) = ((z/β : ℚ) : ℂ) := by exact_mod_cast he
  obtain ⟨D,P,h⟩ := reentered_quadratic_filter (t : ℝ) ((d/β : ℚ) : ℂ) (u : ℂ) ht' hu' hd'
  refine ⟨rational_binomial_scale_eq d z τ,D,P,?_⟩
  intro S _ _ A U hU hspec
  have htarget : reenteredQuadraticTarget ((d/β : ℚ) : ℂ)
      (2*((t : ℝ) : ℂ)^2*(u : ℂ)) A =
      (β : ℂ)⁻¹ • reenteredQuadraticTarget (d : ℂ) (z : ℂ) A := by
    rw [he']
    push_cast
    exact reentered_target_div (d : ℂ) (z : ℂ) (β : ℂ) A
  have hs := h S A U hU hspec
  dsimp only at hs ⊢
  simpa only [htarget, rationalBinomialWord, β, t, u] using hs

end QuantumAlgorithmResearch.MultivarNorm
