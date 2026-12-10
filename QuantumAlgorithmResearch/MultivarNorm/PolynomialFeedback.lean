module

public import QuantumAlgorithmResearch.MultivarNorm.ResponsePorts
public import QuantumAlgorithmResearch.MultivarNorm.SupportedResponse
public import QuantumAlgorithmResearch.MultivarNorm.ReachableFeedback

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Coefficient-defined feedback implements the entire NC polynomial

The actual source blocks of a complete unitary macro, together with its finite
polynomial response, determine the external corner of the emitted word. All
failure rows and columns remain unrestricted.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

variable {X J Aux : Type} [Fintype X] [DecidableEq X] [Fintype J]
  [Fintype Aux] [DecidableEq Aux]

/-- G28: genuine coefficient-defined ports close the full polynomial response. -/
theorem polynomial_feedback (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (C : J → X → ℂ)
    (d : ℂ) (q : NCPoly J) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (htruncate : ∀ w, D ≤ w.length → H w = 0)
    (hqnil : q [] = d) (hq : ∀ j w, q (j :: w) = ∑ x, C j x * H w x)
    (hJst : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst) (hJsave : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave) (hcross : Jstᴴ * Jsave = 0)
    (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (W : Matrix (Aux × S) (Aux × S) ℂ) (E : Matrix (Aux × S) S ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Aux × S) ℂ) (hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E)
    (horth : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * E = 0)
    (hfix : W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ))
    (hT : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncTransition T A)
    (hB : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W * E = ncInjection H)
    (hC : Eᴴ * W * Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncCollection C A)
    (hd : compress E W E = d • (1 : Matrix S S ℂ)) :
    let ps := responseFeedbackPorts S Jst Jsave H D
    ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate W (feedbackCircuit ps)) E E ∧
    WellFormedAdjointCircuit (feedbackCircuit ps) ∧
    adjointQueryCount (feedbackCircuit ps) = 2 * D + 1 ∧
    adjointGateCount (feedbackCircuit ps) = 3 * D := by
  let ps := responseFeedbackPorts S Jst Jsave H D
  let F := Matrix.kronecker Jst (1 : Matrix S S ℂ)
  let P := responseGradeProjector H D
  let PS := Matrix.kronecker P (1 : Matrix S S ℂ)
  obtain ⟨hP, hrange, hports⟩ :=
    response_feedback_ports T H D Jst Jsave hrec htruncate hJst hJsave hcross
  obtain ⟨hps, hlen, _hrank, hN, _hswap⟩ := hports S A W hW hfix hT
  have hlen₀ : ps.length = D := hlen
  obtain ⟨_, _, hs⟩ := response_supported T H D hrec hP hrange
  obtain ⟨hPP, hPB, hPT⟩ := hs S A
  have hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F := by
    change (Jst ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (Jst ⊗ₖ (1 : Matrix S S ℂ)) = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      show Jstᴴ * Jst = 1 from hJst, Matrix.one_kronecker_one]
  have hN' : feedbackActiveProjector ps = F * PS * Fᴴ := by
    rw [hN]
    simp only [F, PS, P, Matrix.kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hEF : Eᴴ * F = 0 := by
    have h := congrArg Matrix.conjTranspose horth
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using h
  have hBF : PS * (Fᴴ * W * E) = Fᴴ * W * E := by rw [hB]; exact hPB
  have hTF : PS * (Fᴴ * W * F) * PS = (Fᴴ * W * F) * PS := by rw [hT]; exact hPT
  have hc := feedback_reachable_corner W ps F E E PS hW hps hF hEF horth hN' hPP hBF hTF
  have hqblock : compress E (evaluate W (feedbackCircuit ps)) E = ncPolyEval A q := by
    rw [hc, hlen, hd, hC, hT, hB]
    exact nc_response_evaluation T H C d q D hrec htruncate hqnil hq A
  have hl := feedback_layers W ps hW hps
  refine ⟨⟨hl.1.evaluate_unitary hW, hE, hE, hqblock⟩,
    hl.1, ?_, ?_⟩
  · simpa only [hlen₀] using hl.2.1
  · simpa only [hlen₀] using hl.2.2.1

end QuantumAlgorithmResearch.MultivarNorm
