module

public import QuantumAlgorithmResearch.MultivarNorm.OneQueryMacro
public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignal
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacro
public import Lean.Elab.Tactic.Omega

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! # A completion-uniform constructed macro and its paid feedback consumer

The numerical gate choices precede all signal dimensions and all raw oracles.
The subsequent feedback word inlines this concrete two-gate macro, charging
every forward and adjoint original query.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {X R M Z : Type} [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
  [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] [Fintype Z] in
private theorem numerical_signal_isometry {S : Type} [Fintype S] [DecidableEq S]
    {A : Matrix X Z ℂ} (hA : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (A ⊗ₖ (1 : Matrix S S ℂ)) := by
  change (A ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (A ⊗ₖ (1 : Matrix S S ℂ)) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    show Aᴴ * A = 1 from hA, Matrix.one_kronecker_one]

omit [Fintype Z] in
/-- A designated identity corner of the raw unitary determines its entire
saved-column transport, with no assumptions on the other completion blocks. -/
theorem one_query_signal_identity_transport {S : Type} [Fintype S] [DecidableEq S]
    (U : Matrix (X × S) (X × S) ℂ) (Sin Sout : Matrix X Z ℂ)
    (hU : U ∈ Matrix.unitaryGroup (X × S) ℂ)
    (hSin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin) (hSout : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout)
    (hcorner : (Sout ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (Sin ⊗ₖ (1 : Matrix S S ℂ)) = 1) :
    U * (Sin ⊗ₖ (1 : Matrix S S ℂ)) = Sout ⊗ₖ (1 : Matrix S S ℂ) :=
  one_query_saturated_frames U _ _ hU
    (numerical_signal_isometry hSin) (numerical_signal_isometry hSout) hcorner

/-- Actual known numerical gates serve all matrix sizes and all completions. -/
theorem one_query_signal_macro (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X Z ℂ) (K : Matrix R M ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) (hRin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hSc : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc) (hSin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin) (hSout : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout)
    (hJSc : Jᴴ * Sc = 0) (hRinSin : Rinᴴ * Sin = 0)
    (hFSout : Fᴴ * Sout = 0) (hK : ‖K‖ ≤ 1) :
    ∃ P D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      ∀ (S : Type) [Fintype S] [DecidableEq S]
        (U : Matrix (X × S) (X × S) ℂ),
        U ∈ Matrix.unitaryGroup (X × S) ℂ →
        U * (Sin ⊗ₖ (1 : Matrix S S ℂ)) = Sout ⊗ₖ (1 : Matrix S S ℂ) →
        WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) ∧
        adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
        adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
        ProjectedUnitaryEncoding
          ((K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)))
          (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
          (oneQuerySignalFrame J) (oneQuerySignalFrame J) ∧
        evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) *
          oneQuerySignalFrame Sc = oneQuerySignalFrame Sc := by
  obtain ⟨_, _, P, D, hP, hD, _, _, hPJ, hPS, hDS, hrow, _⟩ :=
    one_query_macro J Rin F Sc Sin Sout K hJ hRin hF hSc hSin hSout
      hJSc hRinSin hFSout hK
  refine ⟨P, D, ?_⟩
  intro S _ _ U hU hUS
  exact one_query_signal J Rin F Sc Sin Sout K P D hJ hP hD hPJ hPS hDS hrow U hU hUS

/-- The raw access model need supply only its designated identity block.
Unitary saturation supplies the full saved law for the constructed macro. -/
theorem one_query_signal_macro_identity (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X Z ℂ) (K : Matrix R M ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) (hRin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hSc : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc) (hSin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin) (hSout : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout)
    (hJSc : Jᴴ * Sc = 0) (hRinSin : Rinᴴ * Sin = 0)
    (hFSout : Fᴴ * Sout = 0) (hK : ‖K‖ ≤ 1) :
    ∃ P D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      ∀ (S : Type) [Fintype S] [DecidableEq S]
        (U : Matrix (X × S) (X × S) ℂ),
        U ∈ Matrix.unitaryGroup (X × S) ℂ →
        (Sout ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
          (Sin ⊗ₖ (1 : Matrix S S ℂ)) = 1 →
        WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) ∧
        adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
        adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
        ProjectedUnitaryEncoding
          ((K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)))
          (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
          (oneQuerySignalFrame J) (oneQuerySignalFrame J) ∧
        evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) *
          oneQuerySignalFrame Sc = oneQuerySignalFrame Sc := by
  obtain ⟨P, D, h⟩ := one_query_signal_macro J Rin F Sc Sin Sout K
    hJ hRin hF hSc hSin hSout hJSc hRinSin hFSout hK
  refine ⟨P, D, ?_⟩
  intro S _ _ U hU hcorner
  exact h S U hU (one_query_signal_identity_transport U Sin Sout hU hSin hSout hcorner)

/-- Inlining the actual two-numerical-gate macro gives 2L+1 original queries
and 7L+2 fixed macros. This count does not claim an elementary gate synthesis. -/
theorem one_query_signal_feedback_cost {S : Type} [Fintype S] [DecidableEq S]
    (U : Matrix (X × S) (X × S) ℂ) (P D : Matrix (X ⊕ X) (X ⊕ X) ℂ)
    (ps : List (FeedbackPort ((X ⊕ X) × S)))
    (hU : U ∈ Matrix.unitaryGroup (X × S) ℂ)
    (hw : WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P))
    (hps : OrderedFeedbackPorts
      (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P)) ps) :
    evaluate (oneQuerySignalRaw U)
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        evaluate (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
          (feedbackCircuit ps) ∧
    WellFormedAdjointCircuit
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) ∧
    adjointQueryCount
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        2 * ps.length + 1 ∧
    adjointGateCount
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        7 * ps.length + 2 := by
  have hq : adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 := rfl
  obtain ⟨hl, hq', hg, he⟩ := feedback_expanded_layers
    (oneQuerySignalRaw U) (oneQuerySignalWord D P) ps (oneQuerySignalRaw_unitary hU)
      hw hq hps
  refine ⟨he, hl, hq', ?_⟩
  have hgate : adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 := rfl
  rw [hgate] at hg
  omega

end QuantumAlgorithmResearch.MultivarNorm
