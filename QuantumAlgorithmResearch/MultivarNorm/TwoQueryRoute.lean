module

public import QuantumAlgorithmResearch.MultivarNorm.TwoQueryRouteData
public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignal
public import Qatlib.Concepts.QueryComplexity.NormObstruction.Lemma33FactorizationToAlgorithmQuan
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.PureStateMath.Tensor
public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Known contractions between two unconditional raw queries

The routing gate is chosen before the signal space and arbitrary raw oracle.
One spectator bit is sufficient because the second query preserves it.
This supplies the numerical routing stage of the mixed sharp construction.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix Qatlib
open scoped Kronecker Matrix.Norms.L2Operator

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
theorem two_query_raw_adjoint (U : Matrix (X × S) (X × S) ℂ) :
    (oneQuerySignalRaw U)ᴴ = oneQuerySignalRaw Uᴴ := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases i <;> cases j <;>
    simp [oneQuerySignalRaw, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      oneQueryCopy, Matrix.conjTranspose_apply]

/-- The clean output row intertwines the query as well as the clean input column. -/
theorem two_query_raw_clean_row (U : Matrix (X × S) (X × S) ℂ) :
    (oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ))ᴴ * oneQuerySignalRaw U =
      U * (oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ))ᴴ := by
  have h := congrArg Matrix.conjTranspose (oneQuerySignalRaw_clean Uᴴ)
  simpa only [Matrix.conjTranspose_mul, two_query_raw_adjoint,
    Matrix.conjTranspose_conjTranspose] using h

/-- Every numerical contraction has a single-bit unitary routing gate. -/
theorem two_query_route_dilation (M : Matrix X X ℂ) (hM : ‖M‖ ≤ 1) :
    ∃ D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      D ∈ unitaryGroup (X ⊕ X) ℂ ∧
      (oneQueryClean (1 : Matrix X X ℂ))ᴴ * D *
        oneQueryClean (1 : Matrix X X ℂ) = M := by
  obtain ⟨D,T,hD,hact⟩ :=
    Qatlib.Concepts.QueryComplexity.NormObstruction.contraction_unitary_dilation M hM
  have hd : D * oneQueryClean (1 : Matrix X X ℂ) = Matrix.fromRows M T := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simpa only [← Matrix.mulVec_mulVec, oneQueryClean, Matrix.fromRows_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec] using hact v
  refine ⟨D,hD,?_⟩
  rw [Matrix.mul_assoc, hd]
  simp [oneQueryClean, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

/-- The full selected block is U(M tensor I)U, including all raw failure directions. -/
theorem two_query_route_corner (M : Matrix X X ℂ)
    (D : Matrix (X ⊕ X) (X ⊕ X) ℂ)
    (hD : (oneQueryClean (1 : Matrix X X ℂ))ᴴ * D *
      oneQueryClean (1 : Matrix X X ℂ) = M)
    (U : Matrix (X × S) (X × S) ℂ) :
    compress (oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ))
      (evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D))
      (oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ)) =
      U * (M ⊗ₖ (1 : Matrix S S ℂ)) * U := by
  let E := oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ)
  have hc : Eᴴ * (D ⊗ₖ (1 : Matrix S S ℂ)) * E =
      M ⊗ₖ (1 : Matrix S S ℂ) := by
    simp only [E, oneQuerySignalFrame, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hD]
  change Eᴴ * evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D) * E = _
  simp only [twoQueryRouteWord, evaluate, instructionMatrix, Matrix.mul_one]
  calc
    _ = (Eᴴ * oneQuerySignalRaw U) * (D ⊗ₖ (1 : Matrix S S ℂ)) *
        (oneQuerySignalRaw U * E) := by simp only [Matrix.mul_assoc]
    _ = (U * Eᴴ) * (D ⊗ₖ (1 : Matrix S S ℂ)) * (E * U) := by
      rw [two_query_raw_clean_row, oneQuerySignalRaw_clean]
    _ = U * (Eᴴ * (D ⊗ₖ (1 : Matrix S S ℂ)) * E) * U := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc]

/-- G142: known routing, exact raw semantics, and the actual two-query word. -/
theorem two_query_route : ∀ (X I O : Type) [Fintype X] [DecidableEq X]
    [_unusedFintypeI : Fintype I] [DecidableEq I] [_unusedFintypeO : Fintype O] [DecidableEq O]
    (M : Matrix X X ℂ) (L : Matrix X O ℂ) (R : Matrix X I ℂ),
  ‖M‖ ≤ 1 → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R →
  ∃ D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
    D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧
    Fintype.card (X ⊕ X) = 2 * Fintype.card X ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (U : Matrix (X × S) (X × S) ℂ),
    U ∈ Matrix.unitaryGroup (X × S) ℂ →
    WellFormedAdjointCircuit (twoQueryRouteWord (S := S) D) ∧
    ForwardOnly (twoQueryRouteWord (S := S) D) ∧
    adjointQueryCount (twoQueryRouteWord (S := S) D) = 2 ∧
    adjointGateCount (twoQueryRouteWord (S := S) D) = 1 ∧
    ProjectedUnitaryEncoding
      ((L.kronecker (1 : Matrix S S ℂ))ᴴ * U *
        M.kronecker (1 : Matrix S S ℂ) * U * R.kronecker (1 : Matrix S S ℂ))
      (evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D))
      (oneQuerySignalFrame L) (oneQuerySignalFrame R) := by
  intro X I O _ _ _ _ _ _ M L R hM hL hR
  obtain ⟨D,hD,hd⟩ := two_query_route_dilation M hM
  refine ⟨D,hD,by simp [two_mul],?_⟩
  intro S _ _ U hU
  have hw : WellFormedAdjointCircuit (twoQueryRouteWord (S := S) D) := by
    simpa only [twoQueryRouteWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil,
      and_true, TensorGate] using tensorGate_unitary hD (unitaryGroup S ℂ).one_mem
  refine ⟨hw,by simp [twoQueryRouteWord, ForwardOnly],
    by simp [twoQueryRouteWord, adjointQueryCount],
    by simp [twoQueryRouteWord, adjointGateCount],
    ⟨hw.evaluate_unitary (oneQuerySignalRaw_unitary hU),
      oneQuerySignalFrame_isometry hL, oneQuerySignalFrame_isometry hR,?_⟩⟩
  rw [compress, oneQuerySignalFrame_factor L, oneQuerySignalFrame_factor R,
    Matrix.conjTranspose_mul]
  have hc := two_query_route_corner M D hd U
  unfold compress at hc
  calc
    _ = (L ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
        ((oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ))ᴴ *
          evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D) *
          oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ)) *
        (R ⊗ₖ (1 : Matrix S S ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]; rfl

end QuantumAlgorithmResearch.MultivarNorm
