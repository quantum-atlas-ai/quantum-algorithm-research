import QuantumAlgorithmResearch.MultivarNorm.QuadraticTwoQuery
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! Complete frozen G143 type, complex phase, branch equality, and actual oracle consumer. -/
namespace Tests.MultivarNormTwoQuery
open Matrix QuantumAlgorithmResearch.MultivarNorm

open scoped Kronecker Matrix.Norms.L2Operator

example : ∀ (lam mu : ℂ), 0 < quadraticMixedBound lam mu →
    ∃ D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ,
    D ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    P ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    Fintype.card (QuadraticAux ⊕ QuadraticAux)=16 ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (A : Bool → Matrix S S ℂ)
      (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
    U ∈ unitaryGroup (QuadraticAux × S) ℂ →
    (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A →
    WellFormedAdjointCircuit (quadraticTwoQueryWord (S := S) D P) ∧
    ForwardOnly (quadraticTwoQueryWord (S := S) D P) ∧
    adjointQueryCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    adjointGateCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    ProjectedUnitaryEncoding
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((quadraticMixedBound lam mu : ℂ)⁻¹ •
        (lam • (A false * A true)+mu • (A true * A false))))
      (evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P))
      (oneQuerySignalFrame (quadraticRouteInput 1 0)) (oneQuerySignalFrame (quadraticRouteInput 1 0)) := quadratic_two_query_circuit

example : ∃ D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (A : Bool → Matrix S S ℂ) (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
    U ∈ unitaryGroup (QuadraticAux × S) ℂ →
    (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A →
    adjointQueryCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    adjointGateCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    ProjectedUnitaryEncoding
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((2*Complex.I) • (A true * A false)))
      (evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P))
      (oneQuerySignalFrame (quadraticRouteInput 1 0))
      (oneQuerySignalFrame (quadraticRouteInput 1 0)) := by
  have hF : 0 < quadraticMixedBound 0 Complex.I := by norm_num [quadraticMixedBound]
  obtain ⟨D,P,_,_,_,h⟩ := quadratic_two_query_circuit 0 Complex.I hF
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hspec
  have hc := h S A U hU hspec
  refine ⟨hc.2.2.1,hc.2.2.2.1,?_⟩
  have he := hc.2.2.2.2
  norm_num [quadraticMixedBound, smul_smul] at he
  exact he

example : (quadraticRouteParameters 1 (2*Complex.I)).a=0 ∧
    (quadraticRouteParameters 1 (2*Complex.I)).b=1 ∧
    (quadraticRouteParameters 1 (2*Complex.I)).c=1 ∧
    (quadraticRouteParameters 1 (2*Complex.I)).d=0 := by
  have h4 : Real.sqrt 4=2 := by
    rw [show (4 : ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [quadraticRouteParameters, norm_mul, h4]


/-- The target is a nonzero physical projection on an actual original completion. -/
example : ∃ (D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ)
    (U : Matrix (QuadraticAux × Fin 3) (QuadraticAux × Fin 3) ℂ),
    U ∈ unitaryGroup (QuadraticAux × Fin 3) ℂ ∧
    ProjectedUnitaryEncoding
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (!![1,0,0; 0,0,0; 0,0,0] : Matrix (Fin 3) (Fin 3) ℂ))
      (evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P))
      (oneQuerySignalFrame (quadraticRouteInput 1 0))
      (oneQuerySignalFrame (quadraticRouteInput 1 0)) := by
  have hF : 0 < quadraticMixedBound 0 Complex.I := by norm_num [quadraticMixedBound]
  obtain ⟨D,P,_,_,_,h⟩ := quadratic_two_query_circuit 0 Complex.I hF
  obtain ⟨_,⟨U,hU,hspec⟩,_⟩ := quadratic_weighted_physical 0 Complex.I
  have he := (h (Fin 3) (quadraticWeightedTuple 0 Complex.I) U hU hspec).2.2.2.2
  refine ⟨D,P,U,hU,?_⟩
  have htarget : (quadraticMixedBound 0 Complex.I : ℂ)⁻¹ •
      ((0 : ℂ) • (quadraticWeightedTuple 0 Complex.I false * quadraticWeightedTuple 0 Complex.I true) +
      Complex.I • (quadraticWeightedTuple 0 Complex.I true * quadraticWeightedTuple 0 Complex.I false)) =
      (!![1,0,0; 0,0,0; 0,0,0] : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quadraticMixedBound, quadraticWeightedTuple, quadraticUnitPhase,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]
    calc
      -(2 * (Complex.I * (1 / 2 * Complex.I))) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp
  rw [htarget] at he
  exact he

#print axioms quadratic_two_query_filter
#print axioms quadratic_two_query_circuit
#print axioms quadratic_route_raw_exact
#print axioms quadratic_route_parameters_valid
end Tests.MultivarNormTwoQuery
