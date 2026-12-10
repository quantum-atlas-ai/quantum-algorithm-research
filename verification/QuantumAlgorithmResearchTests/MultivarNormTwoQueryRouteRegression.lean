import QuantumAlgorithmResearch.MultivarNorm.TwoQueryRoute
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! Full G142 type and a nonunitary, phase-sensitive numerical routing consumer. -/
namespace Tests.MultivarNormTwoQueryRoute
open Matrix
open QuantumAlgorithmResearch.MultivarNorm
open scoped Kronecker Matrix.Norms.L2Operator

example : ∀ (X I O : Type) [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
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
      (oneQuerySignalFrame L) (oneQuerySignalFrame R) := two_query_route

example : ∃ D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
    D ∈ unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (U : Matrix (Fin 2 × S) (Fin 2 × S) ℂ),
    U ∈ unitaryGroup (Fin 2 × S) ℂ →
    adjointQueryCount (twoQueryRouteWord (S := S) D) = 2 ∧
    ProjectedUnitaryEncoding ((Complex.I / 2) • (U * U))
      (evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D))
      (oneQuerySignalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (oneQuerySignalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hM : ‖(Complex.I / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
    norm_num [norm_smul, norm_div]
  have hI : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
  obtain ⟨D,hD,_,h⟩ := two_query_route (Fin 2) (Fin 2) (Fin 2)
    ((Complex.I / 2) • 1) 1 1 hM hI hI
  refine ⟨D,hD,?_⟩
  intro S _ _ U hU
  have hc := h S U hU
  refine ⟨hc.2.2.1,?_⟩
  simpa [Matrix.kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one,
    Matrix.mul_smul, Matrix.smul_mul] using hc.2.2.2.2

#print axioms two_query_route
#print axioms two_query_route_corner
#print axioms two_query_raw_clean_row
end Tests.MultivarNormTwoQueryRoute
