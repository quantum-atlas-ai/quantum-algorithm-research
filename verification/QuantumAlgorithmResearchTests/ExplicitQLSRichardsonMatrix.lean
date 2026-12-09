module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.RichardsonMatrixPromise
import Mathlib.Tactic.NormNum

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The deterministic exact decoder exercises both matrix operations and the
guard for an arbitrary matrix satisfying the Euclidean promise.
-/

@[expose] public section

open scoped Classical
open ExplicitQLS

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.ExplicitQLSRichardsonMatrix

/-- With exact multiplication, the matrix promise suffices to apply the
same-history joint success theorem at the uniform radius and error budgets. -/
theorem exactMultiplicationConsumer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (rhs rhsApprox : EuclideanSpace ℝ (Fin n)) (rounds : ℕ) {c η R ε : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η)
    (hupper : ∀ v, ‖RichardsonMatrixPromise.euclideanOp A v‖ ≤ ‖v‖)
    (hlower : ∀ v, c * ‖v‖ ≤ ‖RichardsonMatrixPromise.euclideanOp A v‖)
    (hrhs : ‖rhs‖ = 1) (hround : ‖rhsApprox - rhs‖ ≤ η)
    (hR : 1 + 2 / c + 3 * η / c ^ 2 + 2 * η ≤ R)
    (herr : (1 - c ^ 2) ^ rounds + 3 * η / c ^ 2 ≤ ε) :
    ∃ target, RichardsonMatrixPromise.euclideanOp A target = rhs ∧
      let next := fun k h (_ : Fin 1) =>
        let direct := RichardsonMatrixPromise.euclideanOp A (GuardedProcess.iterate rhsApprox h k)
        let adjoint := RichardsonMatrixPromise.euclideanOp A.transpose (rhsApprox - direct)
        Function.update h k (direct, adjoint)
      let event := fun h => if ∃ result, GuardedProcess.guarded R rhsApprox h rounds = some result ∧
        ‖result - target‖ ≤ ε * ‖target‖ then (1 : ℝ) else 0
      AdaptiveReadout.mass (fun _ _ (_ : Fin 1) => 1) next event rounds 0 (fun _ => (0, 0)) ∈
        Set.Icc (2 / 3 : ℝ) 1 := by
  obtain ⟨target, ht⟩ := RichardsonMatrixPromise.matrix_solution_exists A hc hlower rhs
  refine ⟨target, ht, ?_⟩
  let act := RichardsonMatrixPromise.euclideanOp A
  let adj := RichardsonMatrixPromise.euclideanOp A.transpose
  let decode := fun k h (_ : Fin 1) =>
    let direct := act (GuardedProcess.iterate rhsApprox h k)
    (direct, adj (rhsApprox - direct))
  have hgood : ∀ k h o, GuardedProcess.Accurate act.toLinearMap.toAddMonoidHom
      adj.toLinearMap.toAddMonoidHom rhsApprox η h k (decode k h o) := by
    intro k h o
    change ‖act (GuardedProcess.iterate rhsApprox h k) -
      act (GuardedProcess.iterate rhsApprox h k)‖ ≤ η ∧
      ‖adj (rhsApprox - act (GuardedProcess.iterate rhsApprox h k)) -
        adj (rhsApprox - act (GuardedProcess.iterate rhsApprox h k))‖ ≤ η
    simp [hη]
  exact RichardsonMatrixPromise.matrix_guarded_joint_accuracy A rhs rhsApprox target ht hupper
    (fun _ _ (_ : Fin 1) => 1) decode rounds (δ := 0) hc hc1 hlower hη hrhs hround
    zero_le_one (by norm_num) hR herr (fun _ _ _ => zero_le_one) (by intros; simp)
    (fun k h _ => by
      rw [sub_zero, Fin.sum_univ_one]
      split
      · exact le_rfl
      · rename_i hbad
        exact (hbad (hgood k h 0)).elim)

#print axioms RichardsonMatrixPromise.euclideanOp
#print axioms RichardsonMatrixPromise.euclideanOp_mulVec
#print axioms RichardsonMatrixPromise.euclideanOp_transpose
#print axioms RichardsonMatrixPromise.adjoint_contractive
#print axioms RichardsonMatrixPromise.normal_contraction
#print axioms RichardsonMatrixPromise.matrix_guard_contract
#print axioms RichardsonMatrixPromise.matrix_solution_exists
#print axioms RichardsonMatrixPromise.matrix_guarded_joint_accuracy
#print axioms exactMultiplicationConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSRichardsonMatrix
