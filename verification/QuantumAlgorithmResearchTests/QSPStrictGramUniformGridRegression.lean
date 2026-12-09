import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGridResidual
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictGramUniformGridRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

-- Independent full literal G484.
example : ∀ d u t : ℕ,
  let k := strictGramUniformGrid d u t
  1 ≤ k ∧ 2 * d < 2 ^ k ∧
  2 ^ k ≤ 1048576 * (d + 1) * (4 * (d + 1).size + u + t + 7) * 2 ^ ((u + 2) / 2) :=
  strict_gram_uniform_grid_size
#print axioms strict_gram_uniform_grid_size

-- Independent full literal G485.
example : ∀ (d u : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    (∀ t : ℕ, (strictGramUniformOutput p u t).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(strictGramUniformOutput p u t).eval z - Q.eval z‖ ≤ 1 / (2 : ℝ) ^ (t + 2))) :=
  strict_gram_uniform_grid_common_factor
#print axioms strict_gram_uniform_grid_common_factor

-- Independent full literal G486.
example : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let k := strictGramUniformGrid d u t
  let out := strictGramUniformOutput p u t
  2 ^ k ≤ 1048576 * (d + 1) * (4 * (d + 1).size + u + t + 7) * 2 ^ ((u + 2) / 2) ∧
  out.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual (generalFloorInput p) out z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput p) out z)ᴴ * circleCompletion (generalFloorInput p) out z - 1‖ ≤
      1 / (2 : ℝ) ^ t) :=
  strict_gram_uniform_grid_residual
#print axioms strict_gram_uniform_grid_residual

example : strictGramUniformGrid 17 10 15 = 35 := by decide
example : strictGramUniformGrid 0 0 0 = 24 := by decide
example {d : ℕ} (p : Fin (d+1) → ℂ) (u t : ℕ) :
    strictGramUniformOutput p u t = strictGramDyadicOutput p u (t+(d+1).size+2) := rfl
private noncomputable def quarterPair : Fin 2 → ℂ := fun _ => 1/4
private theorem quarter_eval (z : ℂ) : (generalFloorInput quarterPair).eval z = (1+z)/4 := by
  rw [generalFloorInput,laurentCoefficientPolynomial_eval]
  simp [quarterPair,Fin.sum_univ_succ]
  ring
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput quarterPair).eval z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_eval,norm_div]
  have h:=norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at h
  norm_num
  linarith
-- The witness precedes all precision levels for a nonconstant, valid input.
example : ∃ Q : Polynomial ℂ, ∀ t : ℕ, ∀ z : ℂ, ‖z‖=1 →
    ‖(strictGramUniformOutput quarterPair 1 t).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2) := by
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_gram_uniform_grid_common_factor 1 1 quarterPair (by decide) quarter_promise
  exact ⟨Q,fun t => (hall t).2⟩
-- Two independently requested precision levels are compared to the SAME Q.
example (t s : ℕ) : ∃ Q : Polynomial ℂ,
    (∀ z : ℂ, ‖z‖=1 → ‖(strictGramUniformOutput quarterPair 1 t).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2)) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(strictGramUniformOutput quarterPair 1 s).eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(s+2)) := by
  obtain ⟨Q,_,_,_,_,_,hall⟩ := strict_gram_uniform_grid_common_factor 1 1 quarterPair (by decide) quarter_promise
  exact ⟨Q,(hall t).2,(hall s).2⟩
example (t : ℕ) : ∀ z : ℂ, ‖z‖=1 →
    circleResidual (generalFloorInput quarterPair) (strictGramUniformOutput quarterPair 1 t) z ≤ 1/(2:ℝ)^t := by
  intro z hz
  exact ((strict_gram_uniform_grid_residual 1 1 t quarterPair (by decide) quarter_promise).2.2 z hz).1
end Qatlib.Tests.QSPStrictGramUniformGridRegression
