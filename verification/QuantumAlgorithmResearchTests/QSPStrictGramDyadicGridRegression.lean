import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictGramDyadicGridRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Independent full literal G481.
example : ∀ d u t : ℕ,
  let k := strictGramDyadicGrid d u t
  1 ≤ k ∧ 2 * d < 2 ^ k ∧
  2 ^ k ≤ 1048576 * (d + 1) * (3 * (d + 1).size + u + t + 5) * 2 ^ ((u + 2) / 2) :=
  strict_gram_dyadic_grid_size
#print axioms strict_gram_dyadic_grid_size

-- Independent full literal G482.
example : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let M := generalFloorScale p
  let δ := 1 / (2 : ℝ) ^ (u + 1)
  let ε := 1 / (2 : ℝ) ^ t
  let k := strictGramDyadicGrid d u t
  gramCauchyFFTSampleBound d (M / ε) δ ≤ ((2 ^ k : ℕ) : ℝ) ∧
  strictGramFFTErrorBound d M δ k ≤ ε / (2 * M) :=
  strict_gram_dyadic_grid_budget
#print axioms strict_gram_dyadic_grid_budget

-- Independent full literal G483.
example : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let k := strictGramDyadicGrid d u t
  let out := strictGramDyadicOutput p u t
  1 ≤ k ∧ 2 * d < 2 ^ k ∧
  2 ^ k ≤ 1048576 * (d + 1) * (3 * (d + 1).size + u + t + 5) * 2 ^ ((u + 2) / 2) ∧
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    out.natDegree ≤ d ∧
    (∀ l : Fin (d + 1), ‖out.coeff l.val - Q.coeff l.val‖ ≤ 1 / (2 : ℝ) ^ t) :=
  strict_gram_dyadic_grid_endpoint
#print axioms strict_gram_dyadic_grid_endpoint

example : strictGramDyadicGrid 17 10 15 = 35 := by decide
example : strictGramDyadicGrid 17 10 1040 = 40 := by decide
example : strictGramDyadicGrid 0 0 0 = 24 := by decide
example {d : ℕ} (p : Fin (d+1) → ℂ) (u t : ℕ) :
    strictGramDyadicOutput p u t = generalFloorOutput p 0 (strictGramDyadicGrid d u t) := rfl
-- The closed u=0 and t=0 cases are covered, with no substituted positive floor.
example (d : ℕ) (p : Fin (d+1) → ℂ) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
      (∀ l : Fin (d+1), ‖(strictGramDyadicOutput p 0 0).coeff l.val-Q.coeff l.val‖ ≤ 1) := by
  have h := strict_gram_dyadic_grid_endpoint d 0 0 p hd (by simpa using hP)
  obtain ⟨_,_,_,Q,hQd,_,_,_,_,_,hc⟩ := h
  exact ⟨Q,hQd,by simpa using hc⟩
end Qatlib.Tests.QSPStrictGramDyadicGridRegression
