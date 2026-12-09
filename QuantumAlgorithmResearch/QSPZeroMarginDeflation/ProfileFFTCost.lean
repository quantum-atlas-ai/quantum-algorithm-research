module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTModel

@[expose] public section

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # The actual four-transform profile program's arithmetic ledger

The counters are inherited from the four recursive FFT calls executed by
`profileFourierRun`.  Its two normalizations use `2 * 2^k` additional complex
products and its DC half-weight uses one more.  There is no returned output-grid
reconstruction and no fifth transform in this ledger.

The degree bound and costs require no padding or approximation premise, even
when the supplied bins overlap.  They do not assert sampling correctness,
profile positivity, numerical accuracy, indexing costs, or finite-bit costs.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- The full G19 contract for the same actual coefficient-producing run,
including its literal degree-truncated polynomial output. -/
theorem profile_fourier_run_cost (n k : ℕ) (c : Fin (n + 1) → ℝ) :
    (profileFourierRun c k).multiplications = 4 * (k * 2 ^ k / 2) + 2 * 2 ^ k + 1 ∧
    (profileFourierRun c k).additions = 4 * k * 2 ^ k ∧
    (profileFourierRun c k).logarithms = 2 ^ k ∧
    (profileFourierRun c k).exponentials = 2 ^ k ∧
    (profileFourierOutput c k).natDegree ≤ n := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold profileFourierRun
    simp only [radixTwoPositiveFourier_semantics_cost,
      radixTwoNormalisedFourier_semantics_cost]
    ring
  · unfold profileFourierRun
    simp only [radixTwoPositiveFourier_semantics_cost,
      radixTwoNormalisedFourier_semantics_cost]
    ring
  · unfold profileFourierOutput
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans (by omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
