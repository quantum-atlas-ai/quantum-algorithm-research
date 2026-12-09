import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetryOutput
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Arbitrary-reference extension of the actual bounded label retry

The frames below are proof coordinates for clean physical basis columns,
not preparation instructions. No product-state or positivity premise is
used: the coefficient matrix may couple every logical and reference index.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical

/-- Embed raw logical/reference coefficients in a specified physical frame.
Injectivity is unnecessary for the linear identity; an isometric encoding
requires its own separate proof. -/
noncomputable def labelRawFrame {D N r : ℕ} (basis : Fin D → Reg N)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix (Fin (2 ^ N) × Fin r) (Fin (2 ^ N) × Fin r) ℂ :=
  fun a b => (∑ s, ∑ t, X (s, a.2) (t, b.2) •
    Matrix.single (bitVecEquiv N (basis s)) (bitVecEquiv N (basis t)) 1) a.1 b.1

/-- Normalized uniform-label target in the same frame and reference coordinates. -/
noncomputable def labelUniformRawFrame {q D N r : ℕ} (label : Fin q → Fin N)
    (basis : Fin D → Reg N) (n : ℕ)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix (Fin (2 ^ N) × Fin r) (Fin (2 ^ N) × Fin r) ℂ :=
  fun a b => (∑ s, ∑ t, X (s, a.2) (t, b.2) • ((n : ℂ)⁻¹ •
    labelPair (labelSelectedFiber label (basis s) n 1)
      (labelSelectedFiber label (basis t) n 1))) a.1 b.1

/-- Exact output on every raw logical/reference coefficient matrix, from
the actual complete measured/reset program. All failure leaves are kept. -/
theorem labelRetryProgram_raw_reference {q D N r : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (basis : Fin D → Reg N)
    (hl : ∀ s i, basis s (label i) = false) (hf : ∀ s, basis s flag = false)
    (hc : ∀ s w, w ∈ work → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    tensorLeft (labelQuantumMap (labelRetryProgram label flag work n k)) (labelRawFrame basis X) =
      (1 - f ^ k) • labelUniformRawFrame label basis n X + f ^ k • labelRawFrame basis X := by
  let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
  have hblock (a b : Fin r) :
      labelQuantumMap (labelRetryProgram label flag work n k)
          (∑ s, ∑ t, X (s, a) (t, b) •
            Matrix.single (bitVecEquiv N (basis s)) (bitVecEquiv N (basis t)) 1) =
        (1 - f ^ k) • (∑ s, ∑ t, X (s, a) (t, b) • ((n : ℂ)⁻¹ •
          labelPair (labelSelectedFiber label (basis s) n 1)
            (labelSelectedFiber label (basis t) n 1))) +
          f ^ k • (∑ s, ∑ t, X (s, a) (t, b) •
            Matrix.single (bitVecEquiv N (basis s)) (bitVecEquiv N (basis t)) 1) := by
    simp only [map_sum, map_smul]
    simp_rw [labelRetryProgram_raw_output label hinj flag work hd hw n hn0 hn k hk
      _ _ (hl _) (hf _) (hc _) (hl _) (hf _) (hc _)]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;>
      apply Finset.sum_congr rfl <;> intro t ht <;> congr 1
    · dsimp only [f]
      simp only [div_eq_mul_inv]
      ring
    · exact mul_comm _ _
  ext a b
  exact congrArg (fun A : Operator (2 ^ N) => A a.1 b.1) (hblock a.2 b.2)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
