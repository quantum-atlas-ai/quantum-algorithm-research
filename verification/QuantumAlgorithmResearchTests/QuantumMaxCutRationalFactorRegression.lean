import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGramFactor
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open RationalGramFactor MatchingRelaxationRounding

-- Actual rational matrix multiplication and actual upper bisection, with
-- two distinct columns; these fixtures would detect a constant/degree shift.
example : rationalFactor (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 2 0 0 = 9/8 := by decide +kernel
example : rationalFactor (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 2 0 1 = 0 := by decide +kernel
example : sqrtScale 1 0 = 1 := by decide +kernel

-- The exact positive-root column used by the ideal theorem is the target.
-- Neither a factor approximation nor a spectral bound is supplied here.
example {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
    (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ))) (v : Fin n) :
    ‖WithLp.toLp 2 (fun i => (rationalFactor Cq L k i v : ℝ)) -
      relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ ≤ (kappa : ℝ) :=
  rationalFactor_column_error Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
    hC hdiag hfloor hL hk v
