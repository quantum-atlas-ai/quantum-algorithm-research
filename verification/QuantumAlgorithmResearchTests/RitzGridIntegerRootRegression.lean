import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRoot
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

open QuantumAlgorithmResearch.RitzQuantumAccess

-- All five frozen types and their actual numerical objects.
example (A D i : ℕ) (previous : Q1RootScanResult) :
    (q1RootScanStep A D i previous).lower =
      if (2*previous.lower+1)^2*D ≤ A*2^(2*(i+1)) then
        2*previous.lower+1 else 2*previous.lower :=
  q1_root_scan_step_value A D i previous

example (A D k : ℕ) :
    (q1RootScan A D k).lower < 2^k :=
  q1_root_scan_word A D k

example (A D k : ℕ) (hD : 0 < D) :
    Qatlib.Concepts.MonteCarloMean.PayoffRotation.rationalSqrtBracket ((A:ℚ)/D) k =
      (((q1RootScan A D k).lower:ℚ)/(2:ℚ)^k,
        (((q1RootScan A D k).lower+1:ℕ):ℚ)/(2:ℚ)^k,k) :=
  q1_root_scan_bisection A D k hD

example (A D k : ℕ) :
    (q1RootScan A D k).charge ≤ 4096*(k+1)*(A.size+D.size+k+8)^2 :=
  q1_root_scan_charge A D k

example (A D k : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    let U := (((q1RootScan A D k).lower+1:ℕ):ℝ)/(2:ℝ)^k
    0 < U ∧ Real.sqrt ((A:ℝ)/D) ≤ U ∧ U ≤ 1 ∧
      |U-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k :=
  q1_root_scan_upper A D k hD hA

-- Equality at the first midpoint uses the non-strict comparison branch.
example : (q1RootScan 1 4 1).lower = 1 := by
  simp [q1RootScan,q1_root_scan_step_value]
example : (q1RootScan 3 4 3).lower = 6 := by
  norm_num [q1RootScan,q1_root_scan_step_value]
example : (q1RootScan 0 4 3).lower = 0 := by
  norm_num [q1RootScan,q1_root_scan_step_value]
example : (q1RootScan 4 4 3).lower = 7 := by
  norm_num [q1RootScan,q1_root_scan_step_value]
example : (q1RootScan 17 0 0).lower = 0 := rfl

-- Real arithmetic/copy/compare fees increase even on a single fixed iteration.
example : (q1RootScan 1 4 0).charge < (q1RootScan 1 4 1).charge := by decide

#print axioms q1_root_scan_step_value
#print axioms q1_root_scan_word
#print axioms q1_root_scan_bisection
#print axioms q1_root_scan_charge
#print axioms q1_root_scan_upper
