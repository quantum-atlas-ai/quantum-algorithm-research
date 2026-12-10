module

public import QuantumAlgorithmResearch.NsdeWiener.CoherentRestartCleanup

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Strict consumer of the weighted cleanup bound
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCoherentRestartCleanupRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Reversing a computed history preserves the weighted budget when the
rare result has the opposite direction. The inverse solver here is a
nonidentity isometry of the explicit two-history space. -/
theorem rare_history_cleanup_bound :
    ‖-(WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.sqrt (3 / 4) else (1 / 2 : ℝ))) -
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.sqrt (3 / 4) else (1 / 2 : ℝ))‖ ^ 2
      ≤ 1 := by
  let p (_ : Unit) : ℝ := 1
  let q (_ : Unit) (i : Fin 2) : ℝ := if i = 0 then 3 / 4 else 1 / 4
  let run (_ : Unit) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  let decorated (_ : Unit) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.sqrt (3 / 4) else (1 / 2 : ℝ))
  let clean (_ : Unit) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.sqrt (3 / 4) else (1 / 2 : ℝ))
  let estimate (_ : Unit) (i : Fin 2) : ℝ := if i = 0 then 1 else -1
  let target (_ : Unit) (_ : Fin 2) : ℝ := 1
  let good : Finset (Unit × Fin 2) := {((), 0)}
  have hp (z : Unit) : 0 ≤ p z := by norm_num [p]
  have hq (z : Unit) (i : Fin 2) : 0 ≤ q z i := by
    by_cases hi : i = 0 <;> norm_num [q, hi]
  have hpm : ∑ z, p z = 1 := by simp [p]
  have hqm (z : Unit) : ∑ i, q z i = 1 := by
    norm_num [q, Fin.sum_univ_two]
  have he (z : Unit) (i : Fin 2) : ‖estimate z i‖ ≤ 1 := by
    by_cases hi : i = 0 <;> norm_num [estimate, hi, Real.norm_eq_abs]
  have ht (z : Unit) (i : Fin 2) : ‖target z i‖ ≤ 1 := by
    norm_num [target, Real.norm_eq_abs]
  have hg (i : Unit × Fin 2) (hi : i ∈ good) : ‖estimate i.1 i.2 - target i.1 i.2‖ ≤ 0 := by
    have hi' : i = ((), 0) := Finset.mem_singleton.mp hi
    norm_num [hi', estimate, target, Real.norm_eq_abs]
  have hb : (∑ i : Unit × Fin 2, if i ∈ good then 0 else p i.1 * q i.1 i.2) ≤ 1 / 4 := by
    rw [Fintype.sum_prod_type]
    norm_num [good, p, q, Fin.sum_univ_two]
  have hOrth (z : Unit) : ‖decorated z - run z (clean z)‖ ^ 2 =
      ∑ i, q z i * ‖estimate z i - target z i‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 2,
      ((if i = 0 then -Real.sqrt (3 / 4) else (1 / 2 : ℝ)) -
        -(if i = 0 then Real.sqrt (3 / 4) else (1 / 2 : ℝ))) ^ 2) =
          ∑ i, q z i * ‖estimate z i - target z i‖ ^ 2
    norm_num [q, estimate, target, Fin.sum_univ_two, Real.norm_eq_abs]
  have h := coherent_restart_cleanup_squared_error_le p q run decorated clean estimate target
    good 0 (1 / 4) hp hq hpm hqm he ht hg hb hOrth
  rw [show (0 : ℝ) ^ 2 + 4 * (1 / 4) = 1 by norm_num] at h
  simpa [p, run, decorated, clean, LinearIsometryEquiv.coe_neg, LinearIsometryEquiv.symm_neg] using h

end QuantumAlgorithmResearchTests.NsdeWienerCoherentRestartCleanupRegression
