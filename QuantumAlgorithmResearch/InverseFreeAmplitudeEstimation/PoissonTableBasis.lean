import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.QueryComplexity.Amplification.ParallelCopies
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.Amplification

/-! # The actual tensor matrix for a finite hidden-phase table

The table basis is a matrix on the whole product register. Its unitarity and
one-factor intertwining are operator identities, including empty registers.
The only spectral premise is the explicitly supplied base-matrix intertwining.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open scoped Classical

/-- The tensor power of the base change of basis, in the function basis. -/
noncomputable def poissonTableBasis {m : ℕ} (n : ℕ) (W : Operator m) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  fun a b => ∏ j, W (a j) (b j)

/-- Independent copies of the base state on the same table register. -/
noncomputable def poissonTableState {m : ℕ} (n : ℕ) (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) :
    Qatlib.Foundations.PureStateMath.QState (Fin n → Fin m) := PiTensorState (fun _ : Fin n => gamma)

private theorem tableBasis_mul {m : ℕ} (n : ℕ) (U V : Operator m) :
    poissonTableBasis n U * poissonTableBasis n V = poissonTableBasis n (U * V) := by
  ext a b
  simp only [poissonTableBasis, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin m)))
      (fun j x => U (a j) x * V x (b j))).symm

private theorem tableBasis_conjTranspose {m : ℕ} (n : ℕ) (W : Operator m) :
    (poissonTableBasis n W).conjTranspose = poissonTableBasis n W.conjTranspose := by
  ext a b
  simp only [Matrix.conjTranspose_apply, poissonTableBasis, star_prod]

private theorem tableBasis_one {m : ℕ} (n : ℕ) :
    poissonTableBasis n (1 : Operator m) = 1 := by
  ext a b
  simp only [poissonTableBasis, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp
  · rw [if_neg hab]
    have hex : ∃ j, a j ≠ b j := not_forall.mp (fun h => hab (funext h))
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- A unitary base matrix gives a unitary matrix on the entire table space. -/
theorem poisson_table_basis_unitary {m : ℕ} (n : ℕ) (W : Operator m)
    (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    poissonTableBasis n W ∈ Matrix.unitaryGroup (Fin n → Fin m) ℂ := by
  have h : W.conjTranspose * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    tableBasis_conjTranspose, tableBasis_mul, h, tableBasis_one]

/-- The table matrix prepares the product of the transformed base states. -/
theorem poisson_table_basis_state {m : ℕ} (n : ℕ) (W : Operator m)
    (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) :
    ApplyGate (poissonTableBasis n W) (poissonTableState n gamma) =
      poissonTableState n (ApplyGate W gamma) := by
  funext a
  simp only [ApplyGate, Matrix.mulVec, dotProduct, poissonTableBasis,
    poissonTableState, piTensorState_apply, ← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin m)))
      (fun j x => W (a j) x * gamma x)).symm

private theorem tableColumn_update {m n : ℕ} (j : Fin n)
    (ψ : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin m)) (χ : Qatlib.Foundations.PureStateMath.QState (Fin m)) (a : Fin n → Fin m) :
    PiTensorState (Function.update ψ j χ) a =
      χ (a j) * ∏ k ∈ Finset.univ.erase j, ψ k (a k) := by
  simp only [piTensorState_apply]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun k => Function.update ψ j χ k (a k)) (Finset.mem_univ j), Function.update_self]
  refine congrArg (fun t : ℂ => χ (a j) * t) (Finset.prod_congr rfl fun k hk => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1 χ ψ]

/-- Base-matrix intertwining lifts to a full operator identity on the table.
No unitarity or state-preparation certificate is required for this algebraic law. -/
theorem poisson_table_factor_intertwining {m : ℕ} (n : ℕ) (C W : Operator m)
    (z : Fin m → ℂ) (hCW : C * W = W * Matrix.diagonal z) (j : Fin n) :
    FactorGate j C * poissonTableBasis n W = poissonTableBasis n W *
      Matrix.diagonal (fun omega : Fin n → Fin m => z (omega j)) := by
  ext a b
  let ψ : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin m) := fun k x => W x (b k)
  have hcol : ApplyGate C (ψ j) = fun x => z (b j) * ψ j x := by
    funext x
    change (C * W) x (b j) = z (b j) * W x (b j)
    rw [hCW, Matrix.mul_diagonal, mul_comm]
  have hc := congrFun (applyGate_factorGate_piTensorState j C ψ) a
  change (FactorGate j C * poissonTableBasis n W) a b =
    PiTensorState (Function.update ψ j (ApplyGate C (ψ j))) a at hc
  rw [hcol, tableColumn_update] at hc
  rw [Matrix.mul_diagonal, hc]
  change (z (b j) * W (a j) (b j)) *
      (∏ k ∈ Finset.univ.erase j, W (a k) (b k)) =
    (∏ k, W (a k) (b k)) * z (b j)
  rw [mul_assoc, Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun k => W (a k) (b k)) (Finset.mem_univ j), mul_comm]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
