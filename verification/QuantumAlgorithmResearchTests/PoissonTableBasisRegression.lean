import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTableBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.Amplification

/-! Independent complete types, empty spaces, and a complex mixing matrix. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonTableBasisRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- The two canonical definitions are checked literally.
example {m : ℕ} (n : ℕ) (W : Operator m) :
    poissonTableBasis n W = fun a b => ∏ j, W (a j) (b j) := rfl

example {m : ℕ} (n : ℕ) (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) :
    poissonTableState n gamma = PiTensorState (fun _ : Fin n => gamma) := rfl

-- All binders, premises, and full matrix conclusions are independent expectations.
example : ∀ {m : ℕ} (n : ℕ) (W : Operator m),
    W ∈ Matrix.unitaryGroup (Fin m) ℂ →
      poissonTableBasis n W ∈ Matrix.unitaryGroup (Fin n → Fin m) ℂ :=
  poisson_table_basis_unitary

example : ∀ {m : ℕ} (n : ℕ) (W : Operator m) (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)),
    ApplyGate (poissonTableBasis n W) (poissonTableState n gamma) =
      poissonTableState n (ApplyGate W gamma) := poisson_table_basis_state

example : ∀ {m : ℕ} (n : ℕ) (C W : Operator m) (z : Fin m → ℂ),
    C * W = W * Matrix.diagonal z → ∀ j : Fin n,
      FactorGate j C * poissonTableBasis n W = poissonTableBasis n W *
        Matrix.diagonal (fun omega : Fin n → Fin m => z (omega j)) :=
  poisson_table_factor_intertwining

-- Zero coordinates have one empty table, even when the alphabet is empty.
example {m : ℕ} (W : Operator m) : poissonTableBasis 0 W = 1 := by
  ext a b
  have hab : a = b := Subsingleton.elim _ _
  simp [poissonTableBasis, Matrix.one_apply, hab]

example {m : ℕ} (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) (a : Fin 0 → Fin m) :
    poissonTableState 0 gamma a = 1 := by
  simp [poissonTableState]

example (W : Operator 0) :
    poissonTableBasis 0 W ∈ Matrix.unitaryGroup (Fin 0 → Fin 0) ℂ :=
  poisson_table_basis_unitary 0 W (by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i
    exact Fin.elim0 i)

-- A nonempty register over an empty alphabet has no basis vectors.
example (n : ℕ) (W : Operator 0) :
    poissonTableBasis (n + 1) W ∈ Matrix.unitaryGroup (Fin (n + 1) → Fin 0) ℂ :=
  poisson_table_basis_unitary (n + 1) W (by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i
    exact Fin.elim0 i)

example (W : Operator 0) (gamma : Qatlib.Foundations.PureStateMath.QState (Fin 0)) :
    ApplyGate (poissonTableBasis 1 W) (poissonTableState 1 gamma) =
      poissonTableState 1 (ApplyGate W gamma) := poisson_table_basis_state 1 W gamma

example (C W : Operator 0) (z : Fin 0 → ℂ) :
    FactorGate (0 : Fin 1) C * poissonTableBasis 1 W = poissonTableBasis 1 W *
      Matrix.diagonal (fun omega : Fin 1 → Fin 0 => z (omega 0)) := by
  apply poisson_table_factor_intertwining
  ext i
  exact Fin.elim0 i

-- W = [[3/5, 4i/5], [4i/5, 3/5]] has actual nonreal mixing entries.
private noncomputable def complexBasis : Operator 2 :=
  fun a b => if a = b then 3 / 5 else (4 / 5) * Complex.I

private noncomputable def complexObservable : Operator 2 :=
  fun a b => if a = b then (if a = 0 then -7 / 25 else 7 / 25)
    else if a = 0 then -(24 / 25) * Complex.I else (24 / 25) * Complex.I

private def eigenvalues : Fin 2 → ℂ := fun b => if b = 0 then 1 else -1

private theorem complexBasis_unitary :
    complexBasis ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [complexBasis, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_succ, Complex.star_def, map_ofNat, Complex.ext_iff]

private theorem complex_intertwining :
    complexObservable * complexBasis = complexBasis * Matrix.diagonal eigenvalues := by
  ext a b
  rw [Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    norm_num [complexObservable, complexBasis, eigenvalues, Matrix.mul_apply,
      Fin.sum_univ_succ, Complex.ext_iff]

example : poissonTableBasis 2 complexBasis ∈
    Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  poisson_table_basis_unitary 2 complexBasis complexBasis_unitary

example : FactorGate (0 : Fin 2) complexObservable * poissonTableBasis 2 complexBasis =
    poissonTableBasis 2 complexBasis *
      Matrix.diagonal (fun omega : Fin 2 → Fin 2 => eigenvalues (omega 0)) :=
  poisson_table_factor_intertwining 2 complexObservable complexBasis eigenvalues
    complex_intertwining 0

-- An off-diagonal tensor entry retains the negative sign from i².
example : poissonTableBasis 2 complexBasis (fun _ => 0) (fun _ => 1) = (-16 / 25 : ℂ) := by
  norm_num [poissonTableBasis, complexBasis, Fin.prod_univ_succ, pow_two, Complex.ext_iff]

example : ApplyGate (poissonTableBasis 2 complexBasis) (poissonTableState 2 (Qatlib.Foundations.PureStateMath.Ket 0)) =
    poissonTableState 2 (ApplyGate complexBasis (Qatlib.Foundations.PureStateMath.Ket 0)) :=
  poisson_table_basis_state 2 complexBasis (Qatlib.Foundations.PureStateMath.Ket 0)

#print axioms poisson_table_basis_unitary
#print axioms poisson_table_basis_state
#print axioms poisson_table_factor_intertwining
#print axioms complexBasis_unitary
#print axioms complex_intertwining

end Qatlib.Tests.PoissonTableBasisRegression
