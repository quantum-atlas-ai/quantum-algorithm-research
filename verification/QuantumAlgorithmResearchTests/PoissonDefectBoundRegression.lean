import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonDefectBound
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Independent full-type bindings and small, unnormalized consumers of G81.
These are one-query tests; no whole-program or asymptotic conclusion is asserted.
-/

set_option autoImplicit false

namespace Tests.PoissonDefectBoundRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

example :
    ∀ {I : Type*} [Fintype I] [DecidableEq I] (psi phi : Qatlib.Foundations.PureStateMath.QState I),
      ‖Qatlib.Foundations.PureStateMath.Inner psi phi‖ ≤
        Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi) :=
  @poisson_inner_norm_le_mass

example :
    ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (xs : List (Qatlib.Foundations.PureStateMath.QState I × Qatlib.Foundations.PureStateMath.QState I)),
      (xs.map (fun v =>
        Real.sqrt (branchMass v.1) * Real.sqrt (branchMass v.2))).sum ≤
        Real.sqrt ((xs.map (fun v => branchMass v.1)).sum) *
          Real.sqrt ((xs.map (fun v => branchMass v.2)).sum) :=
  @poisson_pair_mass_cauchy

example :
    ∀ {N n d : ℕ} (rho : ℝ) (_h0 : 0 ≤ rho) (_h1 : rho ≤ 1)
      (select : Fin d → Option (Fin n))
      (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
      (_hpsi : PoissonNoWrap psi) (_hphi : PoissonNoWrap phi),
      ‖Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
          (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) -
        Qatlib.Foundations.PureStateMath.Inner psi phi‖ ≤
        2 * rho ^ 2 *
          (Real.sqrt (branchMass psi) * Real.sqrt (branchMass phi)) :=
  @poisson_selected_safe_defect_norm

example :
    ∀ {N n d : ℕ} (select : Fin d → Option (Fin n))
      (phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2)))),
      branchMass (ApplyGate (poissonEmptySelected (N := N) select) phi) ≤
        branchMass phi :=
  @poisson_empty_selected_mass_le

private def leftState : Qatlib.Foundations.PureStateMath.QState (Fin 1) := fun _ => 2

private def rightState : Qatlib.Foundations.PureStateMath.QState (Fin 1) := fun _ => 3 * Complex.I

private theorem left_mass : branchMass leftState = 4 := by
  norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, leftState]

private theorem right_mass : branchMass rightState = 9 := by
  norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, rightState, norm_mul]

private theorem zero_mass : branchMass (0 : Qatlib.Foundations.PureStateMath.QState (Fin 1)) = 0 := by
  simp [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

/-- The first pair is duplicated; each one-sided zero branch is also retained. -/
private def pairs : List (Qatlib.Foundations.PureStateMath.QState (Fin 1) × Qatlib.Foundations.PureStateMath.QState (Fin 1)) :=
  [(leftState, rightState), (leftState, rightState),
    (0, rightState), (leftState, 0)]

private theorem sqrt4_eq : Real.sqrt 4 = 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
private theorem sqrt9_eq : Real.sqrt 9 = 3 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num

example :
    (pairs.map (fun v => branchMass v.1)).sum = 12 ∧
    (pairs.map (fun v => branchMass v.2)).sum = 27 ∧
    (pairs.map (fun v =>
      Real.sqrt (branchMass v.1) * Real.sqrt (branchMass v.2))).sum = 12 := by
  norm_num [pairs, left_mass, right_mass, zero_mass, sqrt4_eq, sqrt9_eq]

example : (12 : ℝ) ≤ Real.sqrt 12 * Real.sqrt 27 := by
  convert poisson_pair_mass_cauchy pairs using 1 <;>
    norm_num [pairs, left_mass, right_mass, zero_mass, sqrt4_eq, sqrt9_eq]

example : (0 : ℝ) ≤ Real.sqrt 0 * Real.sqrt 0 := by
  simpa only [List.map_nil, List.sum_nil] using
    poisson_pair_mass_cauchy ([] : List (Qatlib.Foundations.PureStateMath.QState (Fin 0) × Qatlib.Foundations.PureStateMath.QState (Fin 0)))

private def complexLeft : Qatlib.Foundations.PureStateMath.QState (Fin 2) := ![1, Complex.I]

private def complexRight : Qatlib.Foundations.PureStateMath.QState (Fin 2) := ![2 * Complex.I, 3]

private theorem complex_left_mass : branchMass complexLeft = 2 := by
  norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, complexLeft, Fin.sum_univ_two]

private theorem complex_right_mass : branchMass complexRight = 13 := by
  norm_num [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, complexRight, Fin.sum_univ_two,
    norm_mul]

private theorem complex_inner : Qatlib.Foundations.PureStateMath.Inner complexLeft complexRight = -Complex.I := by
  simp [inner_apply, complexLeft, complexRight, Fin.sum_univ_two]; ring

example : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 13 := by
  have h := poisson_inner_norm_le_mass complexLeft complexRight
  rw [complex_left_mass, complex_right_mass, complex_inner] at h
  simpa only [norm_neg, Complex.norm_I] using h

private abbrev ClockSpace := Fin 1 × (Fin 1 → Fin 2)

private def anchor : ClockSpace := (0, fun _ => 0)

private noncomputable def safeState (c : ℂ) : Qatlib.Foundations.PureStateMath.QState ClockSpace :=
  fun x => if x = anchor then c else 0

private theorem safeState_noWrap (c : ℂ) :
    PoissonNoWrap (N := 0) (n := 1) (d := 1) (safeState c) := by
  intro i a j hj
  by_cases he : (i, a) = anchor
  · have ha : a j = 0 := congrArg (fun x : ClockSpace => x.2 j) he
    exact False.elim
      ((by decide : (0 : Fin 2) ≠ Fin.last 1) (ha.symm.trans hj))
  · simp [safeState, he]

private theorem safeState_mass (c : ℂ) : branchMass (safeState c) = ‖c‖ ^ 2 := by
  change (∑ x : ClockSpace, ‖safeState c x‖ ^ 2) = ‖c‖ ^ 2
  rw [Finset.sum_eq_single anchor]
  · simp [safeState]
  · intro x _ hx
    simp [safeState, hx]
  · simp

private theorem safeState_inner (c e : ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (safeState c) (safeState e) = star c * e := by
  rw [inner_apply, Finset.sum_eq_single anchor]
  · simp [safeState]
  · intro x _ hx
    simp [safeState, hx]
  · simp

private def active : Fin 1 → Option (Fin 1) := fun _ => some 0

/-- Directly evaluate the actual diagonal projector on the actual safe input. -/
private theorem empty_selected_safeState (c : ℂ) :
    ApplyGate (poissonEmptySelected (N := 0) active) (safeState c) = safeState c := by
  funext x
  simp only [ApplyGate, poissonEmptySelected, Matrix.mulVec_diagonal, active]
  by_cases hx : x = anchor
  · subst x
    simp [safeState, anchor]
  · simp [safeState, hx]

/-- N = 0, rho = 0, an active coordinate and two nonzero unequal masses. -/
example :
    ‖Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock active (poissonClock 0 0)) (safeState 2))
        (ApplyGate (poissonSelectedClock active (poissonClock 0 0))
          (safeState (3 * Complex.I))) -
      Qatlib.Foundations.PureStateMath.Inner (safeState 2) (safeState (3 * Complex.I))‖ ≤ 0 := by
  have h := poisson_selected_safe_defect_norm (N := 0) (0 : ℝ)
    (by norm_num) (by norm_num) active
    (safeState 2) (safeState (3 * Complex.I))
    (safeState_noWrap 2) (safeState_noWrap (3 * Complex.I))
  simpa only [neg_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using h

/-- N = 0, rho = 1: the constant 2 is attained on a complex, unnormalized pair. -/
example :
    ‖Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock active (poissonClock 0 (-1))) (safeState 2))
        (ApplyGate (poissonSelectedClock active (poissonClock 0 1))
          (safeState (3 * Complex.I))) -
      Qatlib.Foundations.PureStateMath.Inner (safeState 2) (safeState (3 * Complex.I))‖ = 12 := by
  rw [poisson_selected_safe_inner (N := 0) (1 : ℝ) (by norm_num) (by norm_num)
    active (safeState 2) (safeState (3 * Complex.I))
    (safeState_noWrap 2) (safeState_noWrap (3 * Complex.I)),
    empty_selected_safeState, safeState_inner]
  have he :
      (star (2 : ℂ) * (3 * Complex.I) -
        (2 * (1 : ℂ) ^ 2) * (star (2 : ℂ) * (3 * Complex.I))) -
          star (2 : ℂ) * (3 * Complex.I) = (-12 : ℂ) * Complex.I := by
    simp; ring
  simp only [Complex.ofReal_one]
  rw [he, norm_mul]
  norm_num

example :
    ‖Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock active (poissonClock 0 (-1))) (safeState 2))
        (ApplyGate (poissonSelectedClock active (poissonClock 0 1))
          (safeState (3 * Complex.I))) -
      Qatlib.Foundations.PureStateMath.Inner (safeState 2) (safeState (3 * Complex.I))‖ ≤ 12 := by
  convert poisson_selected_safe_defect_norm (N := 0) (1 : ℝ)
    (by norm_num) (by norm_num) active
    (safeState 2) (safeState (3 * Complex.I))
    (safeState_noWrap 2) (safeState_noWrap (3 * Complex.I)) using 1
  norm_num [safeState_mass, norm_mul, sqrt4_eq, sqrt9_eq]

/-- A none selector really gives the identity, including on last-column inputs. -/
private theorem none_clock {N n d : ℕ} (rho : ℝ) :
    poissonSelectedClock (fun _ : Fin d => (none : Option (Fin n)))
      (poissonClock N rho) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [poissonSelectedClock, poissonSelectorAction, Matrix.one_apply, Prod.mk.injEq]
  · simp [poissonSelectedClock, Prod.mk.injEq, hij]

example (rho : ℝ) (psi phi : Qatlib.Foundations.PureStateMath.QState ClockSpace) :
    ‖Qatlib.Foundations.PureStateMath.Inner
        (ApplyGate (poissonSelectedClock (fun _ : Fin 1 => (none : Option (Fin 1)))
          (poissonClock 0 (-rho))) psi)
        (ApplyGate (poissonSelectedClock (fun _ : Fin 1 => (none : Option (Fin 1)))
          (poissonClock 0 rho)) phi) - Qatlib.Foundations.PureStateMath.Inner psi phi‖ = 0 := by
  rw [none_clock, none_clock]
  simp [ApplyGate]

#print axioms poisson_inner_norm_le_mass
#print axioms poisson_pair_mass_cauchy
#print axioms poisson_empty_selected_mass_le
#print axioms poisson_selected_safe_defect_norm

end Tests.PoissonDefectBoundRegression
