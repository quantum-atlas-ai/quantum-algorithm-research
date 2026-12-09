import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSafeDefect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

/-! Independent G77 type bindings and concrete input-domain consumers.
The unrestricted last-column formula is deliberately rejected below.
-/

set_option autoImplicit false

namespace Qatlib.Tests.PoissonSafeDefectRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

private theorem fin3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

-- Bind the complete frozen type, including both support hypotheses and the actual gates.
example :
    ∀ {N n d : ℕ} (rho : ℝ) (_h0 : 0 ≤ rho) (_h1 : rho ≤ 1)
      (select : Fin d → Option (Fin n))
      (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
      (_hpsi : PoissonNoWrap psi) (_hphi : PoissonNoWrap phi),
      Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
        (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi - (2 * (rho : ℂ) ^ 2) *
        Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi) :=
  @poisson_selected_safe_inner

example :
    ∀ {N n d : ℕ} (select : Fin d → Option (Fin n)),
      IsOrthogonalProjector (poissonEmptySelected (N := N) select) :=
  @poisson_empty_selected_projector

example :
    ∀ {N : ℕ} (rho : ℝ) (_h0 : 0 ≤ rho) (_h1 : rho ≤ 1)
      (a b : Fin (N + 2))
      (_ha : a ≠ Fin.last (N + 1)) (_hb : b ≠ Fin.last (N + 1)),
      ((poissonClock N (-rho)).conjTranspose * poissonClock N rho) a b =
      ((1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) -
        (2 * (rho : ℂ) ^ 2) •
          Matrix.diagonal (fun k : Fin (N + 2) => if k = 0 then (1 : ℂ) else 0) : Matrix (Fin (N+2)) (Fin (N+2)) ℂ) a b :=
  @poissonClock_safe_cross_entry

-- Bind the support predicate itself to literal zero last-column amplitudes.
example {N n d : ℕ} (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2)))) :
    PoissonNoWrap psi ↔
      ∀ (i : Fin d) (a : Fin n → Fin (N + 2)) (j : Fin n),
        a j = Fin.last (N + 1) → psi (i, a) = 0 := Iff.rfl

-- Both rho endpoints retain arbitrary complex, unnormalized joint states.
example {N n d : ℕ} (select : Fin d → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
    (hpsi : PoissonNoWrap psi) (hphi : PoissonNoWrap phi) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N 0)) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock N 0)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi := by
  simpa using poisson_selected_safe_inner 0 (by norm_num) (by norm_num)
    select psi phi hpsi hphi

example {N n d : ℕ} (select : Fin d → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
    (hpsi : PoissonNoWrap psi) (hphi : PoissonNoWrap phi) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-1))) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock N 1)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi - 2 * Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi) := by
  simpa using poisson_selected_safe_inner 1 (by norm_num) (by norm_num)
    select psi phi hpsi hphi

-- N = 0 has a genuine two-column clock, and still admits the supported identity.
example {n d : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin 2)))
    (hpsi : PoissonNoWrap (N := 0) psi) (hphi : PoissonNoWrap (N := 0) phi) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock 0 (-rho))) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock 0 rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi - (2 * (rho : ℂ) ^ 2) *
        Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := 0) select) phi) :=
  poisson_selected_safe_inner rho h0 h1 select psi phi hpsi hphi

-- With no table coordinates, every selector is a reference and the defect is zero.
example {N d : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin 0))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin 0 → Fin (N + 2)))) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi := by
  have hsel (i : Fin d) : select i = none := by
    cases h : select i with
    | none => rfl
    | some j => exact Fin.elim0 j
  have hE : poissonEmptySelected (N := N) select = 0 := by
    simp [poissonEmptySelected, hsel]
  have hpsi : PoissonNoWrap psi := by
    intro i a j
    exact Fin.elim0 j
  have hphi : PoissonNoWrap phi := by
    intro i a j
    exact Fin.elim0 j
  simpa [hE, ApplyGate, Qatlib.Foundations.PureStateMath.Inner] using
    poisson_selected_safe_inner rho h0 h1 select psi phi hpsi hphi

-- Empty visible space also needs no positivity or nonempty-space assumption.
example {N n : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin 0 → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin 0 × (Fin n → Fin (N + 2)))) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi phi - (2 * (rho : ℂ) ^ 2) *
        Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi) := by
  apply poisson_selected_safe_inner rho h0 h1 select psi phi
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

-- Two actual selectable coordinates plus a fixed visible reference.
private def fixtureSelect (i : Fin 3) : Option (Fin 2) :=
  if i = 0 then some 0 else if i = 1 then some 1 else none

private def fixtureEmpty : Fin 2 → Fin 3 := fun _ => 0

private def fixtureFirst : Fin 2 → Fin 3 := fun j => if j = 0 then 1 else 0

private theorem fixtureFirst_ne_empty : fixtureFirst ≠ fixtureEmpty := by
  intro he
  have h := congrFun he 0
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureFirst, fixtureEmpty] at h

private noncomputable def fixtureState (u v : Fin 3 → ℂ) :
    Qatlib.Foundations.PureStateMath.QState (Fin 3 × (Fin 2 → Fin 3)) :=
  fun x => if x.2 = fixtureEmpty then u x.1
    else if x.2 = fixtureFirst then v x.1 else 0

private theorem fixture_noWrap (u v : Fin 3 → ℂ) :
    PoissonNoWrap (N := 1) (fixtureState u v) := by
  intro i a j hj
  have hempty : a ≠ fixtureEmpty := by
    intro he
    rw [he] at hj
    norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureEmpty, Fin.ext_iff] at hj
  have hfirst : a ≠ fixtureFirst := by
    intro he
    rw [he] at hj
    fin_cases j <;> norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureFirst, Fin.ext_iff] at hj
  simp [fixtureState, hempty, hfirst]

private noncomputable def fixturePsi : Qatlib.Foundations.PureStateMath.QState (Fin 3 × (Fin 2 → Fin 3)) :=
  fixtureState
    (fun i => if i = 0 then 1 else if i = 1 then Complex.I else 2 - Complex.I)
    (fun i => if i = 0 then 1 + Complex.I else if i = 1 then 2 - Complex.I else Complex.I)

private noncomputable def fixturePhi : Qatlib.Foundations.PureStateMath.QState (Fin 3 × (Fin 2 → Fin 3)) :=
  fixtureState
    (fun i => if i = 0 then Complex.I else if i = 1 then 1 + Complex.I else 3 * Complex.I)
    (fun i => if i = 0 then 2 + Complex.I else if i = 1 then -Complex.I else 1)

private theorem fixturePsi_noWrap : PoissonNoWrap (N := 1) fixturePsi :=
  fixture_noWrap _ _

private theorem fixturePhi_noWrap : PoissonNoWrap (N := 1) fixturePhi :=
  fixture_noWrap _ _

private theorem fixture_inner (u v u' v' : Fin 3 → ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (fixtureState u v) (fixtureState u' v') =
      (∑ i, star (u i) * u' i) + (∑ i, star (v i) * v' i) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  have hterm (i : Fin 3) (a : Fin 2 → Fin 3) :
      star (fixtureState u v (i, a)) * fixtureState u' v' (i, a) =
      (if a = fixtureEmpty then star (u i) * u' i else 0) +
        (if a = fixtureFirst then star (v i) * v' i else 0) := by
    by_cases ha : a = fixtureEmpty
    · subst a
      simp [fixtureState, Ne.symm fixtureFirst_ne_empty]
    · by_cases hb : a = fixtureFirst
      · subst a
        simp [fixtureState, fixtureFirst_ne_empty]
      · simp [fixtureState, ha, hb]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem fixture_inner_value :
    Qatlib.Foundations.PureStateMath.Inner fixturePsi fixturePhi = 2 + 2 * Complex.I := by
  unfold fixturePsi fixturePhi
  rw [fixture_inner]
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, Fin.sum_univ_succ, Complex.star_def, mul_add, add_mul, mul_sub, sub_mul]
  ring_nf
  norm_num
  ring

private theorem fixture_projectedPhi :
    ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi =
      fixtureState
        (fun i => if i = 0 then Complex.I else if i = 1 then 1 + Complex.I else 0)
        (fun i => if i = 1 then -Complex.I else 0) := by
  funext x
  rcases x with ⟨i, a⟩
  simp only [ApplyGate, poissonEmptySelected, Matrix.mulVec_diagonal]
  by_cases ha : a = fixtureEmpty
  · subst a
    fin_cases i <;>
      norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureSelect, fixturePhi, fixtureState, fixtureEmpty]
  · by_cases hb : a = fixtureFirst
    · subst a
      fin_cases i <;>
        norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureSelect, fixturePhi, fixtureState,
          fixtureFirst_ne_empty, fixtureFirst]
    · simp [fixturePhi, fixtureState, ha, hb]

private theorem fixture_empty_inner_value :
    Qatlib.Foundations.PureStateMath.Inner fixturePsi (ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi) =
      2 - 2 * Complex.I := by
  rw [fixture_projectedPhi]
  unfold fixturePsi
  rw [fixture_inner]
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, Fin.sum_univ_succ, Complex.star_def, mul_add, add_mul, mul_sub, sub_mul]; ring

example : fixtureSelect 0 = some 0 ∧ fixtureSelect 1 = some 1 ∧ fixtureSelect 2 = none := by
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixtureSelect]

-- Nonreal amplitudes in distinct table slices are literal values, not support certificates.
example : fixturePsi (1, fixtureEmpty) = Complex.I := by
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixturePsi, fixtureState]

example : fixturePhi (2, fixtureEmpty) = 3 * Complex.I := by
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, fixturePhi, fixtureState]

example :
    ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi (0, fixtureFirst) = 0 := by
  simp [ApplyGate, poissonEmptySelected, Matrix.mulVec_diagonal, fixtureSelect, fixtureFirst]

example :
    ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi (1, fixtureFirst) =
      -Complex.I := by
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, ApplyGate, poissonEmptySelected, Matrix.mulVec_diagonal,
    fixtureSelect, fixturePhi, fixtureState, fixtureFirst_ne_empty, fixtureFirst]

example :
    ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi (2, fixtureEmpty) = 0 := by
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, ApplyGate, poissonEmptySelected, Matrix.mulVec_diagonal, fixtureSelect]

example :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (-(3 / 5)))) fixturePsi)
      (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (3 / 5))) fixturePhi) =
      Qatlib.Foundations.PureStateMath.Inner fixturePsi fixturePhi - (18 / 25 : ℂ) *
        Qatlib.Foundations.PureStateMath.Inner fixturePsi (ApplyGate (poissonEmptySelected (N := 1) fixtureSelect) fixturePhi) := by
  have hfactor : 2 * ((3 / 5 : ℝ) : ℂ) ^ 2 = (18 / 25 : ℂ) := by norm_num
  simpa only [hfactor] using
    poisson_selected_safe_inner (3 / 5) (by norm_num) (by norm_num)
      fixtureSelect fixturePsi fixturePhi fixturePsi_noWrap fixturePhi_noWrap

-- The same nonreal, entangled fixture has a separately computed complex cross value.
example :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (-(3 / 5)))) fixturePsi)
      (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (3 / 5))) fixturePhi) =
      (14 / 25 : ℂ) + (86 / 25 : ℂ) * Complex.I := by
  have hfactor : 2 * ((3 / 5 : ℝ) : ℂ) ^ 2 = (18 / 25 : ℂ) := by norm_num
  calc
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (-(3 / 5)))) fixturePsi)
        (ApplyGate (poissonSelectedClock fixtureSelect (poissonClock 1 (3 / 5))) fixturePhi) =
        (2 + 2 * Complex.I) - (18 / 25 : ℂ) * (2 - 2 * Complex.I) := by
      simpa only [hfactor, fixture_inner_value, fixture_empty_inner_value] using
        poisson_selected_safe_inner (3 / 5) (by norm_num) (by norm_num)
          fixtureSelect fixturePsi fixturePhi fixturePsi_noWrap fixturePhi_noWrap
    _ = (14 / 25 : ℂ) + (86 / 25 : ℂ) * Complex.I := by ring

-- The last column is an excluded input, already for N = 0.
example : ¬ PoissonNoWrap (N := 0) (n := 1) (d := 1)
    (Qatlib.Foundations.PureStateMath.Ket ((0 : Fin 1), fun _ : Fin 1 => Fin.last 1)) := by
  intro h
  have hz := h 0 (fun _ : Fin 1 => Fin.last 1) 0 rfl
  simp [Qatlib.Foundations.PureStateMath.Ket] at hz

private theorem boundary_cross :
    ((poissonClock 0 (-(3 / 5))).conjTranspose * poissonClock 0 (3 / 5))
      0 (Fin.last 1) = (-24 / 25 : ℂ) := by
  have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hsqrtneg : Real.sqrt (1 - (-(3 / 5 : ℝ)) ^ 2) = 4 / 5 := by
    simpa only [neg_sq] using hsqrt
  have hs16 : Real.sqrt 16 = 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hs25 : Real.sqrt 25 = 5 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    poissonClock, hsqrt, hsqrtneg, hs16, hs25, Complex.star_def]

example :
    (poissonClock 0 (-(3 / 5))).conjTranspose * poissonClock 0 (3 / 5) ≠
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - (18 / 25 : ℂ) •
        Matrix.diagonal (fun k : Fin 2 => if k = 0 then 1 else 0) := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 (Fin.last 1)) h
  dsimp only at he
  rw [boundary_cross] at he
  norm_num [fin3_two_ne_one, fin3_two_ne_zero, map_ofNat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply] at he

#print axioms poisson_empty_selected_projector
#print axioms poissonClock_safe_cross_entry
#print axioms poisson_selected_safe_inner

end Qatlib.Tests.PoissonSafeDefectRegression
