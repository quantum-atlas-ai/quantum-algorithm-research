import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPairDistance
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-!
Independent complete contracts and concrete consumers for the paired-state
distance identities. The full signatures are stated independently of the source definitions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.PoissonPairDistanceRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

-- The expectations spell out every binder and assumption independently.
private def DistanceIdentityExpected : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {α : Type*}
    (xs : List α) (u v : α → Qatlib.Foundations.PureStateMath.QState I),
    (xs.map (fun x => branchMass (u x - v x))).sum =
      (xs.map (fun x => branchMass (u x))).sum +
        (xs.map (fun x => branchMass (v x))).sum -
          2 * ((xs.map (fun x => Qatlib.Foundations.PureStateMath.Inner (u x) (v x))).sum).re

private def EventDistanceExpected : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {α : Type*}
    (xs : List α) (u v : α → Qatlib.Foundations.PureStateMath.QState I) (pick : α → Bool)
    (_hu : (xs.map (fun x => branchMass (u x))).sum = 1)
    (_hv : (xs.map (fun x => branchMass (v x))).sum = 1),
    |(xs.map (fun x => if pick x then branchMass (u x) else 0)).sum -
        (xs.map (fun x => if pick x then branchMass (v x) else 0)).sum| ≤
      Real.sqrt ((xs.map (fun x => branchMass (u x - v x))).sum)

example : DistanceIdentityExpected := @poisson_pair_distance_identity

example : EventDistanceExpected := @poisson_pair_event_distance

private def scalar (z : ℂ) : Qatlib.Foundations.PureStateMath.QState (Fin 1) := fun _ => z

private theorem mass_scalar (z : ℂ) : branchMass (scalar z) = Complex.normSq z := by
  simp [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar, ← Complex.normSq_eq_norm_sq]

private theorem mass_scalar_sub (z w : ℂ) :
    branchMass (scalar z - scalar w) = Complex.normSq (z - w) := by
  change branchMass (scalar (z - w)) = _
  exact mass_scalar _

-- The record deliberately has no Fintype or DecidableEq instance.
private structure Record where
  selected : Bool
  queries : ℕ
  outcomes : List ℕ

private def live : Record := ⟨true, 7, [2, 0]⟩
private def dead : Record := ⟨false, 99, []⟩
private def repeated : List Record := [live, live, live, live, dead]

private def repeatedU (r : Record) : Qatlib.Foundations.PureStateMath.QState (Fin 1) :=
  if r.selected then scalar (1 / 2) else 0

private def repeatedV (r : Record) : Qatlib.Foundations.PureStateMath.QState (Fin 1) :=
  if r.selected then scalar (Complex.I / 2) else 0

private theorem repeatedU_mass :
    (repeated.map (fun r => branchMass (repeatedU r))).sum = 1 := by
  norm_num [repeated, live, dead, repeatedU, mass_scalar, branchMass,
    Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem repeatedV_mass :
    (repeated.map (fun r => branchMass (repeatedV r))).sum = 1 := by
  norm_num [repeated, live, dead, repeatedV, mass_scalar, branchMass,
    Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

-- Four repeated unnormalized branches each have mass 1/4, and the zero branch
-- carries distinct metadata. The same record event is passed to both sides.
example : branchMass (repeatedU live) = 1 / 4 ∧ branchMass (repeatedU dead) = 0 := by
  norm_num [repeatedU, live, dead, mass_scalar, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb,
    scalar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

example :
    (repeated.map (fun r => branchMass (repeatedU r - repeatedV r))).sum = 2 := by
  norm_num [repeated, live, dead, repeatedU, repeatedV, mass_scalar_sub,
    branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar, Pi.sub_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

example :
    |(repeated.map (fun r => if r.selected then branchMass (repeatedU r) else 0)).sum -
        (repeated.map (fun r => if r.selected then branchMass (repeatedV r) else 0)).sum| ≤
      Real.sqrt ((repeated.map (fun r => branchMass (repeatedU r - repeatedV r))).sum) :=
  poisson_pair_event_distance repeated repeatedU repeatedV (fun r => r.selected)
    repeatedU_mass repeatedV_mass

-- Disjoint support among list records: the event difference is one and the
-- squared vector distance is two.
private def disjointU (b : Bool) : Qatlib.Foundations.PureStateMath.QState (Fin 1) := if b then scalar 1 else 0
private def disjointV (b : Bool) : Qatlib.Foundations.PureStateMath.QState (Fin 1) := if b then 0 else scalar 1

example :
    |([true, false].map (fun b => if b then branchMass (disjointU b) else 0)).sum -
        ([true, false].map (fun b => if b then branchMass (disjointV b) else 0)).sum| = 1 ∧
      ([true, false].map (fun b => branchMass (disjointU b - disjointV b))).sum = 2 := by
  norm_num [disjointU, disjointV, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar,
    Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

example :
    |([true, false].map (fun b => if b then branchMass (disjointU b) else 0)).sum -
        ([true, false].map (fun b => if b then branchMass (disjointV b) else 0)).sum| ≤
      Real.sqrt (([true, false].map (fun b => branchMass (disjointU b - disjointV b))).sum) := by
  apply poisson_pair_event_distance [true, false] disjointU disjointV (fun b => b)
  · norm_num [disjointU, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar]
  · norm_num [disjointV, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar]

-- A nonreal relative phase contributes through the real part of the overlap,
-- rather than its modulus: overlap i, squared distance two.
example : Qatlib.Foundations.PureStateMath.Inner (scalar 1) (scalar Complex.I) = Complex.I := by
  simp [inner_apply, scalar]

example :
    ([()].map (fun _ => branchMass (scalar 1 - scalar Complex.I))).sum = 2 := by
  norm_num [mass_scalar_sub, Complex.normSq_apply]

example :
    ([()].map (fun _ => branchMass (scalar 1 - scalar Complex.I))).sum =
      ([()].map (fun _ => branchMass (scalar 1))).sum +
        ([()].map (fun _ => branchMass (scalar Complex.I))).sum -
          2 * (([()].map (fun _ => Qatlib.Foundations.PureStateMath.Inner (scalar 1) (scalar Complex.I))).sum).re :=
  poisson_pair_distance_identity [()] (fun _ => scalar 1) (fun _ => scalar Complex.I)

-- A nonzero event difference close to the constant-one bound, with nonreal
-- amplitudes in one record: event difference 7/25, squared distance 2/25.
private def closeU (b : Bool) : Qatlib.Foundations.PureStateMath.QState (Fin 1) :=
  scalar (if b then 3 / 5 else (4 / 5) * Complex.I)

private def closeV (b : Bool) : Qatlib.Foundations.PureStateMath.QState (Fin 1) :=
  scalar (if b then 4 / 5 else (3 / 5) * Complex.I)

example :
    |([true, false].map (fun b => if b then branchMass (closeU b) else 0)).sum -
        ([true, false].map (fun b => if b then branchMass (closeV b) else 0)).sum| = 7 / 25 ∧
      ([true, false].map (fun b => branchMass (closeU b - closeV b))).sum = 2 / 25 := by
  norm_num [closeU, closeV, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, scalar,
    Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

example :
    |([true, false].map (fun b => if b then branchMass (closeU b) else 0)).sum -
        ([true, false].map (fun b => if b then branchMass (closeV b) else 0)).sum| ≤
      Real.sqrt (([true, false].map (fun b => branchMass (closeU b - closeV b))).sum) := by
  apply poisson_pair_event_distance [true, false] closeU closeV (fun b => b)
  · norm_num [closeU, mass_scalar, Complex.normSq_apply]
  · norm_num [closeV, mass_scalar, Complex.normSq_apply]

-- Empty lists and empty registers impose no extra nonemptiness assumptions on
-- the algebraic identity. Zero states and their repeated occurrences remain.
example {α : Type*} (u v : α → Qatlib.Foundations.PureStateMath.QState (Fin 0)) (xs : List α) :
    (xs.map (fun x => branchMass (u x - v x))).sum =
      (xs.map (fun x => branchMass (u x))).sum +
        (xs.map (fun x => branchMass (v x))).sum -
          2 * ((xs.map (fun x => Qatlib.Foundations.PureStateMath.Inner (u x) (v x))).sum).re :=
  poisson_pair_distance_identity xs u v

example {I : Type*} [Fintype I] [DecidableEq I] {α : Type*}
    (u v : α → Qatlib.Foundations.PureStateMath.QState I) :
    (([] : List α).map (fun x => branchMass (u x - v x))).sum =
      (([] : List α).map (fun x => branchMass (u x))).sum +
        (([] : List α).map (fun x => branchMass (v x))).sum -
          2 * ((([] : List α).map (fun x => Qatlib.Foundations.PureStateMath.Inner (u x) (v x))).sum).re :=
  poisson_pair_distance_identity [] u v

example :
    ([(), ()].map (fun _ => branchMass ((0 : Qatlib.Foundations.PureStateMath.QState (Fin 1)) - 0))).sum = 0 := by
  simp [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poisson_pair_distance_identity
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poisson_pair_event_distance

end Qatlib.Tests.PoissonPairDistanceRegression

end
