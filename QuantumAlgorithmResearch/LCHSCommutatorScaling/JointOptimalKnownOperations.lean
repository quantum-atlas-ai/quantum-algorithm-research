module

public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Program

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

@[expose] public section

/-!

# Known-operation cost in finite adaptive source protocols
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open scoped BigOperators Classical ComplexOrder

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations

/-- The optional paid support receipt of each actual fixed instrument.
A pure classical step has no receipt. A charged ancillary operation may
have an empty data support. -/
def KnownOperationSupports (V : Type*) {D R : ℕ} : Program D R → Type _
  | .halt => PUnit
  | .query _ next => KnownOperationSupports V next
  | .measure _ next => Option (Finset V) × (∀ o, KnownOperationSupports V (next o))
  | .support _ next => ∀ o, KnownOperationSupports V (next o)

/-- The paid supports on a particular execution path, in execution order. -/
def supportsOnPath {V : Type*} {D R : ℕ} :
    (P : Program D R) → KnownOperationSupports V P → Path P → List (Finset V)
  | .halt, _, _ => []
  | .query _ next, A, p => supportsOnPath next A p
  | .measure _ next, A, p => A.1.toList ++ supportsOnPath (next p.1) (A.2 p.1) p.2
  | .support _ next, A, p => supportsOnPath (next p.1) (A p.1) p.2

/-- The set of coordinates touched by at least one charged operation. -/
def touchedCoordinates {V : Type*} [DecidableEq V] : List (Finset V) → Finset V
  | [] => ∅
  | s :: l => s ∪ touchedCoordinates l

/-- On every untouched instrument, each actual branch map commutes with
the alternative source channel. This property can be checked per instrument. -/
def CoordinateLocality {V : Type*} [DecidableEq V] {D R : ℕ}
    (Q : QuantumChannel D D) (j : V) : (P : Program D R) → KnownOperationSupports V P → Prop
  | .halt, _ => True
  | .query _ next, A => CoordinateLocality Q j next A
  | .measure I next, A =>
      (j ∉ A.1.getD ∅ → ∀ o X, I.branch o (Q.map X) = Q.map (I.branch o X)) ∧
        ∀ o, CoordinateLocality Q j (next o) (A.2 o)
  | .support _ next, A => ∀ o, CoordinateLocality Q j (next o) (A o)

private theorem untouched_path_commutes_and_agrees {V : Type*} [DecidableEq V]
    {D R : ℕ} (Q : QuantumChannel D D) (O O₀ : Bool → QuantumChannel D D)
    (hsource : ∀ mode X, (O mode).map X = Q.map ((O₀ mode).map X))
    (hcomm : ∀ mode X, (O₀ mode).map (Q.map X) = Q.map ((O₀ mode).map X))
    (S : ℝ → Fin R) (j : V)
    (observe : Operator D → ℝ) (hinv : ∀ X, observe (Q.map X) = observe X)
    (P : Program D R) (A : KnownOperationSupports V P) (p : Path P)
    (hlocal : CoordinateLocality Q j P A)
    (hmiss : j ∉ touchedCoordinates (supportsOnPath P A p)) :
    (∀ X, pathMap O₀ S P p (Q.map X) =
      Q.map (pathMap O₀ S P p X)) ∧
    (∀ X, observe (pathMap O S P p X) =
      observe (pathMap O₀ S P p X)) := by
  induction P with
  | halt => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | query mode next ih =>
    simp only [CoordinateLocality] at hlocal
    simp only [supportsOnPath] at hmiss
    have ht := ih A p hlocal hmiss
    constructor
    · intro X
      change pathMap O₀ S next p ((O₀ mode).map (Q.map X)) =
        Q.map (pathMap O₀ S next p ((O₀ mode).map X))
      rw [hcomm mode, ht.1]
    · intro X
      change observe (pathMap O S next p ((O mode).map X)) =
        observe (pathMap O₀ S next p ((O₀ mode).map X))
      rw [hsource mode, ht.2, ht.1, hinv]
  | measure I next ih =>
    simp only [CoordinateLocality] at hlocal
    have hm : j ∉ A.1.getD ∅ ∧
        j ∉ touchedCoordinates (supportsOnPath (next p.1) (A.2 p.1) p.2) := by
      cases ha : A.1 <;>
        simpa [supportsOnPath, ha, Option.toList, Option.getD, touchedCoordinates, not_or] using hmiss
    have ht := ih p.1 (A.2 p.1) p.2 (hlocal.2 p.1) hm.2
    constructor
    · intro X
      change pathMap O₀ S (next p.1) p.2 (I.branch p.1 (Q.map X)) =
        Q.map (pathMap O₀ S (next p.1) p.2 (I.branch p.1 X))
      rw [hlocal.1 hm.1 p.1, ht.1]
    · intro X
      exact ht.2 (I.branch p.1 X)
  | support a next ih =>
    simp only [CoordinateLocality] at hlocal
    simp only [supportsOnPath] at hmiss
    have ht := ih p.1 (A p.1) p.2 (hlocal p.1) hmiss
    constructor
    · intro X
      by_cases hp : p.1 = S a
      · simp only [pathMap_support_apply, hp, if_true, ht.1]
      · simp only [pathMap_support_apply, hp, if_false, map_zero]
    · intro X
      by_cases hp : p.1 = S a
      · simp only [pathMap_support_apply, hp, if_true, ht.2]
      · simp only [pathMap_support_apply, hp, if_false]

/-- An invariant readout agrees on untouched paths when each alternative
query adds a commuting local channel to its corresponding baseline query. -/
theorem untouched_path_readout_for {V : Type*} [DecidableEq V] {D R : ℕ}
    (Q : QuantumChannel D D) (O O₀ : Bool → QuantumChannel D D)
    (hsource : ∀ mode X, (O mode).map X = Q.map ((O₀ mode).map X))
    (hcomm : ∀ mode X, (O₀ mode).map (Q.map X) = Q.map ((O₀ mode).map X))
    (S : ℝ → Fin R) (j : V)
    (observe : Operator D → ℝ) (hinv : ∀ X, observe (Q.map X) = observe X)
    (P : Program D R) (A : KnownOperationSupports V P) (p : Path P)
    (hlocal : CoordinateLocality Q j P A)
    (hmiss : j ∉ touchedCoordinates (supportsOnPath P A p)) (ρ : Operator D) :
    observe (pathMap O S P p ρ) = observe (pathMap O₀ S P p ρ) :=
  (untouched_path_commutes_and_agrees Q O O₀ hsource hcomm S j observe hinv P A p hlocal hmiss).2 ρ

/-- An invariant readout agrees on every untouched path, for any common initial
operator. Both oracle directions use the same alternative channel. -/
theorem untouched_path_readout {V : Type*} [DecidableEq V] {D R : ℕ}
    (Q : QuantumChannel D D) (S : ℝ → Fin R) (j : V)
    (observe : Operator D → ℝ) (hinv : ∀ X, observe (Q.map X) = observe X)
    (P : Program D R) (A : KnownOperationSupports V P) (p : Path P)
    (hlocal : CoordinateLocality Q j P A)
    (hmiss : j ∉ touchedCoordinates (supportsOnPath P A p)) (ρ : Operator D) :
    observe (pathMap (fun _ => Q) S P p ρ) =
      observe (pathMap (fun _ => QuantumChannel.id D) S P p ρ) :=
  untouched_path_readout_for Q (fun _ => Q) (fun _ => QuantumChannel.id D)
    (fun _ _ => rfl) (fun _ _ => rfl) S j observe hinv P A p hlocal hmiss ρ

private theorem card_touchedCoordinates_le {V : Type*} [DecidableEq V]
    (l : List (Finset V)) (b : ℕ) (hb : ∀ s ∈ l, s.card ≤ b) :
    (touchedCoordinates l).card ≤ b * l.length := by
  induction l with
  | nil => simp [touchedCoordinates]
  | cons s l ih =>
    have hs := hb s (by simp)
    have hl := ih (fun t ht => hb t (by simp [ht]))
    calc
      _ ≤ s.card + (touchedCoordinates l).card := Finset.card_union_le _ _
      _ ≤ b + b * l.length := Nat.add_le_add hs hl
      _ = _ := by simp [Nat.mul_succ, Nat.add_comm]

/-- The expected number of paid known instrument calls under the specified
baseline channels, including zero-mass paths in the finite sum. -/
noncomputable def expectedKnownOperationsFor {V : Type*} {D R : ℕ}
    (O₀ : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (A : KnownOperationSupports V P) (ρ : Operator D) : ℝ :=
  ∑ p : Path P, ((supportsOnPath P A p).length : ℝ) *
    (Matrix.trace (pathMap O₀ S P p ρ)).re

/-- The expected paid known-operation count on the identity-source run. -/
noncomputable def expectedKnownOperations {V : Type*} {D R : ℕ}
    (S : ℝ → Fin R) (P : Program D R) (A : KnownOperationSupports V P)
    (ρ : Operator D) : ℝ :=
  expectedKnownOperationsFor (fun _ => QuantumChannel.id D) S P A ρ

/-- A uniform gap between centered success-weighted readouts forces known
operations on the baseline execution. Locality and source invariance imply
both untouched readout agreement and equality of the total touched masses. -/
theorem expectedKnownOperations_of_readout_gap_for {V : Type*} [Fintype V] [DecidableEq V]
    {D R : ℕ} (Q : V → QuantumChannel D D) (O₀ : Bool → QuantumChannel D D)
    (O : V → Bool → QuantumChannel D D)
    (hsource : ∀ j mode X, (O j mode).map X = (Q j).map ((O₀ mode).map X))
    (hcomm : ∀ j mode X, (O₀ mode).map ((Q j).map X) = (Q j).map ((O₀ mode).map X))
    (S : ℝ → Fin R)
    (P : Program D R) (A : KnownOperationSupports V P) (ρ : Operator D)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (b : ℕ) (hb : ∀ p s, s ∈ supportsOnPath P A p → s.card ≤ b)
    (hlocal : ∀ j, CoordinateLocality (Q j) j P A)
    (observe : V → Path P → Operator D → ℝ)
    (hinv : ∀ j p X, observe j p ((Q j).map X) = observe j p X)
    (α β : V → ℝ) (width gap : ℝ) (hwidth : 0 ≤ width) (hspan : ∀ j, β j - α j = width)
    (hbase : ∀ j p, α j * (Matrix.trace (pathMap O₀ S P p ρ)).re ≤
      observe j p (pathMap O₀ S P p ρ))
    (halt : ∀ j p, observe j p (pathMap (O j) S P p ρ) ≤
      β j * (Matrix.trace (pathMap (O j) S P p ρ)).re)
    (hgap : ∀ j, gap ≤
      (∑ p : Path P, observe j p (pathMap (O j) S P p ρ)) -
      ∑ p : Path P, observe j p (pathMap O₀ S P p ρ)) :
    (Fintype.card V : ℝ) * gap ≤ width * (b : ℝ) * expectedKnownOperationsFor O₀ S P A ρ := by
  classical
  let U (p : Path P) := touchedCoordinates (supportsOnPath P A p)
  let base := pathLaw O₀ S P ρ hρ htrace
  let alt (j : V) := pathLaw (O j) S P ρ hρ htrace
  let g (j : V) (p : Path P) :=
    observe j p (pathMap (O j) S P p ρ) -
      observe j p (pathMap O₀ S P p ρ)
  have htouch (j : V) : gap ≤ width * ∑ p : Path P, if j ∈ U p then base.prob p else 0 := by
    let E := Finset.univ.filter (fun p => j ∈ U p)
    have hn (p : Path P) (hp : p ∈ Eᶜ) : j ∉ U p := by simpa [E] using hp
    have hmiss :
        ∑ p ∈ Eᶜ, (alt j).prob p = ∑ p ∈ Eᶜ, base.prob p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact untouched_path_readout_for (Q j) (O j) O₀ (hsource j) (hcomm j) S j (fun X => (Matrix.trace X).re)
        (fun X => congrArg Complex.re ((Q j).tracePreserving X)) P A p (hlocal j) (hn p hp) ρ
    have heq : ∑ p ∈ E, (alt j).prob p = ∑ p ∈ E, base.prob p := by
      have h₁ := Finset.sum_add_sum_compl (s := E) (f := (alt j).prob)
      have h₀ := Finset.sum_add_sum_compl (s := E) (f := base.prob)
      rw [(alt j).sum_one, hmiss] at h₁
      rw [base.sum_one] at h₀
      linarith
    have hzero : ∑ p ∈ Eᶜ, g j p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact sub_eq_zero.mpr (untouched_path_readout_for (Q j) (O j) O₀ (hsource j) (hcomm j) S j (observe j p) (hinv j p)
        P A p (hlocal j) (hn p hp) ρ)
    have hsplit := Finset.sum_add_sum_compl (s := E) (f := g j)
    rw [hzero, add_zero] at hsplit
    calc
      gap ≤ ∑ p : Path P, g j p := by
        simpa only [g, Finset.sum_sub_distrib] using hgap j
      _ = ∑ p ∈ E, g j p := hsplit.symm
      _ ≤ ∑ p ∈ E, (β j * (alt j).prob p - α j * base.prob p) :=
        Finset.sum_le_sum (fun p _ => sub_le_sub (halt j p) (hbase j p))
      _ = width * (∑ p ∈ E, base.prob p) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, heq, ← sub_mul, hspan]
      _ = _ := by simp only [E, Finset.sum_filter]
  have hcount (p : Path P) :
      (∑ j : V, if j ∈ U p then base.prob p else 0) ≤
        (b : ℝ) * (((supportsOnPath P A p).length : ℝ) * base.prob p) := by
    have hcard : ((U p).card : ℝ) ≤ (b : ℝ) * ((supportsOnPath P A p).length : ℝ) := by
      exact_mod_cast card_touchedCoordinates_le (supportsOnPath P A p) b (hb p)
    calc
      _ = ∑ _j ∈ Finset.univ.filter (fun j => j ∈ U p), base.prob p := by
        rw [Finset.sum_filter]
      _ = ∑ _j ∈ U p, base.prob p := by
        congr 1
        ext j
        simp
      _ = ((U p).card : ℝ) * base.prob p := by simp [nsmul_eq_mul]
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (base.nonneg p)
  calc
    _ = ∑ _j : V, gap := by simp [nsmul_eq_mul]
    _ ≤ ∑ j : V, width * (∑ p : Path P, if j ∈ U p then base.prob p else 0) :=
      Finset.sum_le_sum (fun j _ => htouch j)
    _ = width * (∑ p : Path P, ∑ j : V, if j ∈ U p then base.prob p else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ width * (∑ p : Path P, (b : ℝ) *
        (((supportsOnPath P A p).length : ℝ) * base.prob p)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hcount p)) hwidth
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc] <;> rfl

/-- The readout-gap lower bound on the identity-source run. -/
theorem expectedKnownOperations_of_readout_gap {V : Type*} [Fintype V] [DecidableEq V]
    {D R : ℕ} (Q : V → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (A : KnownOperationSupports V P) (ρ : Operator D)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (b : ℕ) (hb : ∀ p s, s ∈ supportsOnPath P A p → s.card ≤ b)
    (hlocal : ∀ j, CoordinateLocality (Q j) j P A)
    (observe : V → Path P → Operator D → ℝ)
    (hinv : ∀ j p X, observe j p ((Q j).map X) = observe j p X)
    (α β : V → ℝ) (width gap : ℝ) (hwidth : 0 ≤ width) (hspan : ∀ j, β j - α j = width)
    (hbase : ∀ j p, α j * (Matrix.trace (pathMap (fun _ => QuantumChannel.id D) S P p ρ)).re ≤
      observe j p (pathMap (fun _ => QuantumChannel.id D) S P p ρ))
    (halt : ∀ j p, observe j p (pathMap (fun _ => Q j) S P p ρ) ≤
      β j * (Matrix.trace (pathMap (fun _ => Q j) S P p ρ)).re)
    (hgap : ∀ j, gap ≤
      (∑ p : Path P, observe j p (pathMap (fun _ => Q j) S P p ρ)) -
      ∑ p : Path P, observe j p (pathMap (fun _ => QuantumChannel.id D) S P p ρ)) :
    (Fintype.card V : ℝ) * gap ≤ width * (b : ℝ) * expectedKnownOperations S P A ρ :=
  expectedKnownOperations_of_readout_gap_for Q (fun _ => QuantumChannel.id D) (fun j _ => Q j)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) S P A ρ hρ htrace b hb hlocal
    observe hinv α β width gap hwidth hspan hbase halt hgap

end QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
