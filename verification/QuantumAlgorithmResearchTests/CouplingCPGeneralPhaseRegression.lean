import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseQuotient
import QuantumAlgorithmResearch.CouplingCPCharacterization.Dynamics
/-!
Complete-type consumers of the general source bridges, plus an application
to the existing literal source. No endpoint proposition is assumed as input.
Neither CP nor a supplied finite quotient appears in the finiteness premises.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPGeneralPhase

open QuantumAlgorithmResearch.CouplingCPCharacterization
open General
open scoped BigOperators

example {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B)
    (hs : ∀ a b x y, 0 < S.coupling a b x y →
      label a - label x = label b - label y) (x y : Ω) (d : B) :
    incrementMass S label x d = incrementMass S label y d :=
  incrementMass_eq S label hs x y d

example {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B) (o : Ω)
    (hs : ∀ a b x y, 0 < S.coupling a b x y →
      label a - label x = label b - label y)
    (hi : ∀ x y, Relation.ReflTransGen (fun x a => 0 < S.kernel a x) x y)
    (ho : label o = 0) (hg : AddSubgroup.closure (Set.range label) = ⊤) :
    ∀ d, ∃ x, label x = d :=
  label_surjective S label o hs hi ho hg

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (o : Ω)
    (hi : ∀ x y, Relation.ReflTransGen (fun x a => 0 < S.kernel a x) x y) :
    (∀ d : rootLattice Ω ⧸ phaseLattice S o, ∃ x, phaseLabel S o x = d) ∧
    Finite (rootLattice Ω ⧸ phaseLattice S o) ∧
    Nat.card (rootLattice Ω ⧸ phaseLattice S o) ≤ Fintype.card Ω :=
  ⟨phaseLabel_surjective S o hi, phaseQuotient_finite S o hi,
    phaseQuotient_card_le S o hi⟩

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (o x y : Ω) (d : PhaseQuotient S o) :
    incrementMass S (phaseLabel S o) x d = incrementMass S (phaseLabel S o) y d :=
  phase_increment_law S o x y d

private noncomputable def trineSource (t : ℝ) (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    CouplingSource Point where
  kernel := kernel
  coupling := coupling t
  nonneg := (coupling_legal t hlo hhi).1
  stochastic := by intro x; norm_num [kernel, Fin.sum_univ_succ]
  marginal_left := (coupling_legal t hlo hhi).2.1
  marginal_right := (coupling_legal t hlo hhi).2.2.1
  absorbing := (coupling_legal t hlo hhi).2.2.2.1
  symmetric := (coupling_legal t hlo hhi).2.2.2.2

-- Includes the non-CP range: no quantum positivity is needed for this bound.
example (t : ℝ) (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    Nat.card (PhaseQuotient (trineSource t hlo hhi) 0) ≤ 3 := by
  apply phaseQuotient_card_le
  intro x y
  exact Relation.ReflTransGen.single (by norm_num [trineSource, kernel])

#print axioms incrementMass_eq
#print axioms label_surjective
#print axioms phaseLabel_surjective
#print axioms phaseQuotient_finite
#print axioms phaseQuotient_card_le

end Tests.CouplingCPGeneralPhase
