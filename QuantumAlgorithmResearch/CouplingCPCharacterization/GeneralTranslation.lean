import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralIncrement
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
/-!
# A finite translation factor from the actual coupling marginals

Irreducibility is reachability by positive transitions. A support label whose
values generate an additive group and which is zero at one state is onto.
The target group need not be finite in the hypotheses. This is the classical
finiteness bridge for the integer phase quotient, with no CP assumption.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators

variable {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B]

def Irreducible (S : CouplingSource Ω) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun x a => 0 < S.kernel a x) x y

theorem kernel_nonneg (S : CouplingSource Ω) (a x : Ω) : 0 ≤ S.kernel a x := by
  rw [← S.marginal_left a x x]
  exact Finset.sum_nonneg (fun b _ => S.nonneg a b x x)

theorem incrementMass_pos_iff (S : CouplingSource Ω) (label : Ω → B)
    (x : Ω) (d : B) :
    0 < incrementMass S label x d ↔
      ∃ a, 0 < S.kernel a x ∧ label a - label x = d := by
  classical
  unfold incrementMass
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      split_ifs at ha with h
      · exact ⟨a, ha, h⟩
      · exact (lt_irrefl (0 : ℝ) ha).elim
    · rintro ⟨a, ha, h⟩
      exact ⟨a, by simp [h, ha]⟩
  · intro a _
    split_ifs
    · exact kernel_nonneg S a x
    · exact le_refl 0

/-- The increments actually occurring in the given one-copy source. -/
def positiveIncrements (S : CouplingSource Ω) (label : Ω → B) : Set B :=
  {d | ∃ a x, 0 < S.kernel a x ∧ label a - label x = d}

def incrementSubgroup (S : CouplingSource Ω) (label : Ω → B) : AddSubgroup B :=
  AddSubgroup.closure (positiveIncrements S label)

/-- Translations preserving the entire finite label image, in both directions. -/
def labelStabilizer (label : Ω → B) : AddSubgroup B where
  carrier := {d | ∀ b, b ∈ Set.range label ↔ b + d ∈ Set.range label}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he b
    simpa [add_assoc] using (hd b).trans (he (b + d))
  neg_mem' := by
    intro d hd b
    simpa using (hd (b + -d)).symm

theorem positiveIncrement_mem_stabilizer (S : CouplingSource Ω) (label : Ω → B)
    (h : SupportRespects S label) {d : B} (hd : d ∈ positiveIncrements S label) :
    d ∈ labelStabilizer label := by
  rcases hd with ⟨a, x, ha, hax⟩
  have pos : 0 < incrementMass S label x d :=
    (incrementMass_pos_iff S label x d).mpr ⟨a, ha, hax⟩
  have maps : Set.MapsTo (fun b => b + d) (Set.range label) (Set.range label) := by
    rintro b ⟨y, rfl⟩
    have posy : 0 < incrementMass S label y d := by
      rw [← incrementMass_eq S label h x y d]
      exact pos
    rcases (incrementMass_pos_iff S label y d).mp posy with ⟨c, _, hc⟩
    refine ⟨c, ?_⟩
    calc
      label c = (label c - label y) + label y := by abel
      _ = label y + d := by rw [hc, add_comm]
  have surj : Set.SurjOn (fun b => b + d) (Set.range label) (Set.range label) :=
    ((Set.finite_range label).injOn_iff_bijOn_of_mapsTo maps).mp
      (fun _ _ _ _ heq => add_right_cancel heq) |>.surjOn
  intro b
  constructor
  · exact maps (x := b)
  · intro hb
    rcases surj hb with ⟨c, hc, heq⟩
    exact (add_right_cancel heq) ▸ hc

theorem incrementSubgroup_le_stabilizer (S : CouplingSource Ω) (label : Ω → B)
    (h : SupportRespects S label) :
    incrementSubgroup S label ≤ labelStabilizer label :=
  (AddSubgroup.closure_le _).mpr (fun _ hd => positiveIncrement_mem_stabilizer S label h hd)

theorem reachable_difference_mem (S : CouplingSource Ω) (label : Ω → B)
    {x y : Ω} (h : Relation.ReflTransGen (fun x a => 0 < S.kernel a x) x y) :
    label y - label x ∈ incrementSubgroup S label := by
  induction h with
  | refl => simpa only [sub_self] using (incrementSubgroup S label).zero_mem
  | @tail y z h hyz ih =>
    have step : label z - label y ∈ incrementSubgroup S label :=
      AddSubgroup.subset_closure ⟨z, y, hyz, rfl⟩
    have heq : label z - label x = (label z - label y) + (label y - label x) := by abel
    rw [heq]
    exact (incrementSubgroup S label).add_mem step ih

/-- Frozen generic finiteness bridge, retaining reachability and generation. -/
def TranslationFactorEndpoint : Prop :=
  ∀ (Ω B : Type*) [Fintype Ω] [DecidableEq Ω] [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B) (o : Ω),
    SupportRespects S label → Irreducible S → label o = 0 →
    AddSubgroup.closure (Set.range label) = ⊤ → Function.Surjective label

theorem label_surjective (S : CouplingSource Ω) (label : Ω → B) (o : Ω)
    (hs : SupportRespects S label) (hi : Irreducible S) (ho : label o = 0)
    (hg : AddSubgroup.closure (Set.range label) = ⊤) : Function.Surjective label := by
  have htop : (⊤ : AddSubgroup B) ≤ incrementSubgroup S label := by
    rw [← hg]
    apply (AddSubgroup.closure_le _).mpr
    rintro b ⟨x, rfl⟩
    simpa [ho] using reachable_difference_mem S label (hi o x)
  intro d
  have hd : d ∈ labelStabilizer label :=
    incrementSubgroup_le_stabilizer S label hs (htop (AddSubgroup.mem_top d))
  have hz : (0 : B) ∈ Set.range label := ⟨o, ho⟩
  simpa using (hd 0).mp hz

theorem translation_factor_endpoint : TranslationFactorEndpoint := by
  intro Ω B _ _ _ S label o hs hi ho hg
  exact label_surjective S label o hs hi ho hg

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
