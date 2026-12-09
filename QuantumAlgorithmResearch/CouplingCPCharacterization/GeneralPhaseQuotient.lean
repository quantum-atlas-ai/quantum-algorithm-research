import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralIncrement
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralTranslation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite
/-!
# The actual integer phase quotient of a general source

The lattice is an additive subgroup over the integers. In particular no
real span, saturation, or discarded real-dependent relation replaces it.
The common increment law below consumes the quotient of this very lattice.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The zero-sum integer lattice, before quotienting support relations. -/
def rootLattice (Ω : Type*) [Fintype Ω] : AddSubgroup (Ω → ℤ) where
  carrier := {v | ∑ x, v x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ x, v x = 0 at hv
    change ∑ x, w x = 0 at hw
    change ∑ x, (v + w) x = 0
    simp [Finset.sum_add_distrib, hv, hw]
  neg_mem' := by
    intro v hv
    change ∑ x, v x = 0 at hv
    change ∑ x, (-v) x = 0
    simp [Finset.sum_neg_distrib, hv]

/-- The root `e_x-e_o` in the actual zero-sum lattice. -/
def rootVector (o x : Ω) : rootLattice Ω :=
  ⟨fun i => (if i = x then 1 else 0) - (if i = o then 1 else 0), by
    simp [rootLattice, Finset.sum_sub_distrib]⟩

/-- All integer support relations of the original four-index source. -/
def phaseGenerators (S : CouplingSource Ω) (o : Ω) : Set (rootLattice Ω) :=
  {v | ∃ a b x y, 0 < S.coupling a b x y ∧
    v = rootVector o a - rootVector o b - rootVector o x + rootVector o y}

/-- Integer additive closure, without a saturation operation. -/
def phaseLattice (S : CouplingSource Ω) (o : Ω) : AddSubgroup (rootLattice Ω) :=
  AddSubgroup.closure (phaseGenerators S o)

abbrev PhaseQuotient (S : CouplingSource Ω) (o : Ω) :=
  rootLattice Ω ⧸ phaseLattice S o

/-- Canonical source labels, rather than freely supplied quotient data. -/
def phaseLabel (S : CouplingSource Ω) (o x : Ω) : PhaseQuotient S o :=
  QuotientAddGroup.mk' (phaseLattice S o) (rootVector o x)

theorem phaseLabel_support (S : CouplingSource Ω) (o : Ω) :
    SupportRespects S (phaseLabel S o) := by
  intro a b x y h
  have hm : rootVector o a - rootVector o b - rootVector o x + rootVector o y ∈
      phaseLattice S o :=
    AddSubgroup.subset_closure ⟨a, b, x, y, h, rfl⟩
  have hz : (QuotientAddGroup.mk' (phaseLattice S o))
      (rootVector o a - rootVector o b - rootVector o x + rootVector o y) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hm
  simp only [map_add, map_sub] at hz
  change phaseLabel S o a - phaseLabel S o b - phaseLabel S o x + phaseLabel S o y = 0 at hz
  apply sub_eq_zero.mp
  calc
    phaseLabel S o a - phaseLabel S o x - (phaseLabel S o b - phaseLabel S o y) =
        phaseLabel S o a - phaseLabel S o b - phaseLabel S o x + phaseLabel S o y := by abel
    _ = 0 := hz

/-- The original source has a common increment law on its actual integer quotient. -/
theorem phase_increment_law (S : CouplingSource Ω) (o x y : Ω)
    (d : PhaseQuotient S o) :
    incrementMass S (phaseLabel S o) x d =
      incrementMass S (phaseLabel S o) y d :=
  incrementMass_eq S _ (phaseLabel_support S o) x y d

theorem rootVector_base (o : Ω) : rootVector o o = 0 := by
  apply Subtype.ext
  funext i
  simp [rootVector]

theorem rootVector_decomposition (o : Ω) (v : rootLattice Ω) :
    ∑ x, (v : Ω → ℤ) x • rootVector o x = v := by
  have hv : ∑ x, (v : Ω → ℤ) x = 0 := v.property
  apply Subtype.ext
  funext i
  change ((rootLattice Ω).subtype (∑ x, (v : Ω → ℤ) x • rootVector o x)) i = _
  rw [map_sum]
  simp [rootVector, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hv]

theorem phaseLabel_base (S : CouplingSource Ω) (o : Ω) : phaseLabel S o o = 0 := by
  simp [phaseLabel, rootVector_base]

theorem phaseLabel_generates (S : CouplingSource Ω) (o : Ω) :
    AddSubgroup.closure (Set.range (phaseLabel S o)) = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro q
  rcases QuotientAddGroup.mk'_surjective (phaseLattice S o) q with ⟨v, rfl⟩
  have hsum : ∑ x, (v : Ω → ℤ) x • phaseLabel S o x =
      QuotientAddGroup.mk' (phaseLattice S o) v := by
    simp only [phaseLabel, ← map_zsmul, ← map_sum]
    rw [rootVector_decomposition]
  rw [← hsum]
  apply AddSubgroup.sum_mem
  intro x _
  have hx : phaseLabel S o x ∈ AddSubgroup.closure (Set.range (phaseLabel S o)) :=
    AddSubgroup.subset_closure ⟨x, rfl⟩
  exact (AddSubgroup.closure (Set.range (phaseLabel S o))).zsmul_mem hx _

/-- Surjectivity onto the actual integer phase quotient, not its real saturation. -/
theorem phaseLabel_surjective (S : CouplingSource Ω) (o : Ω) (hi : Irreducible S) :
    Function.Surjective (phaseLabel S o) :=
  label_surjective S (phaseLabel S o) o (phaseLabel_support S o) hi
    (phaseLabel_base S o) (phaseLabel_generates S o)

theorem phaseQuotient_finite (S : CouplingSource Ω) (o : Ω) (hi : Irreducible S) :
    Finite (PhaseQuotient S o) :=
  Finite.of_surjective (phaseLabel S o) (phaseLabel_surjective S o hi)

theorem phaseQuotient_card_le (S : CouplingSource Ω) (o : Ω) (hi : Irreducible S) :
    Nat.card (PhaseQuotient S o) ≤ Fintype.card Ω := by
  simpa only [Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_surjective (phaseLabel S o) (phaseLabel_surjective S o hi)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
