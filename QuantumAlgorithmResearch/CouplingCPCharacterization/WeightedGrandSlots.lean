import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandWeights
/-! Bounded partial preimage slots for the original grand source. Every
returned entry is sound and unique, but completeness is required only for
positive-probability seeds. Zero seeds may retain sound partial lists. These
are classical access contracts, not an efficient enumerator or output-state
certificate. The existing all-seed `GrandSlots` contract is unchanged.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
open scoped BigOperators
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}

structure PartialGrandSlots (G : GrandRepresentation S κ) (s : ℕ) where
  lookup : Fin n → Fin κ → Fin s → Option (Fin n)
  sound : ∀ a r j x, lookup a r j = some x → G.image r x = a
  nodup : ∀ a r j k x, lookup a r j = some x → lookup a r k = some x → j = k

structure WeightedGrandSlots (G : GrandRepresentation S κ) (s : ℕ)
    extends PartialGrandSlots G s where
  complete_pos : ∀ r, 0 < G.probability r →
    ∀ x, ∃ j, lookup (G.image r x) r j = some x

/-- The previous all-seed contract supplies the weaker weighted contract
without changing its lookup program or any seed labels. -/
def GrandSlots.toWeighted (G : GrandRepresentation S κ) (P : GrandSlots G s) :
    WeightedGrandSlots G s where
  lookup := P.lookup
  sound := P.sound
  nodup := fun a r j k x hj hk => GrandSlots.unique G P a r j k x hj hk
  complete_pos := fun r _hp x => by
    obtain ⟨j, hj, _⟩ := P.complete r x
    exact ⟨j, hj⟩

namespace WeightedGrandSlots
section PositiveSums
variable (G : GrandRepresentation S κ) (P : WeightedGrandSlots G s)

theorem sum_hits_pos (a : Fin n) (r : Fin κ) (hp : 0 < G.probability r)
    (x : Fin n) (w : ℝ) :
    (∑ j, if P.lookup a r j = some x then w else 0) =
      if G.image r x = a then w else 0 := by
  classical
  by_cases hx : G.image r x = a
  · obtain ⟨j, hj⟩ := P.complete_pos r hp x
    rw [hx] at hj
    rw [if_pos hx, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      rw [if_neg]
      intro hk
      exact hkj (P.nodup a r k j x hk hj)
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    exact hx (P.sound a r j x hj)

theorem sum_values_pos (a : Fin n) (r : Fin κ) (hp : 0 < G.probability r)
    (w : Fin n → ℝ) :
    (∑ j, (P.lookup a r j).elim 0 w) =
      ∑ x, if G.image r x = a then w x else 0 := by
  classical
  have he (j : Fin s) : (P.lookup a r j).elim 0 w =
      ∑ x, if P.lookup a r j = some x then w x else 0 := by
    cases hv : P.lookup a r j with
    | none => simp
    | some x => simp
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => sum_hits_pos G P a r hp x (w x))

end PositiveSums

variable (G : GrandRepresentation S κ) (π : StationaryLaw S)
  (P : WeightedGrandSlots G s)

noncomputable def originalSlotWeight (a : Fin n) (i : Fin κ × Fin s) : ℝ :=
  (P.lookup a i.1 i.2).elim 0 (fun x => G.probability i.1*π.prob x/π.prob a)

theorem originalSlotWeight_nonneg (a : Fin n) (i : Fin κ × Fin s) :
    0 ≤ originalSlotWeight G π P a i := by
  unfold originalSlotWeight
  cases P.lookup a i.1 i.2 with
  | none => exact le_rfl
  | some x =>
    exact div_nonneg (mul_nonneg (G.nonneg i.1) (le_of_lt (π.positive x)))
      (le_of_lt (π.positive a))

/-- All zero-seed terms vanish before completeness is used. In particular,
the finite partial list for a zero seed need not exhaust its image fiber. -/
theorem originalSlotWeight_sum (a : Fin n) :
    ∑ i, originalSlotWeight G π P a i = 1 := by
  classical
  have hv (r : Fin κ) :
      (∑ j, (P.lookup a r j).elim 0 (fun x => G.probability r*π.prob x/π.prob a)) =
        ∑ x, if G.image r x = a then G.probability r*π.prob x/π.prob a else 0 := by
    by_cases hp : 0 < G.probability r
    · exact sum_values_pos G P a r hp (fun x => G.probability r*π.prob x/π.prob a)
    · have hz : G.probability r = 0 :=
        le_antisymm (le_of_not_gt hp) (G.nonneg r)
      have he (j : Fin s) :
          (P.lookup a r j).elim 0 (fun x => G.probability r*π.prob x/π.prob a) = 0 := by
        cases P.lookup a r j <;> simp [hz]
      rw [Finset.sum_congr rfl (fun j _ => he j)]
      simp [hz]
  unfold originalSlotWeight
  rw [Fintype.sum_prod_type]
  simp_rw [hv]
  have he (r : Fin κ) (x : Fin n) :
      (if G.image r x = a then G.probability r*π.prob x/π.prob a else 0) =
        (if G.image r x = a then G.probability r else 0)*π.prob x/π.prob a := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← grand_kernel G]
  rw [π.stationary a]
  exact div_self (ne_of_gt (π.positive a))

theorem originalSlotWeight_sqrt (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n)
    (hx : P.lookup a r j = some x) :
    (Real.sqrt (originalSlotWeight G π P a (r,j)) : ℂ) = seedKraus G π r x a := by
  rw [seedKraus_original_entry, if_pos (P.sound a r j x hx)]
  simp [originalSlotWeight, hx]

end WeightedGrandSlots
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
