import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralGrandKraus
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
/-! Actual finite mass quotients for a classical grand source. These are
mathematical return-value semantics, not a proof of Boolean DAG execution or
physical tree synthesis. Preimage soundness/unique completeness and numerical
access accuracy are classical premises; no quantum-output certificate is input.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}

structure GrandSlots (G : GrandRepresentation S κ) (s : ℕ) where
  lookup : Fin n → Fin κ → Fin s → Option (Fin n)
  sound : ∀ a r j x, lookup a r j = some x → G.image r x = a
  complete : ∀ r x, ∃! j, lookup (G.image r x) r j = some x

variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

theorem GrandSlots.unique (a : Fin n) (r : Fin κ) (j k : Fin s) (x : Fin n)
    (hj : P.lookup a r j = some x) (hk : P.lookup a r k = some x) : j = k := by
  have hx := P.sound a r j x hj
  obtain ⟨i, hi, hu⟩ := P.complete r x
  rw [hx] at hi hu
  exact (hu j hj).trans (hu k hk).symm

theorem GrandSlots.sum_hits (a : Fin n) (r : Fin κ) (x : Fin n) (w : ℝ) :
    (∑ j, if P.lookup a r j = some x then w else 0) =
      if G.image r x = a then w else 0 := by
  classical
  by_cases hx : G.image r x = a
  · obtain ⟨j, hj, _⟩ := P.complete r x
    rw [hx] at hj
    rw [if_pos hx, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      rw [if_neg]
      intro hk
      exact hkj (GrandSlots.unique G P a r k j x hk hj)
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    exact hx (P.sound a r j x hj)

theorem GrandSlots.sum_values (a : Fin n) (r : Fin κ) (w : Fin n → ℝ) :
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
  exact Finset.sum_congr rfl (fun x _ => GrandSlots.sum_hits G P a r x (w x))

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

theorem originalSlotWeight_sum (a : Fin n) :
    ∑ i, originalSlotWeight G π P a i = 1 := by
  classical
  unfold originalSlotWeight
  rw [Fintype.sum_prod_type]
  simp_rw [GrandSlots.sum_values G P]
  have he (r : Fin κ) (x : Fin n) :
      (if G.image r x = a then G.probability r*π.prob x/π.prob a else 0) =
      (if G.image r x = a then G.probability r else 0)*π.prob x/π.prob a := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← grand_kernel G]
  rw [π.stationary a]
  exact div_self (ne_of_gt (π.positive a))

/-- Finite unsigned return fields of the two numerical source programs. -/
structure GrandNumericalFields (n κ : ℕ) where
  probability : Fin κ → ℕ × ℕ
  ratio : Fin n → Fin n → ℕ × ℕ

/-- Same finite data-flow as the compiler: clip p, mask invalid/zero slots,
use safe ratio(a,a), and let `FiniteWeights.count` clip before Nat.div. -/
def GrandNumericalFields.weightPair (D : GrandNumericalFields n κ)
    (a : Fin n) (i : Fin κ × Fin s) : ℕ × ℕ :=
  let p := D.probability i.1
  let pn := min p.1 p.2
  let v := P.lookup a i.1 i.2
  let active := v.isSome && (pn != 0)
  let x := if active then v.getD a else a
  let d := D.ratio x a
  if active then (pn*d.1, p.2*d.2) else (0,1)

theorem GrandNumericalFields.weightPair_den_pos (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2) (a : Fin n) (i : Fin κ × Fin s) :
    0 < (GrandNumericalFields.weightPair G P D a i).2 := by
  unfold GrandNumericalFields.weightPair
  dsimp only
  split_ifs <;> dsimp
  · exact Nat.mul_pos (hp i.1) (hd _ _)
  · decide

def GrandNumericalFields.slotCount (D : GrandNumericalFields n κ)
    (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s) : ℕ :=
  let d := GrandNumericalFields.weightPair G P D a i
  Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count scale d.1 d.2

theorem slotCount_invalid (D : GrandNumericalFields n κ) (scale : ℕ)
    (a : Fin n) (i : Fin κ × Fin s) (hi : P.lookup a i.1 i.2 = none) :
    GrandNumericalFields.slotCount G P D scale a i = 0 := by
  simp [GrandNumericalFields.slotCount, GrandNumericalFields.weightPair, hi, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count]

noncomputable def GrandNumericalFields.slotValue (D : GrandNumericalFields n κ)
    (a : Fin n) (i : Fin κ × Fin s) : ℝ :=
  let d := GrandNumericalFields.weightPair G P D a i
  Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue d.1 d.2

/-- The coefficient-level same-source consumer. Its target is derived from
original G and stationary law, not supplied normalized weights. The finite
numerator/denominator fields are the actual Nat quotient's inputs. -/
theorem grand_normalized_counts (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1) (a : Fin n) :
    let t := fun i => (GrandNumericalFields.slotCount G P D scale a i : ℝ)/(scale : ℝ)
    let Z := ∑ i, t i
    0 < Z ∧ (∑ i, t i/Z) = 1 ∧ (∀ i, 0 ≤ t i/Z) ∧
      (∑ i, (Real.sqrt (t i/Z)-Real.sqrt (originalSlotWeight G π P a i))^2) ≤
        2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) := by
  simpa [GrandNumericalFields.slotCount, GrandNumericalFields.slotValue,
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.rounded, Fintype.card_prod] using
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.normalized_counts_endpoint
      (fun i => (GrandNumericalFields.weightPair G P D a i).1) (fun i => (GrandNumericalFields.weightPair G P D a i).2)
      scale hs (GrandNumericalFields.weightPair_den_pos G P D hp hd a)
      (originalSlotWeight G π P a) (originalSlotWeight_nonneg G π P a)
      (originalSlotWeight_sum G π P a) alpha (ha a) (by simpa using hsmall)
noncomputable def GrandNumericalFields.normalizedSlot (D : GrandNumericalFields n κ)
    (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s) : ℝ :=
  let t := fun j => (GrandNumericalFields.slotCount G P D scale a j : ℝ)/(scale : ℝ)
  t i/(∑ j, t j)

/-- The original slot amplitude really is the original source Kraus entry at
its returned x. This is not an independently chosen target distribution. -/
theorem originalSlotWeight_sqrt (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n)
    (hx : P.lookup a r j = some x) :
    (Real.sqrt (originalSlotWeight G π P a (r,j)) : ℂ) = seedKraus G π r x a := by
  rw [seedKraus_original_entry, if_pos (P.sound a r j x hx)]
  simp [originalSlotWeight, hx]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
