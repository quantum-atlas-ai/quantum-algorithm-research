import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandPrecision
import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandSlots
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
set_option backward.isDefEq.respectTransparency false
/-! The existing finite count arithmetic parameterized only by its actual
lookup table. No completeness, support truncation, new clipping rule or
quantum-output certificate is part of this numerical data flow. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.LookupGrandWeights

set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators Classical

variable {n κ s : ℕ}

/-- The same clip, active mask, safe ratio and inactive (0,1) as the original
finite count implementation, now independent of any completeness contract. -/
def weightPair (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s) : ℕ × ℕ :=
  let p := D.probability i.1
  let pn := min p.1 p.2
  let v := lookup a i.1 i.2
  let active := v.isSome && (pn != 0)
  let x := if active then v.getD a else a
  let d := D.ratio x a
  if active then (pn*d.1,p.2*d.2) else (0,1)

def slotCount (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s) : ℕ :=
  let d := weightPair lookup D a i
  Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count scale d.1 d.2

noncomputable def slotValue (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s) : ℝ :=
  let d := weightPair lookup D a i
  Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue d.1 d.2

noncomputable def normalizedSlot (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s) : ℝ :=
  let t := fun j => (slotCount lookup D scale a j : ℝ)/(scale : ℝ)
  t i/(∑ j,t j)

theorem weightPair_den_pos (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2) (a : Fin n) (i : Fin κ × Fin s) :
    0 < (weightPair lookup D a i).2 := by
  unfold weightPair
  dsimp only
  split_ifs <;> dsimp
  · exact Nat.mul_pos (hp i.1) (hd _ _)
  · decide

theorem slotCount_invalid (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s)
    (hi : lookup a i.1 i.2=none) : slotCount lookup D scale a i=0 := by
  simp [slotCount,weightPair,hi,Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count]

theorem normalizedSlot_invalid (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s)
    (hi : lookup a i.1 i.2=none) : normalizedSlot lookup D scale a i=0 := by
  dsimp only [normalizedSlot]
  rw [slotCount_invalid lookup D scale a i hi]
  simp

theorem slotValue_none (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s)
    (hi : lookup a i.1 i.2=none) : slotValue lookup D a i=0 := by
  simp [slotValue,weightPair,hi,Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue]

theorem slotValue_some (lookup : Fin n → Fin κ → Fin s → Option (Fin n))
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2) (a : Fin n) (i : Fin κ × Fin s) (x : Fin n)
    (hi : lookup a i.1 i.2=some x) :
    slotValue lookup D a i=min (D.probabilityValue i.1*D.ratioValue x a) 1 := by
  by_cases hz : min (D.probability i.1).1 (D.probability i.1).2=0
  · simp [slotValue,weightPair,hi,hz,GrandNumericalFields.probabilityValue,Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue]
  · have he : weightPair lookup D a i=
        (min (D.probability i.1).1 (D.probability i.1).2*(D.ratio x a).1,
          (D.probability i.1).2*(D.ratio x a).2) := by
      simp [weightPair,hi,hz]
    rw [slotValue,he]
    dsimp only
    rw [FiniteWeights.finiteValue_min _ _ (Nat.mul_pos (hp i.1) (hd x a))]
    congr 1
    dsimp [GrandNumericalFields.probabilityValue,GrandNumericalFields.ratioValue]
    push_cast
    ring

section Legacy
variable {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ) (P : GrandSlots G s)

/-- Existing full-completeness consumers retain their exact numerical data. -/
theorem weightPair_legacy (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s) :
    weightPair P.lookup D a i=GrandNumericalFields.weightPair G P D a i := rfl

theorem slotCount_legacy (D : GrandNumericalFields n κ) (scale : ℕ) (a : Fin n) (i : Fin κ × Fin s) :
    slotCount P.lookup D scale a i=GrandNumericalFields.slotCount G P D scale a i := rfl

theorem slotValue_legacy (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s) :
    slotValue P.lookup D a i=GrandNumericalFields.slotValue G P D a i := rfl

theorem normalizedSlot_legacy (D : GrandNumericalFields n κ) (scale : ℕ)
    (a : Fin n) (i : Fin κ × Fin s) :
    normalizedSlot P.lookup D scale a i=GrandNumericalFields.normalizedSlot G P D scale a i := rfl

end Legacy

section Weighted
variable {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ) (π : StationaryLaw S)
variable (P : WeightedGrandSlots G s)

/-- Ordinary primitive precision bounds apply to a sound partial zero-seed
list as well. Weighted completeness supplies only the original normalization,
while every listed zero-seed approximation is retained in the error budget. -/
theorem slotValue_error_of_primitive (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (a : Fin n) (i : Fin κ × Fin s) :
    |slotValue P.lookup D a i-
      WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a i| ≤ C*ep+er+ep*er := by
  cases hi : P.lookup a i.1 i.2 with
  | none =>
    rw [slotValue_none P.lookup D a i hi]
    simp only [WeightedGrandSlots.originalSlotWeight,hi,Option.elim_none,sub_zero,abs_zero]
    positivity
  | some x =>
    have hp1 : G.probability i.1 ≤ 1 := by
      rw [← G.normalized]
      exact Finset.single_le_sum (fun r _ => G.nonneg r) (Finset.mem_univ i.1)
    have ht1 : WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a i ≤ 1 := by
      rw [← WeightedGrandSlots.originalSlotWeight_sum (G:=G) (π:=π) (P:=P) a]
      exact Finset.single_le_sum
        (fun j _ => WeightedGrandSlots.originalSlotWeight_nonneg (G:=G) (π:=π) (P:=P) a j)
        (Finset.mem_univ i)
    have ht : WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a i=
        G.probability i.1*(π.prob x/π.prob a) := by
      simp [WeightedGrandSlots.originalSlotWeight,hi,mul_div_assoc]
    rw [slotValue_some P.lookup D hp hd a i x hi,ht]
    calc
      _ ≤ |D.probabilityValue i.1*D.ratioValue x a-
          G.probability i.1*(π.prob x/π.prob a)| :=
        FiniteWeights.clip_error _ _ (by rwa [ht] at ht1)
      _ ≤ _ := FiniteWeights.product_error _ _ _ _ C ep er
        (G.nonneg i.1) hp1 (div_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive a)))
        (hC x a) hep (hpe i.1) (hre x a)

/-- The existing count normalization theorem for the weighted-complete
lookup contract. No numerical count or normalized output is supplied as an
input; all counts are the actual unchanged finite arithmetic above. -/
theorem normalized_counts_endpoint (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ)
    (ha : ∀ a i, |slotValue P.lookup D a i-
      WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1) (a : Fin n) :
    let t := fun i => (slotCount P.lookup D scale a i : ℝ)/(scale : ℝ)
    let Z := ∑ i,t i
    0 < Z ∧ (∑ i,t i/Z)=1 ∧ (∀ i,0 ≤ t i/Z) ∧
      (∑ i,(Real.sqrt (t i/Z)-
        Real.sqrt (WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a i))^2) ≤
        2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) := by
  simpa [slotCount,slotValue,Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.rounded,Fintype.card_prod] using
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.normalized_counts_endpoint
      (fun i => (weightPair P.lookup D a i).1) (fun i => (weightPair P.lookup D a i).2)
      scale hs (weightPair_den_pos P.lookup D hp hd a)
      (WeightedGrandSlots.originalSlotWeight (G:=G) (π:=π) (P:=P) a)
      (WeightedGrandSlots.originalSlotWeight_nonneg (G:=G) (π:=π) (P:=P) a)
      (WeightedGrandSlots.originalSlotWeight_sum (G:=G) (π:=π) (P:=P) a)
      alpha (ha a) (by simpa using hsmall)

end Weighted
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.LookupGrandWeights
