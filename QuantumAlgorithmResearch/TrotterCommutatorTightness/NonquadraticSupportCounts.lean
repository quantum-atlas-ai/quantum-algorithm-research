import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section

namespace TrotterNonquadraticResearch

open scoped Classical

/-- Actual source labels whose onsite location or open-chain bond endpoint lies in
the half-open interval `[lo, hi)`. -/
def labelTouches {N : ℕ} (lo hi : ℕ) : SourceLabel N → Prop
  | .inl (j, _) => lo ≤ j.val ∧ j.val < hi
  | .inr e => (lo ≤ e.val ∧ e.val < hi) ∨
      (lo ≤ e.val + 1 ∧ e.val + 1 < hi)

/-- Labels are counted as source entities, including labels with zero coefficients. -/
def touchingLabels (N lo hi : ℕ) : Finset (SourceLabel N) :=
  Finset.univ.filter (labelTouches lo hi)

theorem labelTouches_bond_iff {N : ℕ} (lo hi : ℕ) (e : Fin (N - 1)) :
    labelTouches lo hi (Sum.inr e) ↔
      (lo ≤ (TrotterConnectedIsingResearch.edgeLeft e).val ∧
        (TrotterConnectedIsingResearch.edgeLeft e).val < hi) ∨
      (lo ≤ (TrotterConnectedIsingResearch.edgeRight e).val ∧
        (TrotterConnectedIsingResearch.edgeRight e).val < hi) := by
  rfl

theorem touchingLabels_self (N lo : ℕ) : touchingLabels N lo lo = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro l hl
  have ht := (Finset.mem_filter.mp hl).2
  rcases l with ⟨j, b⟩ | e
  · change lo ≤ j.val ∧ j.val < lo at ht
    omega
  · change (lo ≤ e.val ∧ e.val < lo) ∨
      (lo ≤ e.val + 1 ∧ e.val + 1 < lo) at ht
    rcases ht with ht | ht <;> omega

private abbrev IntervalIndex (lo hi : ℕ) :=
  (Fin (hi - lo) × Bool) ⊕ Fin (hi - lo + 1)

private def touchCode {N : ℕ} (lo hi : ℕ) (hlohi : lo ≤ hi)
    (s : ↥(touchingLabels N lo hi)) : IntervalIndex lo hi := by
  rcases s with ⟨s, hs⟩
  have ht := (Finset.mem_filter.mp hs).2
  rcases s with ⟨j, b⟩ | e
  · change lo ≤ j.val ∧ j.val < hi at ht
    exact .inl (⟨j.val - lo, by omega⟩, b)
  · change (lo ≤ e.val ∧ e.val < hi) ∨
      (lo ≤ e.val + 1 ∧ e.val + 1 < hi) at ht
    exact .inr ⟨e.val + 1 - lo, by rcases ht with ht | ht <;> omega⟩

private theorem touchCode_injective {N : ℕ} (lo hi : ℕ) (hlohi : lo ≤ hi) :
    Function.Injective (touchCode (N := N) lo hi hlohi) := by
  intro s t he
  rcases s with ⟨s, hs⟩
  rcases t with ⟨t, ht⟩
  have hs' := (Finset.mem_filter.mp hs).2
  have ht' := (Finset.mem_filter.mp ht).2
  apply Subtype.ext
  rcases s with ⟨j, b⟩ | e <;> rcases t with ⟨k, c⟩ | f
  · change lo ≤ j.val ∧ j.val < hi at hs'
    change lo ≤ k.val ∧ k.val < hi at ht'
    dsimp only [touchCode] at he
    have hp := Sum.inl.inj he
    have hv := congrArg (fun p : Fin (hi - lo) × Bool => p.1.val) hp
    have hb := congrArg Prod.snd hp
    have hjk : j = k := Fin.ext (by dsimp at hv; omega)
    cases hjk
    cases hb
    rfl
  · dsimp only [touchCode] at he
    cases he
  · dsimp only [touchCode] at he
    cases he
  · change (lo ≤ e.val ∧ e.val < hi) ∨
      (lo ≤ e.val + 1 ∧ e.val + 1 < hi) at hs'
    change (lo ≤ f.val ∧ f.val < hi) ∨
      (lo ≤ f.val + 1 ∧ f.val + 1 < hi) at ht'
    dsimp only [touchCode] at he
    have hv := congrArg Fin.val (Sum.inr.inj he)
    have hef : e = f := Fin.ext (by
      dsimp at hv
      rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht' <;> omega)
    cases hef
    rfl

/-- A width-`w` interval touches at most two onsite labels per site and `w+1`
open-chain bond labels. This also holds for `N=0` and empty intervals. -/
theorem touchingLabels_card_le (N lo hi : ℕ) (hlohi : lo ≤ hi) :
    (touchingLabels N lo hi).card ≤ 3 * (hi - lo) + 1 := by
  have hc := Fintype.card_le_of_injective (touchCode (N := N) lo hi hlohi)
    (touchCode_injective lo hi hlohi)
  rw [Fintype.card_coe] at hc
  simp only [IntervalIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at hc
  omega

theorem touchingLabels_card_le_seven_add (N lo hi m : ℕ)
    (hlohi : lo ≤ hi) (hwidth : hi - lo ≤ 2 + m) :
    (touchingLabels N lo hi).card ≤ 7 + 3 * m := by
  have hc := touchingLabels_card_le N lo hi hlohi
  omega

#print axioms labelTouches_bond_iff
#print axioms touchingLabels_self
#print axioms touchingLabels_card_le
#print axioms touchingLabels_card_le_seven_add

end TrotterNonquadraticResearch
