import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
/-!
# Original grand-map Kraus operators, support and same-source channel

The classical input records the original coupling as a shared random map.
No CP, Kraus form, completeness or correct-output certificate is an input.
Rows are old x and columns are image a, as in source equation154: this is
not the forward mapping matrix. Zero-probability seeds are retained.
Support and Gram formulas are exact mathematical consumers, not reversible
sparse access, square-root value encoding or quantum circuit synthesis.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
structure GrandRepresentation (S : CouplingSource Ω) (κ : ℕ) where
  probability : Fin κ → ℝ
  nonneg : ∀ r, 0 ≤ probability r
  normalized : ∑ r, probability r = 1
  image : Fin κ → Ω → Ω
  coupling_eq : ∀ a b x y, S.coupling a b x y =
    ∑ r, if image r x = a ∧ image r y = b then probability r else 0
variable {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ)
  (π : StationaryLaw S)
noncomputable def seedKraus (r : Fin κ) : Matrix Ω Ω ℂ :=
  fun x a => if G.image r x = a then
    (Real.sqrt (G.probability r) : ℂ)*sourceAmplitude π x/sourceAmplitude π a else 0
@[simp] theorem seedKraus_star (r : Fin κ) (x a : Ω) :
    star (seedKraus G π r x a) = seedKraus G π r x a := by
  unfold seedKraus
  split_ifs <;> simp [sourceAmplitude]
theorem seedKraus_product (r : Fin κ) (x y a b : Ω) :
    seedKraus G π r x a * star (seedKraus G π r y b) =
      (sourceAmplitude π x*sourceAmplitude π y/(sourceAmplitude π a*sourceAmplitude π b))*
        (if G.image r x = a ∧ G.image r y = b then (G.probability r : ℂ) else 0) := by
  have hs : (Real.sqrt (G.probability r) : ℂ)^2 = (G.probability r : ℂ) := by
    exact_mod_cast Real.sq_sqrt (G.nonneg r)
  rw [seedKraus_star]
  by_cases hx : G.image r x = a <;> by_cases hy : G.image r y = b
  · simp only [seedKraus, hx, hy, if_pos, and_self]
    calc
      _ = (sourceAmplitude π x*sourceAmplitude π y/(sourceAmplitude π a*sourceAmplitude π b))*
          (Real.sqrt (G.probability r) : ℂ)^2 := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [hs]
  all_goals simp [seedKraus, hx, hy]
theorem seedKraus_sum_product (x y a b : Ω) :
    (∑ r, seedKraus G π r x a * star (seedKraus G π r y b)) =
      (sourceAmplitude π x*sourceAmplitude π y/(sourceAmplitude π a*sourceAmplitude π b))*
        (S.coupling a b x y : ℂ) := by
  simp_rw [seedKraus_product]
  rw [← Finset.mul_sum, G.coupling_eq, Complex.ofReal_sum]
  simp only [apply_ite, Complex.ofReal_zero]
theorem seedKraus_ne_zero_iff (r : Fin κ) (hp : 0 < G.probability r) (x a : Ω) :
    seedKraus G π r x a ≠ 0 ↔ G.image r x = a := by
  have ht : (Real.sqrt (G.probability r) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hp)
  by_cases h : G.image r x = a
  · simp only [seedKraus, h, if_true, iff_true]
    exact div_ne_zero (mul_ne_zero ht (sourceAmplitude_ne_zero π x))
      (sourceAmplitude_ne_zero π a)
  · simp [seedKraus, h]
theorem seedKraus_zero (r : Fin κ) (hp : G.probability r = 0) :
    seedKraus G π r = 0 := by
  ext x a
  simp [seedKraus, hp]
theorem seedKraus_row_support (r : Fin κ) (hp : 0 < G.probability r) (x : Ω) :
    Finset.univ.filter (fun a => seedKraus G π r x a ≠ 0) = {G.image r x} := by
  ext a
  simp [seedKraus_ne_zero_iff G π r hp, eq_comm]
theorem seedKraus_column_support (r : Fin κ) (hp : 0 < G.probability r) (a : Ω) :
    Finset.univ.filter (fun x => seedKraus G π r x a ≠ 0) =
      Finset.univ.filter (fun x => G.image r x = a) := by
  ext x
  simp [seedKraus_ne_zero_iff G π r hp]
theorem seedKraus_original_entry (r : Fin κ) (x a : Ω) :
    seedKraus G π r x a = if G.image r x = a then
      (Real.sqrt (G.probability r * π.prob x / π.prob a) : ℂ) else 0 := by
  simp only [seedKraus, sourceAmplitude,
    Real.sqrt_div (mul_nonneg (G.nonneg r) (le_of_lt (π.positive x))),
    Real.sqrt_mul (G.nonneg r), Complex.ofReal_div, Complex.ofReal_mul]
theorem seedKraus_row_card (r : Fin κ) (hp : 0 < G.probability r) (x : Ω) :
    (Finset.univ.filter (fun a => seedKraus G π r x a ≠ 0)).card = 1 := by
  rw [seedKraus_row_support G π r hp]
  exact Finset.card_singleton _
theorem seedKraus_column_card (r : Fin κ) (hp : 0 < G.probability r) (a : Ω) :
    (Finset.univ.filter (fun x => seedKraus G π r x a ≠ 0)).card =
      (Finset.univ.filter (fun x => G.image r x = a)).card := by
  rw [seedKraus_column_support G π r hp]
theorem grand_kernel (a x : Ω) :
    S.kernel a x = ∑ r, if G.image r x = a then G.probability r else 0 := by
  rw [← S.marginal_left a x x]
  simp_rw [G.coupling_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hx : G.image r x = a <;> simp [hx, eq_comm]
theorem seedKraus_support_iff (r : Fin κ) (x a : Ω) :
    seedKraus G π r x a ≠ 0 ↔ 0 < G.probability r ∧ G.image r x = a := by
  by_cases hp : G.probability r = 0
  · simp [seedKraus_zero G π r hp, hp]
  · have hpos : 0 < G.probability r := lt_of_le_of_ne (G.nonneg r) (Ne.symm hp)
    simp [seedKraus_ne_zero_iff G π r hpos, hpos]
theorem seedKraus_gram (r : Fin κ) (a b : Ω) :
    ((seedKraus G π r).conjTranspose * seedKraus G π r) a b =
      if a = b then (G.probability r : ℂ)/(π.prob a : ℂ)*
        ∑ x, if G.image r x = a then (π.prob x : ℂ) else 0 else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, seedKraus_star]
  by_cases hab : a = b
  · subst b
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have h := seedKraus_product G π r x x a a
    rw [seedKraus_star] at h
    rw [h]
    by_cases hx : G.image r x = a
    · simp only [hx, and_self, if_true, ← pow_two, sourceAmplitude_sq]
      ring
    · simp [hx]
  · simp only [if_neg hab]
    apply Finset.sum_eq_zero
    intro x _
    have h := seedKraus_product G π r x x b a
    rw [seedKraus_star] at h
    rw [mul_comm, h]
    have hn : ¬(G.image r x = b ∧ G.image r x = a) := by
      intro hboth
      exact hab (hboth.2.symm.trans hboth.1)
    simp [hn]
section FiniteChannel
variable {n : ℕ} {S : CouplingSource (Fin n)} {κ : ℕ}
  (G : GrandRepresentation S κ) (π : StationaryLaw S)
theorem seedKraus_form : KrausForm (weightedMap S π) (seedKraus G π) := by
  intro A
  ext x y
  change weightedLift S π A x y = _
  have hR : (∑ r, seedKraus G π r * A * (seedKraus G π r).conjTranspose) x y =
      ∑ a, ∑ b, (∑ r, seedKraus G π r x a * star (seedKraus G π r y b))*A a b := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hR]
  simp only [weightedLift, seedKraus_sum_product]
theorem seedKraus_complete : KrausComplete (seedKraus G π) :=
  Qatlib.Concepts.ChannelTheory.Stinespring.krausComplete_of_tracePreserving
    (seedKraus_form G π) (weightedMap_tracePreserving S π)
/-- The original weighted channel, not a freely supplied operator-sum map. -/
theorem grand_channel_endpoint :
    KrausForm (weightedMap S π) (seedKraus G π) ∧
    KrausComplete (seedKraus G π) ∧
    CompletelyPositive (weightedMap S π) ∧ TracePreserving (weightedMap S π) :=
  ⟨seedKraus_form G π, seedKraus_complete G π,
    Qatlib.Concepts.ChannelTheory.Stinespring.completelyPositive_of_krausForm (seedKraus_form G π),
    weightedMap_tracePreserving S π⟩
end FiniteChannel
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
