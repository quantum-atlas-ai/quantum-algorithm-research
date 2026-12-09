module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorCombinatorics
public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
public import Qatlib.Foundations.OperatorErrors.OperatorError

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Research probe: source integrals, ordered budgets, and actual Suzuki execution.
Exact identities and error/visit consumers remain research evidence, without public API promotion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterIntegralResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorCoreDefs
open Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {I : Type} [Fintype I]

/-- The actual head step, with every coefficient remainder a Bochner integral. -/
theorem actual_word_integral_step (X B : Matrix I I ℂ)
    (xs : List (Matrix I I ℂ)) (p : ℕ) (t : ℝ) :
    pfConjWord (X :: xs) B t - pfConjTrunc (X :: xs) B p t =
      pfConjExp X (pfConjWord xs B t - pfConjTrunc xs B p t) t +
      ∑ k : Fin p, t ^ k.val •
        (∫ τ in 0..t, ((t - τ) ^ (p - k.val - 1) /
          ((p - k.val - 1).factorial : ℝ)) •
          pfConjExp X (pfAdPower X (pfConjCoeff xs B k.val) (p - k.val)) τ) := by
  rw [pfConjWord_remainder_cons]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hk := k.isLt
  have hn : p - k.val - 1 + 1 = p - k.val := by omega
  have h := pfConjExp_taylor_integral_remainder X (pfConjCoeff xs B k.val)
    (p - k.val - 1) t
  rw [hn] at h
  exact h

/-- A Taylor remainder is the source model's genuine singleton integral. -/
theorem single_taylor_source (X B : Matrix I I ℂ) (p : ℕ)
    (hp : 0 < p) (t : ℝ) :
    pfConjExp X B t - pfTaylorBefore (pfConjExp X B) p t =
      groupedIntegralRemainder [X] B p t := by
  have ht : pfConjTrunc [X] B p t = pfTaylorBefore (pfConjExp X B) p t :=
    (pfConjWord_taylor_before [X] B p t).symm
  simpa only [pfConjWord, ht] using! clause17_identity_singleton X B p hp t

/-- Two actual factors at every positive order, in singleton source integrals.
The general source reindexing below also identifies the whole-word grouped RHS. -/
theorem actual_pair_source_integrals (X Y B : Matrix I I ℂ) (p : ℕ)
    (hp : 0 < p) (t : ℝ) :
    pfConjWord [X, Y] B t - pfConjTrunc [X, Y] B p t =
      pfConjExp X (groupedIntegralRemainder [Y] B p t) t +
      ∑ k : Fin p, t ^ k.val •
        groupedIntegralRemainder [X] (pfConjCoeff [Y] B k.val) (p - k.val) t := by
  rw [pfConjWord_remainder_cons, clause17_identity_singleton Y B p hp t]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply single_taylor_source
  have hk := k.isLt
  omega

/-- An explicit recursive Bochner remainder, including the zero-order boundary. -/
def recursiveIntegralRemainder : List (Matrix I I ℂ) → Matrix I I ℂ → ℕ → ℝ → Matrix I I ℂ
  | [], B, 0, _ => B
  | [], _, _ + 1, _ => 0
  | X :: xs, B, p, t =>
      pfConjExp X (recursiveIntegralRemainder xs B p t) t +
      ∑ k : Fin p, t ^ k.val •
        (∫ τ in 0..t, ((t - τ) ^ (p - k.val - 1) /
          ((p - k.val - 1).factorial : ℝ)) •
          pfConjExp X (pfAdPower X (pfConjCoeff xs B k.val) (p - k.val)) τ)

/-- Every actual finite word has the explicit recursive Bochner remainder. -/
theorem actual_word_recursive_integrals (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (t : ℝ) :
    pfConjWord xs B t - pfConjTrunc xs B p t = recursiveIntegralRemainder xs B p t := by
  induction xs with
  | nil =>
      cases p with
      | zero => simp [pfConjWord, pfConjTrunc, recursiveIntegralRemainder]
      | succ n =>
          simp [pfConjWord, pfConjTrunc, Fin.sum_univ_succ, pfConjCoeff,
            recursiveIntegralRemainder]
  | cons X xs ih =>
      rw [actual_word_integral_step, ih]
      rfl

/-- The same integral belongs to the actual exponential product and its inverse. -/
theorem actual_exponential_word_recursive_integrals (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (t : ℝ) :
    suzukiExponentialWord xs t * B * Ring.inverse (suzukiExponentialWord xs t) -
      pfConjTrunc xs B p t = recursiveIntegralRemainder xs B p t := by
  rw [← pfConjWord_eq_word_conjugation]
  exact actual_word_recursive_integrals xs B p t

/-! Exact source reindexing: stopping positions, ordered coefficients, and linearity. -/

/-- Adding an outer generator preserves the source generators already in the tail. -/
theorem srcGen_cons_of_le (X : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (j : ℕ) (hj : j ≤ xs.length) : srcGen (X :: xs) j = srcGen xs j := by
  simp only [srcGen, List.length_cons]
  rw [show xs.length + 1 - j = (xs.length - j) + 1 from by omega]
  rfl

theorem groupedRepetition_cons_of_le (X : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (q : List ℕ) (hq : q.length ≤ xs.length) :
    groupedRepetition (X :: xs) q = groupedRepetition xs q := by
  unfold groupedRepetition
  congr 1
  funext i
  rw [srcGen_cons_of_le X xs (i.val + 1) (by have h := i.isLt; omega)]

/-- Every old stopping position gains exactly one outer conjugation. -/
theorem source_term_cons_of_le (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (p : ℕ) (q : List ℕ) (hq : q.length ≤ xs.length) (t : ℝ) :
    groupedIntegralTerm (X :: xs) B p q t =
      pfConjExp X (groupedIntegralTerm xs B p q t) t := by
  unfold groupedIntegralTerm
  try dsimp only
  rw [groupedRepetition_cons_of_le X xs q hq, srcGen_cons_of_le X xs q.length hq]
  simp only [List.length_cons]
  rw [show xs.length + 1 - q.length = (xs.length - q.length) + 1 from by omega]
  rfl

private theorem nat_le_list_sum_of_mem (q : List ℕ) :
    ∀ a, a ∈ q → a ≤ q.sum := by
  induction q with
  | nil =>
      intro a ha
      simp at ha
  | cons b qs ih =>
      intro a ha
      simp only [List.mem_cons] at ha
      simp only [List.sum_cons]
      rcases ha with rfl | ha
      · omega
      · have h := ih a ha
        omega

/-- The source finite enumeration has exactly its length, sum, and last-part constraints. -/
theorem mem_groupedCompositions_iff (p k : ℕ) (q : List ℕ) :
    q ∈ groupedCompositions p k ↔
      q.length = k ∧ q.sum = p ∧ q.getLastD 0 ≠ 0 := by
  classical
  constructor
  · intro h
    unfold groupedCompositions at h
    rcases Finset.mem_filter.mp h with ⟨himage, hcond⟩
    rcases Finset.mem_image.mp himage with ⟨f, _, rfl⟩
    exact ⟨by simp, hcond.1, hcond.2⟩
  · rintro ⟨hlen, hsum, hlast⟩
    subst k
    have hbound : ∀ i : Fin q.length, q.get i < p + 1 := by
      intro i
      have hle := nat_le_list_sum_of_mem q (q.get i) (List.get_mem q i)
      omega
    let f : Fin q.length → Fin (p + 1) := fun i =>
      ⟨q.get i, hbound i⟩
    unfold groupedCompositions
    refine Finset.mem_filter.mpr ⟨?_, hsum, hlast⟩
    refine Finset.mem_image.mpr ⟨f, by simp, ?_⟩
    simp [f]

/-- Split off the new last-nonzero stopping position, preserving the old finite sum. -/
theorem source_remainder_cons_split (X B : Matrix I I ℂ)
    (xs : List (Matrix I I ℂ)) (p : ℕ) (t : ℝ) :
    groupedIntegralRemainder (X :: xs) B p t =
      pfConjExp X (groupedIntegralRemainder xs B p t) t +
      ∑ q ∈ groupedCompositions p (xs.length + 1),
        groupedIntegralTerm (X :: xs) B p q t := by
  change (∑ k ∈ Finset.Icc 1 (xs.length + 1), ∑ q ∈ groupedCompositions p k,
      groupedIntegralTerm (X :: xs) B p q t) = _
  rw [Finset.sum_Icc_succ_top (by omega)]
  congr 1
  change (∑ k ∈ Finset.Icc 1 xs.length, ∑ q ∈ groupedCompositions p k,
      groupedIntegralTerm (X :: xs) B p q t) =
    (pfConjExpLinear X t) (∑ k ∈ Finset.Icc 1 xs.length,
      ∑ q ∈ groupedCompositions p k, groupedIntegralTerm xs B p q t)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply source_term_cons_of_le
  have hlen := ((mem_groupedCompositions_iff p k q).mp hq).1
  have hle := (Finset.mem_Icc.mp hk).2
  omega

/-- The exact singleton Taylor difference as a real linear map; no integral interchange is needed. -/
def singletonRemLinear (X : Matrix I I ℂ) (n : ℕ) (t : ℝ) :
    Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ :=
  pfConjExpLinear X t - ∑ j : Fin n,
    (t ^ j.val / (j.val.factorial : ℝ)) • pfAdPowerLinear X j.val

theorem singletonRemLinear_apply (X C : Matrix I I ℂ) (n : ℕ) (t : ℝ) :
    singletonRemLinear X n t C = pfConjExp X C t -
      ∑ j : Fin n, (t ^ j.val / (j.val.factorial : ℝ)) • pfAdPower X C j.val := by
  simp [singletonRemLinear, pfConjExpLinear, pfAdPowerLinear]

theorem singletonRemLinear_apply_source (X C : Matrix I I ℂ) (n : ℕ)
    (hn : 0 < n) (t : ℝ) :
    singletonRemLinear X n t C = groupedIntegralRemainder [X] C n t := by
  rw [singletonRemLinear_apply, ← pfConjExp_taylor_ad_sum X C n t]
  have ht : pfConjTrunc [X] C n t = pfTaylorBefore (pfConjExp X C) n t :=
    (pfConjWord_taylor_before [X] C n t).symm
  simpa only [pfConjWord, ht] using! clause17_identity_singleton X C n hn t

theorem groupedComposition_append_mem (p s : ℕ)
    (k : Fin p) (r : Fin s → ℕ) (hr : r ∈ pfCompositions s k.val) :
    (List.ofFn r).reverse ++ [p - k.val] ∈ groupedCompositions p (s + 1) := by
  rw [mem_groupedCompositions_iff]
  have hsumr : ∑ i, r i = k.val := (pfCompositions_mem r).mp hr
  have hk : k.val < p := k.isLt
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.sum_append, List.sum_reverse, List.sum_ofFn,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · simpa using! (show p - k.val ≠ 0 by omega)

theorem reverse_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

/-- Source-order repetition is the frozen ordered commutator word. -/
theorem groupedRepetition_reverse_ofFn (xs : List (Matrix I I ℂ))
    (r : Fin xs.length → ℕ) :
    groupedRepetition xs (List.ofFn r).reverse = pfOrderedCompositionWord xs r := by
  have hgen (i : Fin xs.length) : srcGen xs (i.val + 1) = xs.get i.rev := by
    have hv : xs.length - (i.val + 1) = i.rev.val := by simp [Fin.rev]
    unfold srcGen
    rw [hv]
    exact List.getD_eq_get xs 0 i.rev
  have hcnt (i : Fin xs.length) :
      ((List.ofFn r).reverse).getD i.val 0 = r i.rev := by
    rw [reverse_ofFn_eq]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hw : pfOrderedCompositionWord xs r =
      (List.finRange xs.length).flatMap
        (fun i => List.replicate (r i.rev) (xs.get i.rev)) := by
    unfold pfOrderedCompositionWord
    rw [reverse_ofFn_eq, List.ofFn_eq_map, List.flatMap_map]
  rw [hw]
  unfold groupedRepetition
  rw [List.length_reverse, List.length_ofFn]
  congr 1
  funext i
  rw [hcnt, hgen]

theorem groupedRepetition_new_head (X : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (r : Fin xs.length → ℕ) (n : ℕ) :
    groupedRepetition (X :: xs) ((List.ofFn r).reverse ++ [n]) =
      pfOrderedCompositionWord xs r ++ List.replicate n X := by
  have h := groupedRepetition_reverse_ofFn (X :: xs) (Fin.cons n r)
  simpa [List.ofFn_succ, pfOrderedCompositionWord_cons] using! h

private theorem dropLast_append_lastD_aux :
    ∀ q : List ℕ, q ≠ [] → q.dropLast ++ [q.getLastD 0] = q := by
  intro q
  induction q with
  | nil =>
      intro hq
      exact (hq rfl).elim
  | cons a qs ih =>
      intro _hq
      cases qs with
      | nil => simp [List.dropLast, List.getLastD]
      | cons b bs =>
          simpa [List.dropLast, List.getLastD] using!
            congrArg (fun z : List ℕ => a :: z) (ih (by simp))

theorem groupedComposition_append_surj (p s : ℕ) (q : List ℕ)
    (hq : q ∈ groupedCompositions p (s + 1)) :
    ∃ (k : Fin p) (r : Fin s → ℕ), r ∈ pfCompositions s k.val ∧
      (List.ofFn r).reverse ++ [p - k.val] = q := by
  rcases (mem_groupedCompositions_iff p (s + 1) q).mp hq with ⟨hlen, hsum, hlast⟩
  have hne : q ≠ [] := by intro h; subst q; simp at hlast
  have hsplit := dropLast_append_lastD_aux q hne
  have hs : q.dropLast.sum + q.getLastD 0 = p := by
    calc
      q.dropLast.sum + q.getLastD 0 = (q.dropLast ++ [q.getLastD 0]).sum := by simp
      _ = q.sum := by rw [hsplit]
      _ = p := hsum
  have hk : q.dropLast.sum < p := by omega
  let k : Fin p := ⟨q.dropLast.sum, hk⟩
  have hlenD : q.dropLast.reverse.length = s := by simp [hlen]
  obtain ⟨r, hr⟩ : ∃ r : Fin s → ℕ, List.ofFn r = q.dropLast.reverse := by
    rw [← hlenD]
    exact ⟨q.dropLast.reverse.get, List.ofFn_get q.dropLast.reverse⟩
  have hsumr : ∑ i, r i = q.dropLast.sum := by
    simpa only [List.sum_ofFn, List.sum_reverse] using!
      congrArg (fun z : List ℕ => z.sum) hr
  have hrmem : r ∈ pfCompositions s k.val := by
    apply (pfCompositions_mem r).mpr
    exact hsumr
  have hlast' : p - k.val = q.getLastD 0 := by
    dsimp [k]
    omega
  refine ⟨k, r, hrmem, ?_⟩
  rw [hr, List.reverse_reverse, hlast']
  exact hsplit

def groupedCompositionEncode (p s : ℕ)
    (a : Σ _k : Fin p, Fin s → ℕ) : List ℕ :=
  (List.ofFn a.2).reverse ++ [p - a.1.val]

theorem groupedCompositionEncode_injective (p s : ℕ) :
    Function.Injective (groupedCompositionEncode p s) := by
  rintro ⟨k, r⟩ ⟨l, u⟩ h
  have hparts : p - k.val = p - l.val ∧ List.ofFn r = List.ofFn u := by
    simpa [groupedCompositionEncode, List.reverse_append] using! congrArg List.reverse h
  have hkval : k.val = l.val := by
    have hk := k.isLt
    have hl := l.isLt
    omega
  have hk : k = l := Fin.ext hkval
  have hru : r = u := by simpa using! hparts.2
  subst l
  subst u
  rfl

/-- An exact finite-sum bijection, including the zero-degree and empty-tail boundaries. -/
theorem sum_groupedCompositions_succ {E : Type*} [AddCommMonoid E]
    (p s : ℕ) (f : List ℕ → E) :
    (∑ q ∈ groupedCompositions p (s + 1), f q) =
      ∑ k : Fin p, ∑ r ∈ pfCompositions s k.val,
        f ((List.ofFn r).reverse ++ [p - k.val]) := by
  classical
  let S : Finset (Σ _k : Fin p, Fin s → ℕ) :=
    (Finset.univ : Finset (Fin p)).sigma (fun k => pfCompositions s k.val)
  have hsumS : (∑ a ∈ S, f (groupedCompositionEncode p s a)) =
      ∑ k : Fin p, ∑ r ∈ pfCompositions s k.val,
        f ((List.ofFn r).reverse ++ [p - k.val]) := by
    simp only [S, Finset.sum_sigma, groupedCompositionEncode]
  rw [← hsumS]
  symm
  refine Finset.sum_bij (fun a _ha => groupedCompositionEncode p s a) ?_ ?_ ?_ ?_
  · intro a ha
    apply groupedComposition_append_mem p s a.1 a.2
    simpa [S] using! ha
  · intro a _ha b _hb hab
    exact groupedCompositionEncode_injective p s hab
  · intro q hq
    obtain ⟨k, r, hr, heq⟩ := groupedComposition_append_surj p s q hq
    refine ⟨⟨k, r⟩, ?_, heq⟩
    simpa [S] using! hr
  · intro a _ha
    rfl

/-- Normalize a new stopping term with its complete ordered factorial weight. -/
theorem source_term_new_head (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (r : Fin xs.length → ℕ) (m n : ℕ) (hn : 0 < n) (t : ℝ) :
    groupedIntegralTerm (X :: xs) B (m + n) ((List.ofFn r).reverse ++ [n]) t =
      t ^ m • singletonRemLinear X n t
        ((∏ i, ((r i).factorial : ℝ))⁻¹ •
          pfNestedCommList (B :: pfOrderedCompositionWord xs r)) := by
  let C := pfNestedCommList (B :: pfOrderedCompositionWord xs r)
  let w : ℝ := (∏ i, ((r i).factorial : ℝ))⁻¹
  have hnest : pfNestedCommList
      (B :: groupedRepetition (X :: xs) ((List.ofFn r).reverse ++ [n])) =
      pfAdPower X C n := by
    rw [groupedRepetition_new_head, pfNestedCommList_append_replicate]
  have hsrc : srcGen (X :: xs) ((List.ofFn r).reverse ++ [n]).length = X := by
    simp [srcGen]
  have htake : (X :: xs).take
      ((X :: xs).length - ((List.ofFn r).reverse ++ [n]).length) = [] := by
    simp
  change _ = t ^ m • singletonRemLinear X n t (w • C)
  rw [singletonRemLinear_apply_source X (w • C) n hn t,
    groupedIntegralRemainder_singleton X (w • C) n hn t]
  unfold groupedIntegralTerm
  try dsimp only
  rw [hnest, hsrc, htake]
  change (∫ τ in 0..t, groupedScalar (m + n) ((List.ofFn r).reverse ++ [n]) t τ •
      pfConjExp X (pfAdPower X C n) τ) = _
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro τ _
  try dsimp only
  have hlin (D : Matrix I I ℂ) (a : ℝ) :
      pfConjExp X (a • D) τ = a • pfConjExp X D τ :=
    (pfConjExpLinear X τ).map_smul a D
  rw [pfAdPower_smul, hlin]
  simp only [smul_smul]
  congr 1
  simp [groupedScalar, w, List.prod_ofFn, div_eq_mul_inv, mul_comm, mul_assoc]

/-- The genuine source grouped remainder obeys the same head recursion. -/
theorem source_remainder_cons (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ))
    (p : ℕ) (t : ℝ) :
    groupedIntegralRemainder (X :: xs) B p t =
      pfConjExp X (groupedIntegralRemainder xs B p t) t +
      ∑ k : Fin p, t ^ k.val •
        groupedIntegralRemainder [X] (pfConjCoeff xs B k.val) (p - k.val) t := by
  rw [source_remainder_cons_split, sum_groupedCompositions_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hk : 0 < p - k.val := by have h := k.isLt; omega
  have htotal : k.val + (p - k.val) = p := by have h := k.isLt; omega
  rw [← singletonRemLinear_apply_source X (pfConjCoeff xs B k.val) (p - k.val) hk t,
    pfConjCoeff_ordered, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h := source_term_new_head X B xs r k.val (p - k.val) hk t
  rw [htotal] at h
  exact h

/-- Exact identification of the recursive Bochner remainder with source Eq. (47). -/
theorem recursive_integrals_eq_source (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    recursiveIntegralRemainder xs B p t = groupedIntegralRemainder xs B p t := by
  induction xs with
  | nil =>
      cases p with
      | zero => omega
      | succ n => simp [recursiveIntegralRemainder, groupedIntegralRemainder]
  | cons X xs ih =>
      rw [recursiveIntegralRemainder, source_remainder_cons, ih]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [groupedIntegralRemainder_singleton X (pfConjCoeff xs B k.val)
        (p - k.val) (by have h := k.isLt; omega) t]

/-- Every actual finite conjugation word has the genuine source grouped integral. -/
theorem actual_word_grouped_integrals (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    pfConjWord xs B t - pfConjTrunc xs B p t =
      groupedIntegralRemainder xs B p t :=
  (actual_word_recursive_integrals xs B p t).trans
    (recursive_integrals_eq_source xs B p hp t)

/-- The source integral is a remainder of the actual exponential product and inverse. -/
theorem actual_exponential_word_grouped_integrals (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    suzukiExponentialWord xs t * B * Ring.inverse (suzukiExponentialWord xs t) -
      pfConjTrunc xs B p t = groupedIntegralRemainder xs B p t :=
  (actual_exponential_word_recursive_integrals xs B p t).trans
    (recursive_integrals_eq_source xs B p hp t)

-- Independent full-type consumers: general real time, no skewness assumption.
example (X B : Matrix I I ℂ) (xs : List (Matrix I I ℂ)) (p : ℕ) (t : ℝ) :
    pfConjWord (X :: xs) B t - pfConjTrunc (X :: xs) B p t =
      pfConjExp X (pfConjWord xs B t - pfConjTrunc xs B p t) t +
      ∑ k : Fin p, t ^ k.val •
        (∫ τ in 0..t, ((t - τ) ^ (p - k.val - 1) /
          ((p - k.val - 1).factorial : ℝ)) •
          pfConjExp X (pfAdPower X (pfConjCoeff xs B k.val) (p - k.val)) τ) :=
  actual_word_integral_step X B xs p t

example (X Y B : Matrix I I ℂ) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    pfConjWord [X, Y] B t - pfConjTrunc [X, Y] B p t =
      pfConjExp X (groupedIntegralRemainder [Y] B p t) t +
      ∑ k : Fin p, t ^ k.val •
        groupedIntegralRemainder [X] (pfConjCoeff [Y] B k.val) (p - k.val) t :=
  actual_pair_source_integrals X Y B p hp t

example (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : ℕ) (t : ℝ) :
    pfConjWord xs B t - pfConjTrunc xs B p t = recursiveIntegralRemainder xs B p t :=
  actual_word_recursive_integrals xs B p t

example (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : ℕ) (t : ℝ) :
    suzukiExponentialWord xs t * B * Ring.inverse (suzukiExponentialWord xs t) -
      pfConjTrunc xs B p t = recursiveIntegralRemainder xs B p t :=
  actual_exponential_word_recursive_integrals xs B p t

#print axioms actual_exponential_word_recursive_integrals
#print axioms actual_word_recursive_integrals
#print axioms actual_word_integral_step
#print axioms single_taylor_source
#print axioms actual_pair_source_integrals
-- Source consumers keep the complete type and all real times explicit.
example (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (p : ℕ) (hp : 0 < p) (t : ℝ) :
    recursiveIntegralRemainder xs B p t = groupedIntegralRemainder xs B p t :=
  recursive_integrals_eq_source xs B p hp t

example (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (p : ℕ) (hp : 0 < p) (t : ℝ) :
    suzukiExponentialWord xs t * B * Ring.inverse (suzukiExponentialWord xs t) -
      pfConjTrunc xs B p t = groupedIntegralRemainder xs B p t :=
  actual_exponential_word_grouped_integrals xs B p hp t

example (X Y B : Matrix I I ℂ) (t : ℝ) :
    pfConjWord [X, Y] B t - pfConjTrunc [X, Y] B 4 t =
      groupedIntegralRemainder [X, Y] B 4 t :=
  actual_word_grouped_integrals [X, Y] B 4 (by decide) t

#print axioms sum_groupedCompositions_succ
#print axioms source_remainder_cons
#print axioms recursive_integrals_eq_source
#print axioms actual_word_grouped_integrals
#print axioms actual_exponential_word_grouped_integrals

/-- Matched coefficients cancel the actual prefix polynomials in the right-multiplied inverse defect. -/
theorem actual_matched_defect_grouped_integrals (xs : List (Matrix I I ℂ))
    (H : Matrix I I ℂ) (p : ℕ) (hp : 0 < p)
    (hc : ∀ n ≤ p, suzukiSeries xs n = ((n.factorial : ℝ)⁻¹) • H ^ n) (t : ℝ) :
    (deriv (suzukiExponentialWord xs) t - H * suzukiExponentialWord xs t) *
      Ring.inverse (suzukiExponentialWord xs t) =
      ∑ j : Fin xs.length,
        groupedIntegralRemainder (xs.take j.val) (xs.getD j.val 0) p t := by
  rw [pf_actual_left_defect]
  have hpoly := sub_eq_zero.mp (pf_defect_prefix_polynomial_zero xs H p (by omega) hc t)
  rw [pfLeftGenerator_prefix_sum, ← hpoly, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact actual_word_grouped_integrals (xs.take j.val) (xs.getD j.val 0) p hp t

/-- Every actual Suzuki level supplies its own matching proof, at order 2(k+1). -/
theorem recursive_suzuki_defect_grouped_integrals (hs : List (Matrix I I ℂ))
    (k : ℕ) (t : ℝ) :
    let xs := recursiveSuzukiGenerators hs k
    (deriv (suzukiExponentialWord xs) t - hs.sum * suzukiExponentialWord xs t) *
      Ring.inverse (suzukiExponentialWord xs t) =
      ∑ j : Fin xs.length,
        groupedIntegralRemainder (xs.take j.val) (xs.getD j.val 0) (2 * (k + 1)) t := by
  apply actual_matched_defect_grouped_integrals _ _ _ (by omega)
  exact recursive_suzuki_all_even_order_coefficients I hs k

/-- The same statement uses the actual uncompressed one-segment exponential list. -/
theorem recursive_suzuki_word_defect_grouped_integrals (hs : List (Matrix I I ℂ))
    (k : ℕ) (t : ℝ) :
    let xs := recursiveSuzukiGenerators hs k
    let W : ℝ → Matrix I I ℂ := fun u => (recursiveSuzukiWord hs k u 1).prod
    (deriv W t - hs.sum * W t) * Ring.inverse (W t) =
      ∑ j : Fin xs.length,
        groupedIntegralRemainder (xs.take j.val) (xs.getD j.val 0) (2 * (k + 1)) t := by
  have hw : (fun u : ℝ => (recursiveSuzukiWord hs k u 1).prod) =
      suzukiExponentialWord (recursiveSuzukiGenerators hs k) := by
    funext u
    simp [recursiveSuzukiWord, suzukiExponentialWord]
  try dsimp only
  rw [hw, congrFun hw t]
  exact recursive_suzuki_defect_grouped_integrals hs k t

/-- The frozen normalized ordered budget also bounds the genuine source integral. -/
theorem source_grouped_ordered_norm_mode (skew : Bool) (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (hp : 0 < p) (t : ℝ)
    (hxs : skew = true → ∀ X ∈ xs, Xᴴ = -X) :
    ‖groupedIntegralRemainder xs B p t‖ ≤
      pfOrderedAdBudget xs B p LinearMap.id * |t| ^ p * pfWordInflation skew xs t := by
  rw [← actual_word_grouped_integrals xs B p hp t]
  exact pfConjWord_ordered_remainder_norm_mode skew xs B p t hxs

/-- Prefix budget of the supplied actual word; each composition already carries 1/(q_1! ... q_s!). -/
def orderedPrefixBudget (xs : List (Matrix I I ℂ)) (p : ℕ) : ℝ :=
  ∑ j : Fin xs.length,
    pfOrderedAdBudget (xs.take j.val) (xs.getD j.val 0) p LinearMap.id

/-- An anti-Hermitian matched word has the same ordered-prefix budget in its actual defect. -/
theorem actual_matched_defect_ordered_bound (xs : List (Matrix I I ℂ))
    (H : Matrix I I ℂ) (p : ℕ) (hp : 0 < p)
    (hc : ∀ n ≤ p, suzukiSeries xs n = ((n.factorial : ℝ)⁻¹) • H ^ n)
    (hxs : ∀ X ∈ xs, Xᴴ = -X) (t : ℝ) :
    ‖(deriv (suzukiExponentialWord xs) t - H * suzukiExponentialWord xs t) *
      Ring.inverse (suzukiExponentialWord xs t)‖ ≤ orderedPrefixBudget xs p * |t| ^ p := by
  rw [actual_matched_defect_grouped_integrals xs H p hp hc t]
  calc
    _ ≤ ∑ j : Fin xs.length,
        ‖groupedIntegralRemainder (xs.take j.val) (xs.getD j.val 0) p t‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin xs.length,
        pfOrderedAdBudget (xs.take j.val) (xs.getD j.val 0) p LinearMap.id * |t| ^ p := by
      apply Finset.sum_le_sum
      intro j _
      have h := source_grouped_ordered_norm_mode true (xs.take j.val) (xs.getD j.val 0)
        p hp t (by intro _ X hX; exact hxs X (List.mem_of_mem_take hX))
      simpa only [pfWordInflation_true, mul_one] using! h
    _ = orderedPrefixBudget xs p * |t| ^ p := by rw [← Finset.sum_mul]; rfl

/-- Actual recursive Suzuki words inherit the source prefix bound at every level. -/
theorem recursive_suzuki_defect_ordered_bound (hs : List (Matrix I I ℂ))
    (k : ℕ) (hhs : ∀ X ∈ hs, Xᴴ = -X) (t : ℝ) :
    let xs := recursiveSuzukiGenerators hs k
    ‖(deriv (suzukiExponentialWord xs) t - hs.sum * suzukiExponentialWord xs t) *
      Ring.inverse (suzukiExponentialWord xs t)‖ ≤
      orderedPrefixBudget xs (2 * (k + 1)) * |t| ^ (2 * (k + 1)) := by
  apply actual_matched_defect_ordered_bound _ _ _ (by omega)
    (recursive_suzuki_all_even_order_coefficients I hs k)
    (recursiveSuzukiGenerators_antiHermitian hs k hhs)

#print axioms actual_matched_defect_grouped_integrals
#print axioms recursive_suzuki_defect_grouped_integrals
#print axioms recursive_suzuki_word_defect_grouped_integrals
#print axioms source_grouped_ordered_norm_mode
#print axioms actual_matched_defect_ordered_bound
#print axioms recursive_suzuki_defect_ordered_bound

-- Fourth-order consumers mention the actual word and complete ordered budget.
example (hs : List (Matrix I I ℂ)) (t : ℝ) :
    let xs := recursiveSuzukiGenerators hs 1
    (deriv (fun u : ℝ => (recursiveSuzukiWord hs 1 u 1).prod) t -
      hs.sum * (recursiveSuzukiWord hs 1 t 1).prod) *
      Ring.inverse (recursiveSuzukiWord hs 1 t 1).prod =
      ∑ j : Fin xs.length,
        groupedIntegralRemainder (xs.take j.val) (xs.getD j.val 0) 4 t :=
  recursive_suzuki_word_defect_grouped_integrals hs 1 t

example (hs : List (Matrix I I ℂ)) (hhs : ∀ X ∈ hs, Xᴴ = -X) (t : ℝ) :
    let xs := recursiveSuzukiGenerators hs 1
    ‖(deriv (suzukiExponentialWord xs) t - hs.sum * suzukiExponentialWord xs t) *
      Ring.inverse (suzukiExponentialWord xs t)‖ ≤ orderedPrefixBudget xs 4 * |t| ^ 4 :=
  recursive_suzuki_defect_ordered_bound hs 1 hhs t



/-- Nonnegativity of the same ordered prefix budget used in the source defect. -/
theorem orderedPrefixBudget_nonneg (xs : List (Matrix I I ℂ)) (p : ℕ) :
    0 ≤ orderedPrefixBudget xs p :=
  Finset.sum_nonneg (fun j _ =>
    pfOrderedAdBudget_nonneg (xs.take j.val) (xs.getD j.val 0) p LinearMap.id)

/-- Signed-time one-segment error from the genuine ordered source defect. -/
theorem actual_matched_local_ordered_bound (xs : List (Matrix I I ℂ))
    (H : Matrix I I ℂ) (p : ℕ) (hp : 0 < p)
    (hc : ∀ n ≤ p, suzukiSeries xs n = ((n.factorial : ℝ)⁻¹) • H ^ n)
    (hxs : ∀ X ∈ xs, Xᴴ = -X) (hH : Hᴴ = -H) (t : ℝ) :
    ‖suzukiExponentialWord xs t - NormedSpace.exp (t • H)‖ ≤
      orderedPrefixBudget xs p * |t| ^ (p + 1) / (p + 1 : ℕ) := by
  rw [pf_word_duhamel]
  apply pf_norm_integral_power_bound _ t _ p (orderedPrefixBudget_nonneg xs p)
  intro u _
  have hd := actual_matched_defect_ordered_bound xs H p hp hc hxs u
  rw [pf_actual_left_defect] at hd
  have hA := l2_norm_unitary_le_one (general_trotter_exp_unitary H (t-u) hH)
  have hS := l2_norm_unitary_le_one (pf_word_unitary xs u hxs)
  calc
    _ ≤ ‖NormedSpace.exp ((t-u) • H)‖ *
        (‖pfLeftGenerator xs u-H‖ * ‖suzukiExponentialWord xs u‖) :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖pfLeftGenerator xs u-H‖ * 1) := by gcongr
    _ = ‖pfLeftGenerator xs u-H‖ := by ring
    _ ≤ _ := hd

/-- Exact scalar normalization; the ordered budget already contains inverse factorials. -/
theorem ordered_segment_budget (B t : ℝ) (p r : ℕ) (hr : 0 < r) :
    (r : ℝ) * (B * |t/r| ^ (p+1) / (p+1 : ℕ)) =
      B * |t| ^ (p+1) / (((p+1 : ℕ) : ℝ) * (r : ℝ)^p) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_div, abs_of_pos hrR, div_pow, pow_succ]
  field_simp
  ring

/-- All positive segment counts use the very same word and its unscaled prefix budget. -/
theorem actual_matched_segmented_ordered_bound (xs : List (Matrix I I ℂ))
    (H : Matrix I I ℂ) (p r : ℕ) (hp : 0 < p) (hr : 0 < r)
    (hc : ∀ n ≤ p, suzukiSeries xs n = ((n.factorial : ℝ)⁻¹) • H ^ n)
    (hxs : ∀ X ∈ xs, Xᴴ = -X) (hH : Hᴴ = -H) (t : ℝ) :
    ‖suzukiExponentialWord xs (t/r)^r - NormedSpace.exp (t • H)‖ ≤
      orderedPrefixBudget xs p * |t| ^ (p+1) /
        (((p+1 : ℕ) : ℝ) * (r : ℝ)^p) := by
  rw [← pf_segment_ideal_pow H t r hr]
  have hh := pf_unitary_power_error _ _ (pf_word_unitary xs (t/r) hxs)
    (general_trotter_exp_unitary H (t/r) hH) r
  apply (hh.trans (mul_le_mul_of_nonneg_left
    (actual_matched_local_ordered_bound xs H p hp hc hxs hH (t/r))
    (Nat.cast_nonneg r))).trans_eq
  exact ordered_segment_budget _ t p r hr

omit [Fintype I] in
private theorem sum_antiHermitian (hs : List (Matrix I I ℂ))
    (hhs : ∀ X ∈ hs, Xᴴ = -X) : hs.sumᴴ = -hs.sum := by
  induction hs with
  | nil => simp
  | cons X xs ih =>
    simp only [List.sum_cons, Matrix.conjTranspose_add, hhs X (by simp),
      ih (by intro Y hY; exact hhs Y (by simp [hY])), neg_add]

/-- Actual uncompressed Suzuki execution, unitary output, exact visits, and ordered error. -/
theorem recursive_suzuki_ordered_simulation_and_cost
    (hs : List (Matrix I I ℂ)) (k r : ℕ) (t : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r) :
    let w := recursiveSuzukiWord hs k t r
    let p := 2 * (k+1)
    w.prod ∈ Matrix.unitaryGroup I ℂ ∧ w.length = r * (2 * hs.length * 5^k) ∧
      ‖w.prod - NormedSpace.exp (t • hs.sum)‖ ≤
        orderedPrefixBudget (recursiveSuzukiGenerators hs k) p * |t|^(p+1) /
          (((p+1 : ℕ) : ℝ) * (r : ℝ)^p) := by
  obtain ⟨hu, hl, _⟩ := recursive_suzuki_actual_simulation_and_cost I hs k r t hhs hr
  refine ⟨hu, hl, ?_⟩
  have hw : (recursiveSuzukiWord hs k t r).prod =
      suzukiExponentialWord (recursiveSuzukiGenerators hs k) (t/r)^r :=
    pf_segment_word_prod _ t r
  rw [hw]
  exact actual_matched_segmented_ordered_bound _ hs.sum _ r (by omega) hr
    (recursive_suzuki_all_even_order_coefficients I hs k)
    (recursiveSuzukiGenerators_antiHermitian hs k hhs) (sum_antiHermitian hs hhs) t

#print axioms orderedPrefixBudget_nonneg
#print axioms actual_matched_local_ordered_bound
#print axioms ordered_segment_budget
#print axioms actual_matched_segmented_ordered_bound
#print axioms recursive_suzuki_ordered_simulation_and_cost

-- Literal fourth-order execution, including its original factor count.
example (hs : List (Matrix I I ℂ)) (r : ℕ) (t : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r) :
    let w := recursiveSuzukiWord hs 1 t r
    w.prod ∈ Matrix.unitaryGroup I ℂ ∧ w.length = r * (10 * hs.length) ∧
      ‖w.prod - NormedSpace.exp (t • hs.sum)‖ ≤
        orderedPrefixBudget (recursiveSuzukiGenerators hs 1) 4 * |t|^5 /
          (5 * (r : ℝ)^4) := by
  simpa only [Nat.cast_ofNat, show 2*(1+1) = 4 by decide, show 4+1 = 5 by decide,
    pow_one, show 2*hs.length*5 = 10*hs.length by omega] using!
    recursive_suzuki_ordered_simulation_and_cost hs 1 r t hhs hr



/-- Exact-real positive segment count, using the unchanged ordered budget. -/
def orderedSegmentCount (B t ε : ℝ) (p : ℕ) : ℕ :=
  max 1 (Nat.ceil ((B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * ε)) ^ ((1 : ℝ)/p)))

/-- The explicit root-and-ceiling choice satisfies the ordered scalar budget. -/
theorem ordered_selected_scalar_budget (B t ε : ℝ) (p : ℕ)
    (hB : 0 ≤ B) (hε : 0 < ε) (hp : 0 < p) :
    let r := orderedSegmentCount B t ε p
    0 < r ∧ B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * (r : ℝ)^p) ≤ ε := by
  let a := B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * ε)
  let r := orderedSegmentCount B t ε p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hf : (0 : ℝ) < (p+1 : ℕ) := by exact_mod_cast Nat.succ_pos p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hceil : a^((1 : ℝ)/p) ≤ (r : ℝ) := (Nat.le_ceil _).trans (by
    have hc : Nat.ceil (a^((1 : ℝ)/p)) ≤ r := le_max_right _ _
    exact_mod_cast hc)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hceil hpR.le
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hpR.ne',
    Real.rpow_one, Real.rpow_natCast] at hpow
  have hnum := (div_le_iff₀ (mul_pos hf hε)).mp hpow
  refine ⟨hr, ?_⟩
  apply (div_le_iff₀ (mul_pos hf (pow_pos hrR p))).mpr
  convert hnum using 1
  ring

/-- No positive-budget premise is hidden in the ceiling: vanishing numerator selects one. -/
theorem orderedSegmentCount_of_zero (B t ε : ℝ) (p : ℕ) (hp : 0 < p)
    (hzero : B * |t|^(p+1) = 0) :
    orderedSegmentCount B t ε p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (1 : ℝ)/(p : ℝ) ≠ 0 := div_ne_zero one_ne_zero hp0
  unfold orderedSegmentCount
  rw [hzero, zero_div, Real.zero_rpow he]
  norm_num

/-- The exact-real selection increases the continuous threshold by at most one. -/
theorem orderedSegmentCount_le (B t ε : ℝ) (p : ℕ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    (orderedSegmentCount B t ε p : ℝ) ≤
      1 + (B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * ε)) ^ ((1 : ℝ)/p) := by
  let a := (B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * ε)) ^ ((1 : ℝ)/p)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  change ((max 1 (Nat.ceil a) : ℕ) : ℝ) ≤ 1+a
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) ((Nat.ceil_lt_add_one ha).le.trans_eq (by ring))

/-- The selected actual word achieves epsilon with the original exponential-visit ledger. -/
theorem recursive_suzuki_ordered_selected
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t ε : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hε : 0 < ε) :
    let p := 2 * (k+1)
    let B := orderedPrefixBudget (recursiveSuzukiGenerators hs k) p
    let r := orderedSegmentCount B t ε p
    let w := recursiveSuzukiWord hs k t r
    0 < r ∧ w.prod ∈ Matrix.unitaryGroup I ℂ ∧
      w.length = r * (2 * hs.length * 5^k) ∧
      ‖w.prod - NormedSpace.exp (t • hs.sum)‖ ≤ ε := by
  have hb := ordered_selected_scalar_budget
    (orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*(k+1))) t ε (2*(k+1))
    (orderedPrefixBudget_nonneg _ _) hε (by omega)
  obtain ⟨hu, hl, he⟩ := recursive_suzuki_ordered_simulation_and_cost hs k _ t hhs hb.1
  exact ⟨hb.1, hu, hl, he.trans hb.2⟩

#print axioms ordered_selected_scalar_budget
#print axioms orderedSegmentCount_of_zero
#print axioms orderedSegmentCount_le
#print axioms recursive_suzuki_ordered_selected

-- Both degenerate numerator cases retain a positive, valid segment count.
example (t ε : ℝ) : orderedSegmentCount 0 t ε 4 = 1 :=
  orderedSegmentCount_of_zero 0 t ε 4 (by decide) (by simp)

example (B ε : ℝ) : orderedSegmentCount B 0 ε 4 = 1 :=
  orderedSegmentCount_of_zero B 0 ε 4 (by decide) (by simp)

-- This consumer restates the literal fourth-order selector, error and visits.
example (hs : List (Matrix I I ℂ)) (t ε : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hε : 0 < ε) :
    let B := orderedPrefixBudget (recursiveSuzukiGenerators hs 1) 4
    let r := max 1 (Nat.ceil ((B * |t|^5 / (5*ε)) ^ ((1 : ℝ)/4)))
    let w := recursiveSuzukiWord hs 1 t r
    0 < r ∧ w.prod ∈ Matrix.unitaryGroup I ℂ ∧
      w.length = r * (10*hs.length) ∧
      ‖w.prod - NormedSpace.exp (t • hs.sum)‖ ≤ ε := by
  simpa only [Nat.cast_ofNat, orderedSegmentCount, show 2*(1+1) = 4 by decide,
    show 4+1 = 5 by decide, pow_one,
    show 2*hs.length*5 = 10*hs.length by omega] using!
    recursive_suzuki_ordered_selected hs 1 t ε hhs hε



private theorem actual_suzuki_unitary_entries (hs : List (Matrix I I ℂ))
    (k r : ℕ) (t : ℝ) (hhs : ∀ X ∈ hs, Xᴴ = -X) :
    ∀ U ∈ recursiveSuzukiWord hs k t r, U ∈ Matrix.unitaryGroup I ℂ := by
  intro U hU
  obtain ⟨xs, hxs, hU⟩ := List.mem_flatten.mp hU
  have hxs' := List.eq_of_mem_replicate hxs
  subst xs
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hU
  exact general_trotter_exp_unitary X (t/r)
    (recursiveSuzukiGenerators_antiHermitian hs k hhs X hX)

/-- Allocate half the error over all visits, including the empty-word boundary. -/
theorem ordered_factor_error_budget (L : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (L : ℝ) * (ε / (2 * ((max 1 L : ℕ) : ℝ))) ≤ ε/2 := by
  have hM : (0 : ℝ) < (max 1 L : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 L))
  have hLM : (L : ℝ) ≤ (max 1 L : ℕ) := by
    exact_mod_cast (le_max_right 1 L)
  calc
    _ ≤ ((max 1 L : ℕ) : ℝ) * (ε / (2 * ((max 1 L : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hLM (by positivity)
    _ = ε/2 := by field_simp

/-- A sufficient precision at every position of the selected full word yields total epsilon.
The equal-length and unitary-implementation conditions are explicit inputs. -/
theorem recursive_suzuki_ordered_selected_noisy
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t ε : ℝ)
    (V : List (Matrix I I ℂ)) (hhs : ∀ X ∈ hs, Xᴴ = -X) (hε : 0 < ε) :
    let p := 2 * (k+1)
    let B := orderedPrefixBudget (recursiveSuzukiGenerators hs k) p
    let r := orderedSegmentCount B t (ε/2) p
    let w := recursiveSuzukiWord hs k t r
    V.length = w.length →
    (∀ U ∈ V, U ∈ Matrix.unitaryGroup I ℂ) →
    (∀ j : ℕ, j < V.length →
      ‖V.getD j 0 - w.getD j 0‖ ≤ ε / (2 * ((max 1 V.length : ℕ) : ℝ))) →
    V.prod ∈ Matrix.unitaryGroup I ℂ ∧ V.length = r * (2 * hs.length * 5^k) ∧
      ‖V.prod - NormedSpace.exp (t • hs.sum)‖ ≤ ε := by
  try dsimp only
  intro hlen hV hn
  let p := 2 * (k+1)
  let B := orderedPrefixBudget (recursiveSuzukiGenerators hs k) p
  let r := orderedSegmentCount B t (ε/2) p
  let w := recursiveSuzukiWord hs k t r
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨_, _, hl, he⟩ := recursive_suzuki_ordered_selected hs k t (ε/2) hhs hhalf
  have hw := recursiveSuzuki_unitary_word_noise V w
    (ε / (2 * ((max 1 V.length : ℕ) : ℝ))) (by positivity) hlen hV
    (actual_suzuki_unitary_entries hs k r t hhs) hn
  refine ⟨(Matrix.unitaryGroup I ℂ).list_prod_mem hV, hlen.trans hl, ?_⟩
  calc
    _ ≤ ‖V.prod-w.prod‖ + ‖w.prod-NormedSpace.exp (t • hs.sum)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/2 + ε/2 :=
      add_le_add (hw.trans (ordered_factor_error_budget V.length ε hε.le)) he
    _ = ε := by ring

#print axioms ordered_factor_error_budget
#print axioms recursive_suzuki_ordered_selected_noisy

-- The full fourth-order implementation uses the final repeated word's length.
example (hs : List (Matrix I I ℂ)) (t ε : ℝ) (V : List (Matrix I I ℂ))
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hε : 0 < ε) :
    let B := orderedPrefixBudget (recursiveSuzukiGenerators hs 1) 4
    let r := max 1 (Nat.ceil ((B * |t|^5 / (5*(ε/2))) ^ ((1 : ℝ)/4)))
    let w := recursiveSuzukiWord hs 1 t r
    V.length = w.length →
    (∀ U ∈ V, U ∈ Matrix.unitaryGroup I ℂ) →
    (∀ j : ℕ, j < V.length →
      ‖V.getD j 0 - w.getD j 0‖ ≤ ε / (2 * ((max 1 V.length : ℕ) : ℝ))) →
    V.prod ∈ Matrix.unitaryGroup I ℂ ∧ V.length = r * (10*hs.length) ∧
      ‖V.prod - NormedSpace.exp (t • hs.sum)‖ ≤ ε := by
  simpa only [Nat.cast_ofNat, orderedSegmentCount, show 2*(1+1) = 4 by decide,
    show 4+1 = 5 by decide, pow_one,
    show 2*hs.length*5 = 10*hs.length by omega] using!
    recursive_suzuki_ordered_selected_noisy hs 1 t ε V hhs hε

/-- The same selected execution has a visit bound with the continuous root threshold. -/
theorem recursive_suzuki_ordered_selected_visits_bound
    (hs : List (Matrix I I ℂ)) (k : ℕ) (t ε : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hε : 0 < ε) :
    let p := 2 * (k+1)
    let B := orderedPrefixBudget (recursiveSuzukiGenerators hs k) p
    let r := orderedSegmentCount B t ε p
    let w := recursiveSuzukiWord hs k t r
    (w.length : ℝ) ≤ ((2 * hs.length * 5^k : ℕ) : ℝ) *
      (1 + (B * |t|^(p+1) / (((p+1 : ℕ) : ℝ) * ε)) ^ ((1 : ℝ)/p)) := by
  obtain ⟨_, _, hl, _⟩ := recursive_suzuki_ordered_selected hs k t ε hhs hε
  try dsimp only
  rw [hl, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right
    (orderedSegmentCount_le _ t ε (2*(k+1)) (orderedPrefixBudget_nonneg _ _) hε)
    (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

#print axioms recursive_suzuki_ordered_selected_visits_bound

end TrotterIntegralResearch
