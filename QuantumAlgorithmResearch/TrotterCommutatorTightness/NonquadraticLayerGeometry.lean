import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticIntervalGeometry
import Mathlib.Order.Interval.Finset.Nat
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical

def IsOnsiteLabel {N : ℕ} (b : Bool) : SourceLabel N → Prop
  | .inl (_, c) => c=b
  | .inr _ => False

def IsBondLabel {N : ℕ} : SourceLabel N → Prop
  | .inl _ => False
  | .inr _ => True

def touchingOnsiteLabels (N lo hi : ℕ) (b : Bool) : Finset (SourceLabel N) :=
  Finset.univ.filter (fun l => IsOnsiteLabel b l ∧ labelTouches lo hi l)

def touchingBondLabels (N lo hi : ℕ) : Finset (SourceLabel N) :=
  Finset.univ.filter (fun l => IsBondLabel l ∧ labelTouches lo hi l)

theorem onsite_touch_inside {N : ℕ} (lo hi : ℕ) (b : Bool) (l : SourceLabel N)
    (hk : IsOnsiteLabel b l) (ht : labelTouches lo hi l) : labelInside lo hi l := by
  rcases l with ⟨j,c⟩ | e
  · simp only [labelTouches] at ht
    simp only [labelInside, labelLo, labelHi]
    omega
  · exact False.elim hk

theorem bond_touch_inside_expanded {N : ℕ} (lo hi : ℕ) (l : SourceLabel N)
    (hk : IsBondLabel l) (ht : labelTouches lo hi l) :
    labelInside (lo-1) (hi+1) l := by
  rcases l with ⟨j,b⟩ | e
  · exact False.elim hk
  · simp only [labelTouches] at ht
    simp only [labelInside, labelLo, labelHi]
    omega

theorem expanded_interval_geometry (lo hi : ℕ) (hlohi : lo ≤ hi) :
    lo-1 ≤ lo ∧ hi ≤ hi+1 ∧ lo-1 ≤ hi+1 ∧
      (hi+1)-(lo-1) ≤ hi-lo+2 := by omega

theorem label_interval_geometry {N : ℕ} (l : SourceLabel N) :
    labelLo l ≤ labelHi l ∧ labelInside (labelLo l) (labelHi l) l ∧
      labelHi l-labelLo l ≤ 2 :=
  ⟨(labelLo_lt_hi l).le, ⟨le_rfl,le_rfl⟩,label_width_le_two l⟩

theorem touchingOnsiteLabels_card_le (N lo hi : ℕ) (b : Bool) :
    (touchingOnsiteLabels N lo hi b).card ≤ hi-lo := by
  have hinj : Set.InjOn (labelLo (N := N))
      (↑(touchingOnsiteLabels N lo hi b) : Set (SourceLabel N)) := by
    intro s hs t ht he
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    rcases s with ⟨j,c⟩ | e
    · rcases t with ⟨k,d⟩ | f
      · have hc : c=b := hs'.1
        have hd : d=b := ht'.1
        have hjk : j=k := Fin.ext he
        cases hjk
        cases hc
        cases hd
        rfl
      · exact False.elim ht'.1
    · exact False.elim hs'.1
  have hsub : (touchingOnsiteLabels N lo hi b).image labelLo ⊆ Finset.Ico lo hi := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    have hs' := (Finset.mem_filter.mp hs).2
    rcases s with ⟨j,c⟩ | e
    · exact Finset.mem_Ico.mpr hs'.2
    · exact False.elim hs'.1
  calc
    _ = ((touchingOnsiteLabels N lo hi b).image labelLo).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico lo hi).card := Finset.card_le_card hsub
    _ = _ := Nat.card_Ico _ _

theorem touchingBondLabels_card_le (N lo hi : ℕ) (hlohi : lo ≤ hi) :
    (touchingBondLabels N lo hi).card ≤ hi-lo+1 := by
  have hinj : Set.InjOn (fun s : SourceLabel N => labelLo s+1)
      (↑(touchingBondLabels N lo hi)) := by
    intro s hs t ht he
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    rcases s with ⟨j,b⟩ | e
    · exact False.elim hs'.1
    · rcases t with ⟨j,b⟩ | f
      · exact False.elim ht'.1
      · have hef : e=f := Fin.ext (by change e.val+1=f.val+1 at he; omega)
        cases hef
        rfl
  have hsub : (touchingBondLabels N lo hi).image (fun s => labelLo s+1) ⊆
      Finset.Ico lo (hi+1) := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    have hs' := (Finset.mem_filter.mp hs).2
    rcases s with ⟨j,b⟩ | e
    · exact False.elim hs'.1
    · have htouch := hs'.2
      change (lo ≤ e.val ∧ e.val < hi) ∨
        (lo ≤ e.val+1 ∧ e.val+1 < hi) at htouch
      apply Finset.mem_Ico.mpr
      change lo ≤ e.val+1 ∧ e.val+1 < hi+1
      omega
  calc
    _ = ((touchingBondLabels N lo hi).image (fun s => labelLo s+1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico lo (hi+1)).card := Finset.card_le_card hsub
    _ = hi+1-lo := Nat.card_Ico _ _
    _ = _ := by omega

/-- Exact occurrence counts by original labels, without a BEq dictionary or
identification of equal evaluated matrices. -/
def labelMultiplicity {N : ℕ} (xs : List (TaggedStage N)) (l : SourceLabel N) : ℕ :=
  (xs.filter (fun z => decide (z.2=l))).length

@[simp] theorem labelMultiplicity_nil {N : ℕ} (l : SourceLabel N) :
    labelMultiplicity [] l = 0 := rfl

theorem labelMultiplicity_cons {N : ℕ} (z : TaggedStage N)
    (xs : List (TaggedStage N)) (l : SourceLabel N) :
    labelMultiplicity (z::xs) l = (if z.2=l then 1 else 0)+labelMultiplicity xs l := by
  by_cases h : z.2=l
  · simp [labelMultiplicity,h,Nat.add_comm]
  · simp [labelMultiplicity,h]

@[simp] theorem labelMultiplicity_append {N : ℕ} (xs ys : List (TaggedStage N))
    (l : SourceLabel N) : labelMultiplicity (xs++ys) l =
      labelMultiplicity xs l+labelMultiplicity ys l := by
  simp only [labelMultiplicity, List.filter_append, List.length_append]

@[simp] theorem labelMultiplicity_reverse {N : ℕ} (xs : List (TaggedStage N))
    (l : SourceLabel N) : labelMultiplicity xs.reverse l = labelMultiplicity xs l := by
  simp only [labelMultiplicity, List.filter_reverse, List.length_reverse]

@[simp] theorem labelMultiplicity_scaleTagged {N : ℕ} (a : ℝ)
    (xs : List (TaggedStage N)) (l : SourceLabel N) :
    labelMultiplicity (scaleTagged a xs) l = labelMultiplicity xs l := by
  simp only [labelMultiplicity, scaleTagged, List.filter_map, List.length_map,
    Function.comp_def]

theorem labelMultiplicity_take_le {N : ℕ} (xs : List (TaggedStage N))
    (n : ℕ) (l : SourceLabel N) : labelMultiplicity (xs.take n) l ≤ labelMultiplicity xs l := by
  have h := labelMultiplicity_append (xs.take n) (xs.drop n) l
  rw [List.take_append_drop] at h
  omega

theorem labelMultiplicity_filter_le {N : ℕ} (xs : List (TaggedStage N))
    (P : TaggedStage N → Bool) (l : SourceLabel N) :
    labelMultiplicity (xs.filter P) l ≤ labelMultiplicity xs l := by
  exact (List.Sublist.filter (fun z => decide (z.2=l))
    (List.filter_sublist (p := P) (l := xs))).length_le

theorem labelMultiplicity_of_nodup_labels {N : ℕ} (xs : List (TaggedStage N))
    (h : (xs.map Prod.snd).Nodup) (l : SourceLabel N) : labelMultiplicity xs l ≤ 1 := by
  let ys := xs.filter (fun z => decide (z.2=l))
  have hsub : List.Sublist (ys.map Prod.snd) (xs.map Prod.snd) :=
    List.Sublist.map Prod.snd (List.filter_sublist (p := fun z => decide (z.2=l)) (l := xs))
  have hy := h.sublist hsub
  have he : ys.map Prod.snd = List.replicate (ys.map Prod.snd).length l := by
    apply List.eq_replicate_of_mem
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  rw [he, List.nodup_replicate] at hy
  simpa only [List.length_map, ys, labelMultiplicity] using hy

private theorem layer_filter_length_eq_sum {N : ℕ} (xs : List (TaggedStage N))
    (s : Finset (SourceLabel N)) :
    (xs.filter (fun z => decide (z.2 ∈ s))).length = ∑ l ∈ s, labelMultiplicity xs l := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp_rw [labelMultiplicity_cons, Finset.sum_add_distrib]
    have hd : (∑ l ∈ s, if z.2=l then 1 else 0) = if z.2 ∈ s then 1 else 0 := by simp
    rw [hd, ← ih]
    by_cases hz : z.2 ∈ s
    · simp [hz,Nat.add_comm]
    · simp [hz]

private theorem layer_filter_length_le {N : ℕ} (xs : List (TaggedStage N))
    (s : Finset (SourceLabel N)) (m : ℕ) (hm : ∀ l, labelMultiplicity xs l ≤ m) :
    (xs.filter (fun z => decide (z.2 ∈ s))).length ≤ m*s.card := by
  rw [layer_filter_length_eq_sum]
  calc
    _ ≤ ∑ _l ∈ s, m := Finset.sum_le_sum (fun l _ => hm l)
    _ = _ := by simp [Nat.mul_comm]

theorem retained_layer_length_onsite {N : ℕ} (b : Bool) (lo hi : ℕ)
    (xs : List (TaggedStage N)) (m : ℕ) (hkind : ∀ z ∈ xs, IsOnsiteLabel b z.2)
    (hm : ∀ l, labelMultiplicity xs l ≤ m) :
    (xs.filter (fun z => decide (labelTouches lo hi z.2))).length ≤ m*(hi-lo) := by
  have he : xs.filter (fun z => decide (labelTouches lo hi z.2)) =
      xs.filter (fun z => decide (z.2 ∈ touchingOnsiteLabels N lo hi b)) := by
    apply List.filter_congr
    intro z hz
    simp only [touchingOnsiteLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      hkind z hz]
  rw [he]
  exact (layer_filter_length_le xs _ m hm).trans
    (Nat.mul_le_mul_left m (touchingOnsiteLabels_card_le N lo hi b))

theorem retained_layer_length_bond {N : ℕ} (lo hi : ℕ) (xs : List (TaggedStage N))
    (m : ℕ) (hlohi : lo ≤ hi) (hkind : ∀ z ∈ xs, IsBondLabel z.2)
    (hm : ∀ l, labelMultiplicity xs l ≤ m) :
    (xs.filter (fun z => decide (labelTouches lo hi z.2))).length ≤ m*(hi-lo+1) := by
  have he : xs.filter (fun z => decide (labelTouches lo hi z.2)) =
      xs.filter (fun z => decide (z.2 ∈ touchingBondLabels N lo hi)) := by
    apply List.filter_congr
    intro z hz
    simp only [touchingBondLabels, Finset.mem_filter, Finset.mem_univ, true_and, hkind z hz]
  rw [he]
  exact (layer_filter_length_le xs _ m hm).trans
    (Nat.mul_le_mul_left m (touchingBondLabels_card_le N lo hi hlohi))

theorem retained_onsite_once {N : ℕ} (b : Bool) (lo hi : ℕ) (xs : List (TaggedStage N))
    (hkind : ∀ z ∈ xs, IsOnsiteLabel b z.2) (hm : ∀ l, labelMultiplicity xs l ≤ 1) :
    (xs.filter (fun z => decide (labelTouches lo hi z.2))).length ≤ hi-lo := by
  simpa only [one_mul] using retained_layer_length_onsite b lo hi xs 1 hkind hm

theorem retained_bond_twice {N : ℕ} (lo hi : ℕ) (xs : List (TaggedStage N))
    (hlohi : lo ≤ hi) (hkind : ∀ z ∈ xs, IsBondLabel z.2)
    (hm : ∀ l, labelMultiplicity xs l ≤ 2) :
    (xs.filter (fun z => decide (labelTouches lo hi z.2))).length ≤ 2*(hi-lo+1) :=
  retained_layer_length_bond lo hi xs 2 hlohi hkind hm

#print axioms onsite_touch_inside
#print axioms bond_touch_inside_expanded
#print axioms expanded_interval_geometry
#print axioms label_interval_geometry
#print axioms touchingOnsiteLabels_card_le
#print axioms touchingBondLabels_card_le
#print axioms labelMultiplicity_nil
#print axioms labelMultiplicity_cons
#print axioms labelMultiplicity_append
#print axioms labelMultiplicity_reverse
#print axioms labelMultiplicity_scaleTagged
#print axioms labelMultiplicity_take_le
#print axioms labelMultiplicity_filter_le
#print axioms labelMultiplicity_of_nodup_labels
#print axioms retained_layer_length_onsite
#print axioms retained_layer_length_bond
#print axioms retained_onsite_once
#print axioms retained_bond_twice
end TrotterNonquadraticResearch
