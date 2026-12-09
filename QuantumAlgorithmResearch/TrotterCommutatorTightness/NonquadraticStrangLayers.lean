import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCommutingLayer
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLayerGeometry
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Five commuting layers for the formal exponential product of every
prefix of an actual scaled Strang block. Original positions are retained. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators

def strangPrefix (N : ℕ) (c : ℝ) (n : ℕ) : List (TaggedStage N) :=
  (scaleTagged c (taggedStages N 0)).take n

def strangForwardPrefix (N : ℕ) (c : ℝ) (n : ℕ) : List (TaggedStage N) :=
  ((sourceLabels N).take n).map (fun l => (c/2,l))

def strangBackwardPrefix (N : ℕ) (c : ℝ) (n : ℕ) : List (TaggedStage N) :=
  ((sourceLabels N).reverse.take (n-(sourceLabels N).length)).map (fun l => (c/2,l))

def strangLayers (N : ℕ) (c : ℝ) (n : ℕ) : List (List (TaggedStage N)) :=
  [(strangForwardPrefix N c n).filter (fun z => decide (IsOnsiteLabel false z.2)),
   (strangForwardPrefix N c n).filter (fun z => decide (IsOnsiteLabel true z.2)),
   (strangForwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2)) ++
     (strangBackwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2)),
   (strangBackwardPrefix N c n).filter (fun z => decide (IsOnsiteLabel true z.2)),
   (strangBackwardPrefix N c n).filter (fun z => decide (IsOnsiteLabel false z.2))]

theorem strangPrefix_split (N : ℕ) (c : ℝ) (n : ℕ) :
    strangPrefix N c n = strangForwardPrefix N c n ++ strangBackwardPrefix N c n := by
  simp [strangPrefix, strangForwardPrefix, strangBackwardPrefix, scaleTagged,
    taggedStages, taggedSource, List.take_append, List.map_map,
    List.map_reverse, Function.comp_def, div_eq_mul_inv]

private theorem prod_stable_partition {α M : Type} [Monoid M] (xs : List α)
    (P : α → Prop) [DecidablePred P] (F : α → M)
    (h : xs.Pairwise (fun x y => ¬ P x → P y → Commute (F x) (F y))) :
    (xs.map F).prod = ((xs.filter (fun x => decide (P x))).map F).prod *
      ((xs.filter (fun x => decide (¬ P x))).map F).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := h.of_cons
    by_cases hx : P x
    · simp [hx, ih ht, mul_assoc]
    · have hc : Commute (F x) (((xs.filter (fun x => decide (P x))).map F).prod) := by
        apply Commute.list_prod_right
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        have hy' := List.mem_filter.mp hy
        exact (List.rel_of_pairwise_cons h hy'.1) hx (of_decide_eq_true hy'.2)
      calc
        _ = F x * (((xs.filter (fun x => decide (P x))).map F).prod *
            ((xs.filter (fun x => decide (¬ P x))).map F).prod) := by
          rw [List.map_cons, List.prod_cons, ih ht]
        _ = ((xs.filter (fun x => decide (P x))).map F).prod *
            (F x * ((xs.filter (fun x => decide (¬ P x))).map F).prod) := by
          rw [← mul_assoc, hc.eq, mul_assoc]
        _ = _ := by simp [hx]

theorem sourceSeriesWord_stablePartition {N : ℕ} (xs : List (TaggedStage N))
    (a : ℝ) (P : TaggedStage N → Prop) [DecidablePred P]
    (h : xs.Pairwise (fun x y => ¬ P x → P y → Commute (taggedValue x) (taggedValue y))) :
    sourceSeriesWord xs a =
      sourceSeriesWord (xs.filter (fun x => decide (P x))) a *
      sourceSeriesWord (xs.filter (fun x => decide (¬ P x))) a := by
  apply prod_stable_partition
  apply h.imp
  intro x y hxy hx hy
  exact sourceSeriesExp_commute x y a a (hxy hx hy)

private def sourceRank {N : ℕ} : SourceLabel N → ℕ
  | .inl (j,false) => 2*j.val
  | .inl (j,true) => 2*j.val+1
  | .inr e => 2*N+e.val

private def sourceGroup {N : ℕ} : SourceLabel N → ℕ
  | .inl (_,false) => 0
  | .inl (_,true) => 1
  | .inr _ => 2

private theorem sourceGroup_le {N : ℕ} (l : SourceLabel N) : sourceGroup l ≤ 2 := by
  rcases l with ⟨j,b⟩ | e
  · cases b <;> norm_num [sourceGroup]
  · norm_num [sourceGroup]

private theorem sourceGroup_zero {N : ℕ} (l : SourceLabel N) :
    sourceGroup l = 0 ↔ IsOnsiteLabel false l := by
  rcases l with ⟨j,b⟩ | e
  · cases b <;> simp [sourceGroup, IsOnsiteLabel]
  · simp [sourceGroup, IsOnsiteLabel]

private theorem sourceGroup_one {N : ℕ} (l : SourceLabel N) :
    sourceGroup l = 1 ↔ IsOnsiteLabel true l := by
  rcases l with ⟨j,b⟩ | e
  · cases b <;> simp [sourceGroup, IsOnsiteLabel]
  · simp [sourceGroup, IsOnsiteLabel]

private theorem sourceGroup_two {N : ℕ} (l : SourceLabel N) :
    sourceGroup l = 2 ↔ IsBondLabel l := by
  rcases l with ⟨j,b⟩ | e
  · cases b <;> simp [sourceGroup, IsBondLabel]
  · simp [sourceGroup, IsBondLabel]

private theorem sourceLabels_rank (N : ℕ) :
    (sourceLabels N).Pairwise (fun x y => sourceRank x < sourceRank y) := by
  have hf : (List.finRange N).Pairwise (fun i j : Fin N => i.val < j.val) := by
    simp only [List.finRange, List.pairwise_ofFn]
    intro i j hij
    exact hij
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro j _
      simp [sourceRank]
    · apply hf.imp
      intro i j hij x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [sourceRank] <;> omega
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    simp only [sourceRank]
    omega
  · intro x hx y hy
    obtain ⟨j,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hy
    have hj := j.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [sourceRank] <;> omega

private theorem rank_inversion_not_potential {N : ℕ} (x y : SourceLabel N)
    (hr : sourceRank x < sourceRank y) (hg : sourceGroup y < sourceGroup x) :
    ¬ potentialPair x y := by
  intro h
  rcases x with ⟨i,b⟩ | e <;> rcases y with ⟨j,c⟩ | f
  · change i=j ∧ b≠c at h
    rcases h with ⟨rfl,hbc⟩
    cases b <;> cases c <;> simp_all [sourceRank, sourceGroup]
  · cases b <;> simp_all [sourceGroup]
  · have hj := j.isLt
    cases c <;> simp only [sourceRank] at hr <;> omega
  · exact h

private theorem stage_commute_of_not_potential {N : ℕ} (x y : TaggedStage N)
    (h : ¬ potentialPair x.2 y.2) : Commute (taggedValue x) (taggedValue y) := by
  have hc : Commute (labelJoint x.2) (labelJoint y.2) :=
    sub_eq_zero.mp (source_comm_zero_of_not_potential x.2 y.2 h)
  exact (hc.smul_left x.1).smul_right y.1

private theorem forward_inversion_commute {N : ℕ} (x y : TaggedStage N)
    (hr : sourceRank x.2 < sourceRank y.2) (hg : sourceGroup y.2 < sourceGroup x.2) :
    Commute (taggedValue x) (taggedValue y) :=
  stage_commute_of_not_potential x y (rank_inversion_not_potential x.2 y.2 hr hg)

private theorem filter_group_other {N : ℕ} (xs : List (TaggedStage N))
    (i j : ℕ) (hij : i ≠ j) :
    (xs.filter (fun z => decide (sourceGroup z.2 ≠ i))).filter
        (fun z => decide (sourceGroup z.2 = j)) =
      xs.filter (fun z => decide (sourceGroup z.2 = j)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases h : sourceGroup z.2 = j
  · simp [h, Ne.symm hij]
  · simp [h]

private theorem filter_group_rest {N : ℕ} (xs : List (TaggedStage N)) :
    (xs.filter (fun z => decide (sourceGroup z.2 ≠ 0))).filter
        (fun z => decide (sourceGroup z.2 ≠ 1)) =
      xs.filter (fun z => decide (sourceGroup z.2 = 2)) ∧
    (xs.filter (fun z => decide (sourceGroup z.2 ≠ 2))).filter
        (fun z => decide (sourceGroup z.2 ≠ 1)) =
      xs.filter (fun z => decide (sourceGroup z.2 = 0)) := by
  constructor <;> rw [List.filter_filter] <;> apply List.filter_congr <;> intro z _
  all_goals
    rcases z with ⟨a,⟨j,b⟩ | e⟩
    · cases b <;> simp [sourceGroup]
    · simp [sourceGroup]

private theorem forward_word_layers {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ)
    (hr : xs.Pairwise (fun x y => sourceRank x.2 < sourceRank y.2)) :
    sourceSeriesWord xs a =
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 0))) a *
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 1))) a *
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 2))) a := by
  have hA := sourceSeriesWord_stablePartition xs a (fun z => sourceGroup z.2=0)
    (hr.imp (by
      intro x y hxy hx hy
      apply forward_inversion_commute x y hxy
      omega))
  have ht := hr.filter (fun z => decide (sourceGroup z.2 ≠ 0))
  have hB := sourceSeriesWord_stablePartition
    (xs.filter (fun z => decide (sourceGroup z.2 ≠ 0))) a (fun z => sourceGroup z.2=1)
    (ht.imp_of_mem (by
      intro x y hx _ hxy hxn hy
      have hx0 : sourceGroup x.2 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hx).2
      have hle := sourceGroup_le x.2
      apply forward_inversion_commute x y hxy
      omega))
  rw [filter_group_other xs 0 1 (by decide), (filter_group_rest xs).1] at hB
  rw [hA, hB, mul_assoc]

private theorem backward_word_layers {N : ℕ} (xs : List (TaggedStage N)) (a : ℝ)
    (hr : xs.Pairwise (fun x y => sourceRank y.2 < sourceRank x.2)) :
    sourceSeriesWord xs a =
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 2))) a *
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 1))) a *
      sourceSeriesWord (xs.filter (fun z => decide (sourceGroup z.2 = 0))) a := by
  have hC := sourceSeriesWord_stablePartition xs a (fun z => sourceGroup z.2=2)
    (hr.imp (by
      intro x y hxy hx hy
      have hle := sourceGroup_le x.2
      apply Commute.symm
      apply forward_inversion_commute y x hxy
      omega))
  have ht := hr.filter (fun z => decide (sourceGroup z.2 ≠ 2))
  have hB := sourceSeriesWord_stablePartition
    (xs.filter (fun z => decide (sourceGroup z.2 ≠ 2))) a (fun z => sourceGroup z.2=1)
    (ht.imp_of_mem (by
      intro x y hx _ hxy hxn hy
      have hx2 : sourceGroup x.2 ≠ 2 := of_decide_eq_true (List.mem_filter.mp hx).2
      have hle := sourceGroup_le x.2
      apply Commute.symm
      apply forward_inversion_commute y x hxy
      omega))
  rw [filter_group_other xs 2 1 (by decide), (filter_group_rest xs).2] at hB
  rw [hC, hB, mul_assoc]

private theorem forward_prefix_rank (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangForwardPrefix N c n).Pairwise (fun x y => sourceRank x.2 < sourceRank y.2) :=
  ((sourceLabels_rank N).take).map _ (fun _ _ h => h)

private theorem backward_prefix_rank (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangBackwardPrefix N c n).Pairwise (fun x y => sourceRank y.2 < sourceRank x.2) := by
  have h : (sourceLabels N).reverse.Pairwise (fun x y => sourceRank y < sourceRank x) :=
    List.pairwise_reverse.mpr (sourceLabels_rank N)
  exact (h.take).map _ (fun _ _ h => h)

theorem strangPrefix_product_layers (N : ℕ) (c a : ℝ) (n : ℕ) :
    sourceSeriesWord (strangPrefix N c n) a =
      ((strangLayers N c n).map (fun layer => sourceSeriesWord layer a)).prod := by
  rw [strangPrefix_split, sourceSeriesWord_append]
  rw [forward_word_layers _ a (forward_prefix_rank N c n),
    backward_word_layers _ a (backward_prefix_rank N c n)]
  simp only [sourceGroup_zero, sourceGroup_one, sourceGroup_two]
  simp only [strangLayers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, sourceSeriesWord_append]
  simp only [mul_assoc]

theorem strangLayers_length (N : ℕ) (c : ℝ) (n : ℕ) : (strangLayers N c n).length = 5 := rfl


private theorem forward_prefix_nodup (N : ℕ) (c : ℝ) (n : ℕ) :
    ((strangForwardPrefix N c n).map Prod.snd).Nodup := by
  have h := (sourceLabels_nodup N).sublist (List.take_sublist n (sourceLabels N))
  simpa only [strangForwardPrefix, List.map_map, Function.comp_def, List.map_id'] using h

private theorem backward_prefix_nodup (N : ℕ) (c : ℝ) (n : ℕ) :
    ((strangBackwardPrefix N c n).map Prod.snd).Nodup := by
  have hr := (List.nodup_reverse.mpr (sourceLabels_nodup N))
  have h := hr.sublist (List.take_sublist (n-(sourceLabels N).length) (sourceLabels N).reverse)
  simpa only [strangBackwardPrefix, List.map_map, Function.comp_def, List.map_id'] using h

theorem strangLayers_onsite_kind (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin 5)
    (hi : i.val ≠ 2) :
    ∀ z ∈ (strangLayers N c n).getD i.val [],
      IsOnsiteLabel (decide (i.val=1 ∨ i.val=3)) z.2 := by
  fin_cases i <;> simp_all [strangLayers, List.mem_filter]

theorem strangLayers_bond_kind (N : ℕ) (c : ℝ) (n : ℕ) :
    ∀ z ∈ (strangLayers N c n).getD 2 [], IsBondLabel z.2 := by
  intro z hz
  change z ∈ (strangForwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2)) ++
    (strangBackwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2)) at hz
  rcases List.mem_append.mp hz with hz | hz <;>
    exact of_decide_eq_true (List.mem_filter.mp hz).2

theorem strangLayers_multiplicity (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin 5)
    (l : SourceLabel N) :
    labelMultiplicity ((strangLayers N c n).getD i.val []) l ≤ if i.val=2 then 2 else 1 := by
  have hf := labelMultiplicity_of_nodup_labels _ (forward_prefix_nodup N c n) l
  have hb := labelMultiplicity_of_nodup_labels _ (backward_prefix_nodup N c n) l
  fin_cases i
  · exact (labelMultiplicity_filter_le _ _ l).trans hf
  · exact (labelMultiplicity_filter_le _ _ l).trans hf
  · change labelMultiplicity
      ((strangForwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2)) ++
        (strangBackwardPrefix N c n).filter (fun z => decide (IsBondLabel z.2))) l ≤ 2
    rw [labelMultiplicity_append]
    have hff := (labelMultiplicity_filter_le (strangForwardPrefix N c n)
      (fun z => decide (IsBondLabel z.2)) l).trans hf
    have hbb := (labelMultiplicity_filter_le (strangBackwardPrefix N c n)
      (fun z => decide (IsBondLabel z.2)) l).trans hb
    omega
  · exact (labelMultiplicity_filter_le _ _ l).trans hb
  · exact (labelMultiplicity_filter_le _ _ l).trans hb

private theorem same_group_not_potential {N : ℕ} (x y : SourceLabel N)
    (h : sourceGroup x = sourceGroup y) : ¬ potentialPair x y := by
  rcases x with ⟨i,b⟩ | e <;> rcases y with ⟨j,c⟩ | f
  · cases b <;> cases c <;> simp_all [sourceGroup, potentialPair]
  · cases b <;> simp_all [sourceGroup]
  · cases c <;> simp_all [sourceGroup]
  · simp [potentialPair]

private theorem homogeneous_commute {N : ℕ} (xs : List (TaggedStage N)) (g : ℕ)
    (h : ∀ z ∈ xs, sourceGroup z.2 = g) : layerCommute xs := by
  intro x hx y hy
  exact stage_commute_of_not_potential x y
    (same_group_not_potential x.2 y.2 ((h x hx).trans (h y hy).symm))

theorem strangLayers_commute (N : ℕ) (c : ℝ) (n : ℕ) :
    ∀ layer ∈ strangLayers N c n, layerCommute layer := by
  intro layer hl
  simp only [strangLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · apply homogeneous_commute _ 0
    intro z hz
    exact (sourceGroup_zero z.2).mpr (of_decide_eq_true (List.mem_filter.mp hz).2)
  · apply homogeneous_commute _ 1
    intro z hz
    exact (sourceGroup_one z.2).mpr (of_decide_eq_true (List.mem_filter.mp hz).2)
  · apply homogeneous_commute _ 2
    intro z hz
    rcases List.mem_append.mp hz with hz | hz <;>
      exact (sourceGroup_two z.2).mpr (of_decide_eq_true (List.mem_filter.mp hz).2)
  · apply homogeneous_commute _ 1
    intro z hz
    exact (sourceGroup_one z.2).mpr (of_decide_eq_true (List.mem_filter.mp hz).2)
  · apply homogeneous_commute _ 0
    intro z hz
    exact (sourceGroup_zero z.2).mpr (of_decide_eq_true (List.mem_filter.mp hz).2)

private theorem forward_partition_perm {N : ℕ} (xs : List (TaggedStage N)) :
    ((xs.filter (fun z => decide (sourceGroup z.2=0))) ++
      (xs.filter (fun z => decide (sourceGroup z.2=1))) ++
      (xs.filter (fun z => decide (sourceGroup z.2=2)))).Perm xs := by
  have h0 : ((xs.filter (fun z => decide (sourceGroup z.2=0))) ++
      (xs.filter (fun z => decide (sourceGroup z.2≠0)))).Perm xs := by
    simpa only [decide_not] using
      List.filter_append_perm (fun z => decide (sourceGroup z.2=0)) xs
  have h1 := List.filter_append_perm (fun z => decide (sourceGroup z.2=1))
    (xs.filter (fun z => decide (sourceGroup z.2≠0)))
  simp only [← decide_not] at h1
  rw [filter_group_other xs 0 1 (by decide), (filter_group_rest xs).1] at h1
  simpa only [List.append_assoc] using (List.Perm.append_left _ h1).trans h0

private theorem backward_partition_perm {N : ℕ} (xs : List (TaggedStage N)) :
    ((xs.filter (fun z => decide (sourceGroup z.2=2))) ++
      (xs.filter (fun z => decide (sourceGroup z.2=1))) ++
      (xs.filter (fun z => decide (sourceGroup z.2=0)))).Perm xs := by
  have h2 : ((xs.filter (fun z => decide (sourceGroup z.2=2))) ++
      (xs.filter (fun z => decide (sourceGroup z.2≠2)))).Perm xs := by
    simpa only [decide_not] using
      List.filter_append_perm (fun z => decide (sourceGroup z.2=2)) xs
  have h1 := List.filter_append_perm (fun z => decide (sourceGroup z.2=1))
    (xs.filter (fun z => decide (sourceGroup z.2≠2)))
  simp only [← decide_not] at h1
  rw [filter_group_other xs 2 1 (by decide), (filter_group_rest xs).2] at h1
  simpa only [List.append_assoc] using (List.Perm.append_left _ h1).trans h2

/-- The normalization only permutes original occurrences. Even the two
central C visits remain in the layer list as separate tagged positions. -/
theorem strangPrefix_perm_layers (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangPrefix N c n).Perm (strangLayers N c n).flatten := by
  have h := (forward_partition_perm (strangForwardPrefix N c n)).append
    (backward_partition_perm (strangBackwardPrefix N c n))
  rw [strangPrefix_split]
  simpa only [strangLayers, sourceGroup_zero, sourceGroup_one, sourceGroup_two,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h.symm

theorem strangLayers_flatten_length (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangLayers N c n).flatten.length = (strangPrefix N c n).length :=
  (strangPrefix_perm_layers N c n).length_eq.symm

theorem strangLayers_total_multiplicity (N : ℕ) (c : ℝ) (n : ℕ) (l : SourceLabel N) :
    labelMultiplicity (strangLayers N c n).flatten l = labelMultiplicity (strangPrefix N c n) l := by
  unfold labelMultiplicity
  exact ((strangPrefix_perm_layers N c n).filter
    (fun z : TaggedStage N => decide (z.2=l))).length_eq.symm


theorem strangLayers_gate_mem (N : ℕ) (c : ℝ) (n : ℕ) :
    ∀ layer ∈ strangLayers N c n, ∀ z ∈ layer, z ∈ strangPrefix N c n := by
  intro layer hl z hz
  exact (strangPrefix_perm_layers N c n).mem_iff.mpr
    (List.mem_flatten.mpr ⟨layer,hl,hz⟩)

theorem strangPrefix_length (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangPrefix N c n).length = min n (2*(3*N-1)) := by
  simp [strangPrefix, scaleTagged, taggedStages_length]

#print axioms strangPrefix
#print axioms strangForwardPrefix
#print axioms strangBackwardPrefix
#print axioms strangLayers
#print axioms strangPrefix_split
#print axioms sourceSeriesWord_stablePartition
#print axioms strangPrefix_product_layers
#print axioms strangLayers_length
#print axioms strangLayers_onsite_kind
#print axioms strangLayers_bond_kind
#print axioms strangLayers_multiplicity
#print axioms strangLayers_commute
#print axioms strangPrefix_perm_layers
#print axioms strangLayers_flatten_length
#print axioms strangLayers_total_multiplicity
#print axioms strangLayers_gate_mem
#print axioms strangPrefix_length
end TrotterNonquadraticResearch
