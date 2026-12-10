import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Counting
import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Cuts
import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Readout
import Mathlib.Data.List.OfFn

/-! Connecting a whole bipartite instance to the shared path marginal. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- One block for each edge and repeat, plus an isolated wire for each vertex. -/
abbrev HardPort {L R : Type*} (E : Finset (L × R)) (h : ℕ) :=
  ForestPort (↥E × Fin h) (L ⊕ R)

/-- The construction has three wires per repeated edge and one isolated wire per source vertex. -/
theorem hardPort_card {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (h : ℕ) :
    Fintype.card (HardPort E h) = 3 * h * E.card + (Fintype.card L + Fintype.card R) := by
  simp [HardPort, ForestPort, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The outer ports belong to the left endpoint and the center belongs to the right endpoint. -/
def portOwner {L R : Type*} {E : Finset (L × R)} {h : ℕ} : HardPort E h → L ⊕ R
  | .inl ((e, _), i) => if i = 1 then .inr e.val.2 else .inl e.val.1
  | .inr v => v

/-- The dedicated isolated wire ensures that even an isolated graph vertex has a port. -/
theorem portOwner_surjective {L R : Type*} {E : Finset (L × R)} {h : ℕ} :
    Function.Surjective (@portOwner L R E h) :=
  fun v => ⟨.inr v, rfl⟩

/-- Local bit strings of a three-vertex block in their phase order. -/
def blockTuple {B I : Type*} (x : Bits (ForestPort B I)) (b : B) : Path3 :=
  (x (.inl (b, 0)), x (.inl (b, 1)), x (.inl (b, 2)))

/-- Each block and isolated vertex gets an independent local bit string. -/
def forestAssignments (B I : Type*) : Bits (ForestPort B I) ≃ (B → Path3) × Bits I where
  toFun x := (blockTuple x, fun i => x (.inr i))
  invFun z := Sum.elim (fun b => ![(z.1 b.1).1, (z.1 b.1).2.1, (z.1 b.1).2.2] b.2) z.2
  left_inv x := by
    funext p
    cases p with
    | inl p =>
      obtain ⟨b, i⟩ := p
      fin_cases i <;> rfl
    | inr i => rfl
  right_inv _ := rfl

/-- The diagonal phase of the constructed forest. Isolated ports have trivial phase. -/
noncomputable def forestPhase {B I : Type*} [Fintype B] (x : Bits (ForestPort B I)) : ℂ :=
  ∏ b, path3Phase (blockTuple x b)

/-- Independent path blocks give a product of their normalized correlation weights. -/
theorem forestCorrelation {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (d : Bits (ForestPort B I)) :
    correlationSum forestPhase (conj ∘ forestPhase) d =
      (2 : ℂ) ^ Fintype.card (ForestPort B I) * ∏ b : B, (path3Weight (blockTuple d b) : ℂ) := by
  classical
  unfold correlationSum
  rw [← (forestAssignments B I).symm.sum_comp]
  have hlocal (z : (B → Path3) × Bits I) (b : B) :
      blockTuple ((forestAssignments B I).symm z + d) b = z.1 b + blockTuple d b := rfl
  simp only [forestPhase, Function.comp_apply, map_prod, ← Finset.prod_mul_distrib, hlocal]
  change (∑ z : (B → Path3) × Bits I, ∏ b,
      path3Phase (z.1 b) * conj (path3Phase (z.1 b + blockTuple d b))) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (b : B) (z : Path3) =>
    path3Phase z * conj (path3Phase (z + blockTuple d b)))]
  have hlocalSum (b : B) :
      (∑ z : Path3, path3Phase z * conj (path3Phase (z + blockTuple d b))) =
        (8 : ℂ) * (path3Weight (blockTuple d b) : ℂ) := by
    obtain ⟨a, t, c⟩ := blockTuple d b
    have h := path3Correlation_exact a t c
    unfold path3Correlation at h
    rw [div_eq_iff (by norm_num)] at h
    simpa [mul_comm] using h
  simp only [hlocalSum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcard : (Fintype.card (Bits I) : ℂ) = (2 : ℂ) ^ Fintype.card I := by simp [Bits]
  rw [hcard, pow_add, mul_comm (Fintype.card B : ℕ) 3, pow_mul]
  norm_num
  ring

/-- Order the nonempty port fibers into chains of length one plus their tail length. -/
noncomputable def groupTail {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (v : V) : ℕ := Fintype.card {p // owner p = v} - 1

/-- Enumerating each port fiber produces the ordered chain layout. -/
noncomputable def groupLayout {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (hs : Function.Surjective owner) :
    GroupPort (groupTail owner) ≃ P :=
  (Equiv.sigmaCongrRight fun v =>
    (finCongr (by
      have hn : Nonempty {p // owner p = v} := by
        obtain ⟨p, hp⟩ := hs v
        exact ⟨⟨p, hp⟩⟩
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr hn))).trans
        (Fintype.equivFin {p // owner p = v}).symm).trans (Equiv.sigmaFiberEquiv owner)

/-- The port order preserves the owner of each wire. -/
theorem groupLayout_owner {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (hs : Function.Surjective owner) (i : GroupPort (groupTail owner)) :
    owner (groupLayout owner hs i) = i.1 :=
  ((Fintype.equivFin {p // owner p = i.1}).symm
    (finCongr _ i.2)).property

/-- Reindex path bits by their ordered groups. -/
def reindexPath {P T : Type*} (layout : T ≃ P) : Bits P →+ Bits T where
  toFun x i := x (layout i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The suffix rows of an ordered layout read adjacent parities. -/
def layoutUnobs {P V : Type*} {tail : V → ℕ} (layout : GroupPort tail ≃ P) :=
  (parityMap tail).comp (reindexPath layout)

/-- The observed rows of an ordered layout read its chain heads. -/
def layoutObs {P V : Type*} {tail : V → ℕ} (layout : GroupPort tail ≃ P) :=
  (anchorMap tail).comp (reindexPath layout)

/-- Suffix rows of the forest construction, indexed by the tails of the owned chains. -/
noncomputable def groupedUnobs {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (hs : Function.Surjective owner) :=
  layoutUnobs (groupLayout owner hs)

/-- Observed rows of the forest construction, one anchor per source vertex. -/
noncomputable def groupedObs {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (hs : Function.Surjective owner) :=
  layoutObs (groupLayout owner hs)

/-- Any owner-preserving ordering has the same constant-on-owner suffix kernel. -/
def layoutKernelEquiv {P V : Type*} {tail : V → ℕ} (layout : GroupPort tail ≃ P)
    (owner : P → V) (preserves : ∀ i, owner (layout i) = i.1) :
    Bits V ≃ {d : Bits P // layoutUnobs layout d = 0} where
  toFun z := ⟨fun p => z (owner p), by
    change parityMap _ (reindexPath layout fun p => z (owner p)) = 0
    rw [parityMap_kernel]
    intro i
    change z (owner (layout i)) = z (owner (layout ⟨i.1, 0⟩))
    rw [preserves i, preserves ⟨i.1, 0⟩]⟩
  invFun d := layoutObs layout d.val
  left_inv z := by
    funext v
    change z (owner (layout ⟨v, 0⟩)) = z v
    rw [preserves ⟨v, 0⟩]
  right_inv d := by
    apply Subtype.ext
    funext p
    have hconst := (parityMap_kernel _ _).mp d.property (layout.symm p)
    change layoutObs layout d.val (owner p) = d.val p
    have hv := preserves (layout.symm p)
    rw [Equiv.apply_symm_apply] at hv
    rw [hv]
    change d.val (layout ⟨(layout.symm p).1, 0⟩) = d.val p
    change d.val (layout (layout.symm p)) = d.val (layout ⟨(layout.symm p).1, 0⟩) at hconst
    rw [Equiv.apply_symm_apply] at hconst
    exact hconst.symm

/-- The original layout's suffix kernel is bijective with assignments to the source vertices. -/
noncomputable def groupedKernelEquiv {P V : Type*} [Fintype P] [DecidableEq V]
    (owner : P → V) (hs : Function.Surjective owner) :
    Bits V ≃ {d : Bits P // groupedUnobs owner hs d = 0} :=
  layoutKernelEquiv (groupLayout owner hs) owner (groupLayout_owner owner hs)

/-- The normalized shared-path marginal supplied to the single exact oracle query. -/
noncomputable def hardPrefixProbability {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (h : ℕ) : ℂ :=
  prefixProbability (groupedObs (@portOwner L R E h) portOwner_surjective)
    (groupedUnobs (@portOwner L R E h) portOwner_surjective) forestPhase
    ((2 : ℂ)⁻¹ ^ Fintype.card (HardPort E h)) 0

/-- The zero-prefix partition sum is invariant under owner-preserving layout choices. -/
theorem layoutPrefixProbability_correct {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : Finset (L × R)} {h : ℕ} {tail : L ⊕ R → ℕ}
    (layout : GroupPort tail ≃ HardPort E h)
    (preserves : ∀ i, portOwner (layout i) = i.1) :
    prefixProbability (layoutObs layout) (layoutUnobs layout) forestPhase
      ((2 : ℂ)⁻¹ ^ Fintype.card (HardPort E h)) 0 = (reducedProbability E h : ℂ) := by
  classical
  let e := layoutKernelEquiv layout portOwner preserves
  let U := Σ v : L ⊕ R, Fin (tail v)
  let m := Fintype.card (HardPort E h)
  let n := Fintype.card L + Fintype.card R
  have hm : m = n + Fintype.card U := by
    rw [show m = Fintype.card (GroupPort tail) from (Fintype.card_congr layout).symm]
    simp [GroupPort, U, n, Fintype.card_sigma, Finset.sum_add_distrib, add_comm]
  rw [prefixProbability_fourier]
  have hwalsh (y : Bits (L ⊕ R)) : walsh ℂ 0 y = 1 := by
    simp [walsh, bitSign]
  simp only [hwalsh, one_mul, forestCorrelation]
  have hterm (d : Bits (HardPort E h)) :
      (if layoutUnobs layout d = 0 then
        (2 : ℂ) ^ m * ∏ b : ↥E × Fin h, (path3Weight (blockTuple d b) : ℂ)
        else 0) =
      (2 : ℂ) ^ m * (if layoutUnobs layout d = 0 then
        ∏ b : ↥E × Fin h, (path3Weight (blockTuple d b) : ℂ) else 0) := by
    split <;> simp
  rw [show (∑ d : Bits (HardPort E h), if layoutUnobs layout d = 0 then
      (2 : ℂ) ^ m * ∏ b : ↥E × Fin h, (path3Weight (blockTuple d b) : ℂ) else 0) =
      (2 : ℂ) ^ m * ∑ d : Bits (HardPort E h),
        if layoutUnobs layout d = 0 then ∏ b : ↥E × Fin h,
          (path3Weight (blockTuple d b) : ℂ) else 0 by simp only [hterm, Finset.mul_sum]]
  have hcoeff : ((2 : ℂ)⁻¹ ^ m * conj ((2 : ℂ)⁻¹ ^ m) * (2 : ℂ) ^ Fintype.card U) *
      (2 : ℂ) ^ m = ((2 : ℂ) ^ n)⁻¹ := by
    have hstar : conj (2 : ℂ) = 2 := map_ofNat _ _
    have hc : conj ((2 : ℂ)⁻¹ ^ m) = (2 : ℂ)⁻¹ ^ m := by
      rw [map_pow, map_inv₀, hstar]
    rw [hc]
    simp only [inv_pow, hm, pow_add]
    field_simp
  rw [← mul_assoc, hcoeff]
  let kernelFintype : Fintype {d : Bits (HardPort E h) // layoutUnobs layout d = 0} :=
    Fintype.ofEquiv _ e
  have hfilter := Finset.sum_subtype (p := fun d => layoutUnobs layout d = 0)
    (F := ‹Fintype {d : Bits (HardPort E h) // layoutUnobs layout d = 0}›)
    (Finset.univ.filter fun d => layoutUnobs layout d = 0)
    (by simp) (fun d => ∏ b : ↥E × Fin h, (path3Weight (blockTuple d b) : ℂ))
  rw [← Finset.sum_filter, hfilter, ← e.sum_comp]
  rw [← (Equiv.sumArrowEquivProdArrow L R Bit).symm.sum_comp]
  unfold reducedProbability
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  simp only [edgeCorrelationProduct, Rat.cast_prod, Rat.cast_pow, Fintype.prod_prod_type]
  rw [← Finset.prod_coe_sort E]
  apply Finset.prod_congr rfl
  intro b _
  change (∏ _i : Fin h, (path3Weight (d.1 b.val.1, d.2 b.val.2, d.1 b.val.1) : ℂ)) = _
  simp

/-- The zero-prefix query evaluates the repeated-edge independent-set partition sum. -/
theorem hardPrefixProbability_correct {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (h : ℕ) :
    hardPrefixProbability E h = (reducedProbability E h : ℂ) :=
  layoutPrefixProbability_correct _ (groupLayout_owner _ _)

/-- An exact rational answer to the constructed shared path query recovers the count. -/
theorem hardPrefixProbability_decodes {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (answer : ℚ)
    (hanswer : (answer : ℂ) = hardPrefixProbability E (Fintype.card L + Fintype.card R + 1)) :
    decodeHardQuery (Fintype.card L + Fintype.card R) E.card answer =
      (independentAssignments E).card := by
  rw [hardPrefixProbability_correct] at hanswer
  have hr := Rat.cast_injective (α := ℂ) hanswer
  rw [hr, decodeHardQuery_correct]

/-- The explicit decomposition joins the triples for all repeated edges and the isolated wires. -/
noncomputable def hardForestTree {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (h : ℕ) : CutTree (HardPort E h) :=
  forestTree (List.ofFn (Fintype.equivFin (↥E × Fin h)).symm)
    (List.ofFn (Fintype.equivFin (L ⊕ R)).symm)

/-- The certificate lists each port once, has width at most one, and attains one when a block exists. -/
theorem hardForestTree_certificate {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (h : ℕ) :
    (hardForestTree E h).leaves.toFinset = Finset.univ ∧ (hardForestTree E h).leaves.Nodup ∧
    (∀ s ∈ (hardForestTree E h).cuts, cutRank forestAdj s ≤ 1) ∧
    (E.Nonempty → 0 < h → ∃ s ∈ (hardForestTree E h).cuts, cutRank forestAdj s = 1) := by
  let bs := List.ofFn (Fintype.equivFin (↥E × Fin h)).symm
  let is := List.ofFn (Fintype.equivFin (L ⊕ R)).symm
  have hb (b : ↥E × Fin h) : b ∈ bs := by
    rw [List.mem_ofFn]
    exact ⟨_, (Fintype.equivFin _).symm_apply_apply b⟩
  have hi (i : L ⊕ R) : i ∈ is := by
    rw [List.mem_ofFn]
    exact ⟨_, (Fintype.equivFin _).symm_apply_apply i⟩
  obtain ⟨hc, hn⟩ := forestTree_valid bs is hb hi (List.length_ofFn ..) (List.length_ofFn ..)
  refine ⟨hc, hn, forestTree_width_le_one bs is, ?_⟩
  rintro ⟨e, he⟩ hh
  exact forestTree_has_rank_one bs is (⟨e, he⟩, ⟨0, hh⟩) (hb _)

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
