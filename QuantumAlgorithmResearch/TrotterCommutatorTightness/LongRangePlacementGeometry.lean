import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeDoubledLattice
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeManhattanRouting
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Geometry and actual enumeration order for the full input placement route.
Every path includes its final edge; paths at different times may intersect. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite coordSegment latticeL1Distance
  latticeL1Distance_self manhattanPath manhattanPath_head manhattanPath_isChain manhattanPath_last)
open scoped Classical BigOperators

def originalSite {d L : ℕ} (x : LatticeSite d L) : LatticeSite d (2*L) :=
  fun i => ⟨(x i).val, by have h := (x i).isLt; omega⟩

theorem originalSite_injective (d L : ℕ) :
    Function.Injective (originalSite (d := d) (L := L)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrArg (fun z : Fin (2*L) => z.val) (congrFun h i)
  exact hi

def placementPath {d L : ℕ} (x : LatticeSite d L) : List (LatticeSite d (2*L)) :=
  manhattanPath (originalSite x) (doubledSite x)

def placementPathEdges {d L : ℕ} (x : LatticeSite d L) :
    List (LatticeSite d (2*L) × LatticeSite d (2*L)) :=
  (placementPath x).zip (placementPath x).tail

def siteLexLess {d L : ℕ} (x y : LatticeSite d L) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i<j → x i=y i) ∧ (x j).val<(y j).val

theorem siteLexLess_irrefl {d L : ℕ} (x : LatticeSite d L) : ¬siteLexLess x x := by
  rintro ⟨j,_hj,hlt⟩
  exact (Nat.lt_irrefl _) hlt

private theorem siteLexLess_cons_same {d L : ℕ} (a : Fin L)
    (x y : LatticeSite d L) (h : siteLexLess x y) :
    siteLexLess (Fin.cons a x) (Fin.cons a y) := by
  obtain ⟨j,hj,hlt⟩ := h
  refine ⟨j.succ,?_,hlt⟩
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · intro _hij; rfl
  · intro hij
    exact hj k (Fin.succ_lt_succ_iff.mp hij)

private theorem siteLexLess_cons_head {d L : ℕ} (a b : Fin L)
    (x y : LatticeSite d L) (hab : a.val < b.val) :
    siteLexLess (Fin.cons a x) (Fin.cons b y) := by
  refine ⟨0,?_,hab⟩
  intro i hi
  exact False.elim ((Fin.not_lt_zero i) hi)

theorem cubeSeq_pairwise_siteLexLess (d L : ℕ) :
    (cubeSeq d L).Pairwise siteLexLess := by
  induction d with
  | zero => simp only [cubeSeq,List.pairwise_singleton]
  | succ d ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _ha
      apply List.pairwise_map.mpr
      exact ih.imp (fun {x y} h => siteLexLess_cons_same a x y h)
    · have hfin : (List.finRange L).Pairwise (fun a b => a.val < b.val) := by
        change (List.ofFn (fun i : Fin L => i)).Pairwise _
        exact List.pairwise_ofFn.mpr (fun _ _ h => h)
      apply hfin.imp
      intro a b hab x hx y hy
      obtain ⟨u,_hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_hv,rfl⟩ := List.mem_map.mp hy
      exact siteLexLess_cons_head a b u v hab

theorem cubeSeq_reverse_pairwise_lexLess (d L : ℕ) :
    (cubeSeq d L).reverse.Pairwise (fun x y => siteLexLess y x) := by
  exact List.pairwise_reverse.mpr (cubeSeq_pairwise_siteLexLess d L)

theorem fullPath_route_first {V : Type} [DecidableEq V]
    (p : List V) (a b : V) (hh : p.head?=some a) (hl : p.getLast?=some b) :
    swapRoutePermutation (p.zip p.tail) a=b := by
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp hh
  have h (a : V) (rest : List V) :
      some (swapRoutePermutation ((a::rest).zip rest) a)=(a::rest).getLast? := by
    induction rest generalizing a with
    | nil => simp [swapRoutePermutation]
    | cons c rest ih =>
      change some ((swapRoutePermutation ((c::rest).zip rest)*Equiv.swap a c) a)=_
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,ih,List.getLast?_cons_cons]
  exact Option.some.inj ((h a rest).trans hl)

theorem fullPath_route_fixes {V : Type} [DecidableEq V]
    (p : List V) (z : V) (hz : z ∉ p) :
    swapRoutePermutation (p.zip p.tail) z=z := by
  have h (es : List (V × V)) (havoid : ∀ e ∈ es, z ≠ e.1 ∧ z ≠ e.2) :
      swapRoutePermutation es z=z := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he := havoid e List.mem_cons_self
      change swapRoutePermutation es (Equiv.swap e.1 e.2 z)=z
      rw [Equiv.swap_apply_of_ne_of_ne he.1 he.2]
      exact ih (fun f hf => havoid f (List.mem_cons_of_mem e hf))
  apply h
  rintro ⟨a,b⟩ hab
  have hm := List.of_mem_zip hab
  exact ⟨fun he => hz (he ▸ hm.1),fun he => hz (he ▸ List.mem_of_mem_tail hm.2)⟩

private theorem coordSegment_box {L : ℕ} (a b : Fin L) (hab : a.val ≤ b.val)
    (p : Fin L) (hp : p ∈ coordSegment a b) : a.val ≤ p.val ∧ p.val ≤ b.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have hi := i.isLt
  change a.val ≤ ((if h : a.val ≤ b.val then
      (⟨a.val+i.val, by have hb := b.isLt; unfold Nat.dist at hi; omega⟩ : Fin L)
    else ⟨a.val-i.val, by have ha := a.isLt; omega⟩)).val ∧
    ((if h : a.val ≤ b.val then
      (⟨a.val+i.val, by have hb := b.isLt; unfold Nat.dist at hi; omega⟩ : Fin L)
    else ⟨a.val-i.val, by have ha := a.isLt; omega⟩)).val ≤ b.val
  simp only [dif_pos hab]
  unfold Nat.dist at hi
  omega

theorem manhattanPath_box {d L : ℕ} (x y : LatticeSite d L)
    (hxy : ∀ i, (x i).val ≤ (y i).val) (p : LatticeSite d L)
    (hp : p ∈ manhattanPath x y) :
    ∀ i, (x i).val ≤ (p i).val ∧ (p i).val ≤ (y i).val := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact coordSegment_box (x 0) (y 0) (hxy 0) a ha
      · simpa only [Fin.cons_succ,Fin.tail] using And.intro (le_refl ((x j.succ).val)) (hxy j.succ)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      have hh := ih (Fin.tail x) (Fin.tail y) (fun i => hxy i.succ) u (List.mem_of_mem_tail hu)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hxy 0,le_refl _⟩
      · exact hh j

theorem placementPath_box {d L : ℕ} (x : LatticeSite d L)
    (p : LatticeSite d (2*L)) (hp : p ∈ placementPath x) :
    ∀ i, (x i).val ≤ (p i).val ∧ (p i).val ≤ 2*(x i).val := by
  exact manhattanPath_box (originalSite x) (doubledSite x)
    (fun i => by simp only [originalSite,doubledSite]; omega) p hp

theorem placementPath_avoids_doubled {d L : ℕ} (x y : LatticeSite d L)
    (h : siteLexLess x y) : doubledSite y ∉ placementPath x := by
  rintro hp
  obtain ⟨j,_hj,hlt⟩ := h
  have hb := (placementPath_box x (doubledSite y) hp j).2
  change 2*(y j).val ≤ 2*(x j).val at hb
  omega

theorem placementPath_avoids_original {d L : ℕ} (x y : LatticeSite d L)
    (h : siteLexLess y x) : originalSite y ∉ placementPath x := by
  rintro hp
  obtain ⟨j,_hj,hlt⟩ := h
  have hb := (placementPath_box x (originalSite y) hp j).1
  change (x j).val ≤ (y j).val at hb
  omega

theorem placementPath_source {d L : ℕ} (x : LatticeSite d L) :
    swapRoutePermutation (placementPathEdges x) (originalSite x)=doubledSite x :=
  fullPath_route_first _ _ _ (manhattanPath_head _ _) (manhattanPath_last _ _)

theorem placementPathEdges_adjacent {d L : ℕ} (x : LatticeSite d L) :
    ∀ e ∈ placementPathEdges x, latticeL1Distance e.1 e.2=1 ∧ e.1 ≠ e.2 := by
  have h (p : List (LatticeSite d (2*L)))
      (hc : p.IsChain (fun a b => latticeL1Distance a b=1)) :
      ∀ e ∈ p.zip p.tail, latticeL1Distance e.1 e.2=1 := by
    induction p with
    | nil => simp
    | cons a p ih =>
      cases p with
      | nil => simp
      | cons b p =>
        intro e he
        simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at he
        rcases he with rfl | he
        · exact hc.rel_head
        · exact ih hc.tail e he
  intro e he
  have hd := h _ (manhattanPath_isChain _ _) e he
  refine ⟨hd,?_⟩
  intro heq
  rw [heq,latticeL1Distance_self] at hd
  omega

#print axioms originalSite
#print axioms originalSite_injective
#print axioms placementPath
#print axioms placementPathEdges
#print axioms siteLexLess
#print axioms siteLexLess_irrefl
#print axioms cubeSeq_pairwise_siteLexLess
#print axioms cubeSeq_reverse_pairwise_lexLess
#print axioms fullPath_route_first
#print axioms fullPath_route_fixes
#print axioms manhattanPath_box
#print axioms placementPath_box
#print axioms placementPath_avoids_doubled
#print axioms placementPath_avoids_original
#print axioms placementPath_source
#print axioms placementPathEdges_adjacent
end TrotterLongRangeResearch
