import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePlacementGeometry
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapCX

/-! The actual doubled pair prefix: transport the second datum along the full
Manhattan path, then swap the first datum with its clean helper. The route may
move arbitrary spectator data; only the selected three wires are tracked. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite coordSegment latticeL1Distance
  latticeL1Distance_self manhattanPath)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem coordSegment_interval {L : ℕ} (a b : Fin L) (p : Fin L)
    (hp : p ∈ coordSegment a b) :
    min a.val b.val ≤ p.val ∧ p.val ≤ max a.val b.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have hi := i.isLt
  change min a.val b.val ≤ ((if h : a.val ≤ b.val then
      (⟨a.val+i.val, by have hb := b.isLt; unfold Nat.dist at hi; omega⟩ : Fin L)
    else ⟨a.val-i.val, by have ha := a.isLt; omega⟩)).val ∧
    ((if h : a.val ≤ b.val then
      (⟨a.val+i.val, by have hb := b.isLt; unfold Nat.dist at hi; omega⟩ : Fin L)
    else ⟨a.val-i.val, by have ha := a.isLt; omega⟩)).val ≤ max a.val b.val
  split_ifs <;> dsimp only
  all_goals unfold Nat.dist at hi; omega

/-- Every actual path coordinate stays between its two endpoints, regardless
of which coordinates increase or decrease. -/
theorem manhattanPath_interval {d L : ℕ} (x y : LatticeSite d L)
    (p : LatticeSite d L) (hp : p ∈ manhattanPath x y) :
    ∀ i, min (x i).val (y i).val ≤ (p i).val ∧
      (p i).val ≤ max (x i).val (y i).val := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact coordSegment_interval (x 0) (y 0) a ha
      · simp only [Fin.cons_succ,Fin.tail]
        omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      have hh := ih (Fin.tail x) (Fin.tail y) u (List.mem_of_mem_tail hu)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        omega
      · exact hh j

def doubledVisitPath {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : List (LatticeSite d (2*L)) :=
  doubledPairRoute x y j hpos

theorem doubledVisitPath_lower {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) (p : LatticeSite d (2*L))
    (hp : p ∈ doubledVisitPath x y j hpos) :
    2*(x j).val+2 ≤ (p j).val := by
  have hh := (manhattanPath_interval (doubledSite y) (doubledNeighbor x y j hpos) p hp j).1
  simp only [doubledSite,doubledNeighbor,↓reduceDIte] at hh
  omega

theorem doubledVisitPath_avoids_data {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledSite x ∉ doubledVisitPath x y j hpos := by
  intro hp
  have hh := doubledVisitPath_lower x y j hpos (doubledSite x) hp
  change 2*(x j).val+2 ≤ 2*(x j).val at hh
  omega

theorem doubledVisitPath_avoids_helper {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledHelper x j ∉ doubledVisitPath x y j hpos := by
  intro hp
  have hh := doubledVisitPath_lower x y j hpos (doubledHelper x j) hp
  simp only [doubledHelper,if_true] at hh
  omega

def doubledVisitPrefixEdges {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    List (LatticeSite d (2*L) × LatticeSite d (2*L)) :=
  (doubledVisitPath x y j hpos).zip (doubledVisitPath x y j hpos).tail ++
    [(doubledSite x,doubledHelper x j)]

def doubledVisitPrefixPermutation {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : Equiv.Perm (LatticeSite d (2*L)) :=
  swapRoutePermutation (doubledVisitPrefixEdges x y j hpos)

private theorem visit_swap_append {V : Type} [DecidableEq V]
    (xs ys : List (V × V)) :
    swapRoutePermutation (xs++ys)=swapRoutePermutation ys*swapRoutePermutation xs := by
  induction xs with
  | nil => simp [swapRoutePermutation]
  | cons e xs ih => simp only [List.cons_append,swapRoutePermutation,ih,mul_assoc]

theorem doubledVisitPrefix_helper {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledVisitPrefixPermutation x y j hpos (doubledHelper x j)=doubledSite x := by
  rw [doubledVisitPrefixPermutation,doubledVisitPrefixEdges,visit_swap_append]
  change Equiv.swap (doubledSite x) (doubledHelper x j)
    (swapRoutePermutation ((doubledVisitPath x y j hpos).zip
      (doubledVisitPath x y j hpos).tail) (doubledHelper x j))=doubledSite x
  rw [fullPath_route_fixes _ _ (doubledVisitPath_avoids_helper x y j hpos)]
  exact Equiv.swap_apply_right _ _

theorem doubledVisitPrefix_data {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledVisitPrefixPermutation x y j hpos (doubledSite x)=doubledHelper x j := by
  rw [doubledVisitPrefixPermutation,doubledVisitPrefixEdges,visit_swap_append]
  change Equiv.swap (doubledSite x) (doubledHelper x j)
    (swapRoutePermutation ((doubledVisitPath x y j hpos).zip
      (doubledVisitPath x y j hpos).tail) (doubledSite x))=doubledHelper x j
  rw [fullPath_route_fixes _ _ (doubledVisitPath_avoids_data x y j hpos)]
  exact Equiv.swap_apply_left _ _

private theorem doubledVisit_neighbor_ne_data {d L : ℕ} (x y : LatticeSite d L)
    (j : Fin d) (hpos : (x j).val < (y j).val) :
    doubledNeighbor x y j hpos ≠ doubledSite x := by
  intro h
  have hh := congrArg (fun z : LatticeSite d (2*L) => (z j).val) h
  simp only [doubledNeighbor,↓reduceDIte,doubledSite] at hh
  omega

private theorem doubledVisit_neighbor_ne_helper {d L : ℕ} (x y : LatticeSite d L)
    (j : Fin d) (hpos : (x j).val < (y j).val) :
    doubledNeighbor x y j hpos ≠ doubledHelper x j := by
  intro h
  have hh := congrArg (fun z : LatticeSite d (2*L) => (z j).val) h
  simp only [doubledNeighbor,↓reduceDIte,doubledHelper,if_true] at hh
  omega

theorem doubledVisitPrefix_target {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    doubledVisitPrefixPermutation x y j hpos (doubledSite y)=doubledNeighbor x y j hpos := by
  rw [doubledVisitPrefixPermutation,doubledVisitPrefixEdges,visit_swap_append]
  change Equiv.swap (doubledSite x) (doubledHelper x j)
    (swapRoutePermutation ((doubledVisitPath x y j hpos).zip
      (doubledVisitPath x y j hpos).tail) (doubledSite y))=doubledNeighbor x y j hpos
  have hh : swapRoutePermutation ((doubledVisitPath x y j hpos).zip
      (doubledVisitPath x y j hpos).tail) (doubledSite y)=doubledNeighbor x y j hpos :=
    fullPath_route_first (doubledVisitPath x y j hpos) _ _
      (doubledPairRoute_head x y j hpos) (doubledPairRoute_last x y j hpos)
  rw [hh]
  exact Equiv.swap_apply_of_ne_of_ne (doubledVisit_neighbor_ne_data x y j hpos)
    (doubledVisit_neighbor_ne_helper x y j hpos)

theorem doubledVisitPrefixEdges_adjacent {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    ∀ e ∈ doubledVisitPrefixEdges x y j hpos, latticeL1Distance e.1 e.2=1 ∧ e.1 ≠ e.2 := by
  have hc (p : List (LatticeSite d (2*L)))
      (hchain : p.IsChain (fun a b => latticeL1Distance a b=1)) :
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
        · exact hchain.rel_head
        · exact ih hchain.tail e he
  intro e he
  have hd : latticeL1Distance e.1 e.2=1 := by
    rcases List.mem_append.mp he with he | he
    · exact hc _ (doubledPairRoute_nearest x y j hpos) e he
    · obtain rfl := List.mem_singleton.mp he
      exact doubledHelper_adjacent x j
  refine ⟨hd,?_⟩
  intro h
  rw [h,latticeL1Distance_self] at hd
  omega

def doubledVisitOriginalWires {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : Fin 3 ↪ LatticeSite d (2*L) where
  toFun := ![doubledHelper x j,doubledSite x,doubledSite y]
  inj' := by
    intro a b hab
    have hh := congrArg (fun z : LatticeSite d (2*L) => (z j).val) hab
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.cons_val_zero',Matrix.cons_val_succ',doubledHelper,doubledSite] at hh <;>
      omega

def doubledVisitExecutionWires {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : Fin 3 ↪ LatticeSite d (2*L) where
  toFun := ![doubledSite x,doubledHelper x j,doubledNeighbor x y j hpos]
  inj' := by
    intro a b hab
    have hh := congrArg (fun z : LatticeSite d (2*L) => (z j).val) hab
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.cons_val_zero',Matrix.cons_val_succ',doubledHelper,doubledSite,
        doubledNeighbor] at hh <;> omega

theorem doubledVisit_helper_neighbor_adjacent {d L : ℕ} (x y : LatticeSite d L)
    (j : Fin d) (hpos : (x j).val < (y j).val) :
    latticeL1Distance (doubledHelper x j) (doubledNeighbor x y j hpos)=1 := by
  have ht (i : Fin d) :
      Nat.dist ((doubledHelper x j i).val) ((doubledNeighbor x y j hpos i).val)=
        if i=j then 1 else 0 := by
    by_cases hi : i=j
    · subst i
      simp [doubledHelper,doubledNeighbor,Nat.dist]
    · simp [doubledHelper,doubledNeighbor,hi]
  simp only [latticeL1Distance,ht]
  simp

/-- Only adjacent local line wires are mapped to neighboring grid sites.
In particular, this does not treat the local 0-to-2 pair as adjacent. -/
theorem doubledVisitExecutionWires_adjacent {d L : ℕ} (x y : LatticeSite d L)
    (j : Fin d) (hpos : (x j).val < (y j).val) (u v : Fin 3)
    (h : Nat.dist u.val v.val=1) :
    latticeL1Distance (doubledVisitExecutionWires x y j hpos u)
      (doubledVisitExecutionWires x y j hpos v)=1 := by
  fin_cases u <;> fin_cases v <;> norm_num [Nat.dist] at h
  · exact doubledHelper_adjacent x j
  · simpa only [latticeL1Distance,Nat.dist_comm] using! doubledHelper_adjacent x j
  · exact doubledVisit_helper_neighbor_adjacent x y j hpos
  · change latticeL1Distance (doubledNeighbor x y j hpos) (doubledHelper x j)=1
    simpa only [latticeL1Distance,Nat.dist_comm] using!
      doubledVisit_helper_neighbor_adjacent x y j hpos

theorem doubledVisitPrefix_wires {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    (doubledVisitOriginalWires x y j hpos).trans
        (doubledVisitPrefixPermutation x y j hpos).toEmbedding=
      doubledVisitExecutionWires x y j hpos := by
  apply Function.Embedding.ext
  intro i
  fin_cases i
  · simpa [doubledVisitOriginalWires,doubledVisitExecutionWires] using
      doubledVisitPrefix_helper x y j hpos
  · simpa [doubledVisitOriginalWires,doubledVisitExecutionWires] using
      doubledVisitPrefix_data x y j hpos
  · simpa [doubledVisitOriginalWires,doubledVisitExecutionWires] using
      doubledVisitPrefix_target x y j hpos

theorem doubledVisitPrefix_operation {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    operation (fun e : LatticeSite d (2*L) × LatticeSite d (2*L) => physicalCX e.1 e.2)
      (routeCXWord (doubledVisitPrefixEdges x y j hpos))=
      qubitPermMatrix (doubledVisitPrefixPermutation x y j hpos) := by
  rw [routeCXWord_operation _ (fun e he => (doubledVisitPrefixEdges_adjacent x y j hpos e he).2),
    swapRouteMatrix_eq_permutation]
  rfl

#print axioms coordSegment_interval
#print axioms manhattanPath_interval
#print axioms doubledVisitPath
#print axioms doubledVisitPath_lower
#print axioms doubledVisitPath_avoids_data
#print axioms doubledVisitPath_avoids_helper
#print axioms doubledVisitPrefixEdges
#print axioms doubledVisitPrefixPermutation
#print axioms doubledVisitPrefix_helper
#print axioms doubledVisitPrefix_data
#print axioms doubledVisitPrefix_target
#print axioms doubledVisitPrefixEdges_adjacent
#print axioms doubledVisitOriginalWires
#print axioms doubledVisitExecutionWires
#print axioms doubledVisit_helper_neighbor_adjacent
#print axioms doubledVisitExecutionWires_adjacent
#print axioms doubledVisitPrefix_wires
#print axioms doubledVisitPrefix_operation
end TrotterLongRangeResearch
