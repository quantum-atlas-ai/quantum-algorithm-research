import Qatlib.Concepts.FiniteLattice.ManhattanPaths.LongRangeManhattanPath
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapTransport

/-! Actual coordinate-first SWAP routes omit the last edge into the target.
The chronological transpositions move the source to the penultimate vertex,
fix the target, and restore arbitrary full two-qubit operators exactly. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance latticeL1Distance_self
  manhattanPath manhattanPath_destination_not_before_last manhattanPath_head manhattanPath_isChain
  manhattanPath_last manhattanPath_length)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem zip_tail_length {α : Type*} (xs : List α) :
    (xs.zip xs.tail).length=xs.length-1 := by
  simp only [List.length_zip,List.length_tail,Nat.min_eq_right (Nat.sub_le _ _)]

private theorem zip_route_first {V : Type} [DecidableEq V] (a : V) (rest : List V) :
    some (swapRoutePermutation ((a::rest).zip rest) a)=(a::rest).getLast? := by
  induction rest generalizing a with
  | nil => simp [swapRoutePermutation]
  | cons b rest ih =>
    change some ((swapRoutePermutation ((b::rest).zip rest) * Equiv.swap a b) a)=_
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,ih,List.getLast?_cons_cons]

private theorem swap_route_fixes {V : Type} [DecidableEq V]
    (es : List (V × V)) (z : V)
    (havoid : ∀ e ∈ es, z ≠ e.1 ∧ z ≠ e.2) : swapRoutePermutation es z=z := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := havoid e (List.mem_cons_self)
    change swapRoutePermutation es (Equiv.swap e.1 e.2 z)=z
    rw [Equiv.swap_apply_of_ne_of_ne he.1 he.2]
    exact ih (fun f hf => havoid f (List.mem_cons_of_mem e hf))

private theorem zip_route_fixes {V : Type} [DecidableEq V] (xs : List V) (z : V)
    (hz : z ∉ xs) : swapRoutePermutation (xs.zip xs.tail) z=z := by
  apply swap_route_fixes
  rintro ⟨a,b⟩ h
  have hab := List.of_mem_zip h
  constructor
  · intro ha
    exact hz (ha ▸ hab.1)
  · intro hb
    exact hz (hb ▸ List.mem_of_mem_tail hab.2)

private theorem chain_zip_edges {α : Type*} (R : α → α → Prop)
    (xs : List α) (h : xs.IsChain R) : ∀ e ∈ xs.zip xs.tail, R e.1 e.2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      intro e he
      simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at he
      rcases he with rfl | he
      · exact h.rel_head
      · exact ih h.tail e he

def manhattanForwardEdges {d L : ℕ} (x y : LatticeSite d L) :
    List (LatticeSite d L × LatticeSite d L) :=
  let Q := (manhattanPath x y).dropLast
  Q.zip Q.tail

def manhattanMovedSite {d L : ℕ} (x y : LatticeSite d L) : LatticeSite d L :=
  (manhattanPath x y).dropLast.getLastD x

def manhattanRoutePermutation {d L : ℕ} (x y : LatticeSite d L) : Equiv.Perm (LatticeSite d L) :=
  swapRoutePermutation (manhattanForwardEdges x y)

theorem manhattan_prefix_append_target {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanPath x y).dropLast++[y]=manhattanPath x y := by
  exact List.dropLast_append_getLast? y (by rw [manhattanPath_last]; exact Option.mem_some_self _)

theorem manhattan_prefix_ne_nil {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    (manhattanPath x y).dropLast ≠ [] := by
  intro hn
  have hp := manhattan_prefix_append_target x y
  rw [hn,List.nil_append] at hp
  have hh := manhattanPath_head x y
  rw [← hp] at hh
  exact hxy (Option.some.inj hh).symm

theorem manhattan_prefix_head {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    ((manhattanPath x y).dropLast).head?=some x := by
  have hn := manhattan_prefix_ne_nil x y hxy
  have hlen : 1 < (manhattanPath x y).length := by
    have hl := List.length_pos_iff.mpr hn
    rw [List.length_dropLast] at hl
    omega
  rw [List.head?_dropLast,if_pos hlen,manhattanPath_head]

theorem manhattan_prefix_last {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    ((manhattanPath x y).dropLast).getLast?=some (manhattanMovedSite x y) := by
  unfold manhattanMovedSite
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (manhattan_prefix_ne_nil x y hxy)]
  rfl

theorem manhattan_forward_count {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanForwardEdges x y).length=latticeL1Distance x y-1 := by
  rw [manhattanForwardEdges,zip_tail_length,List.length_dropLast,manhattanPath_length]
  omega

theorem manhattan_roundtrip_count {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanForwardEdges x y).length+(manhattanForwardEdges x y).reverse.length =
      2*(latticeL1Distance x y-1) := by
  rw [List.length_reverse,manhattan_forward_count]
  omega

theorem manhattanRoute_source {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    manhattanRoutePermutation x y x=manhattanMovedSite x y := by
  obtain ⟨rest,hr⟩ := List.head?_eq_some_iff.mp (manhattan_prefix_head x y hxy)
  have hh := zip_route_first x rest
  have hl := manhattan_prefix_last x y hxy
  rw [hr] at hl
  rw [hl] at hh
  apply Option.some.inj
  simpa only [manhattanRoutePermutation,manhattanForwardEdges,hr,List.tail_cons] using hh

theorem manhattanRoute_target {d L : ℕ} (x y : LatticeSite d L) :
    manhattanRoutePermutation x y y=y :=
  zip_route_fixes _ _ (manhattanPath_destination_not_before_last x y)

theorem manhattan_forward_edges_adjacent {d L : ℕ} (x y : LatticeSite d L) :
    ∀ e ∈ manhattanForwardEdges x y,
      latticeL1Distance e.1 e.2=1 ∧ e.1 ≠ e.2 := by
  intro e he
  have h := chain_zip_edges _ _ (manhattanPath_isChain x y).dropLast e he
  refine ⟨h,?_⟩
  intro hsame
  rw [hsame,latticeL1Distance_self] at h
  omega

theorem manhattan_all_swap_edges_adjacent {d L : ℕ} (x y : LatticeSite d L) :
    ∀ e ∈ manhattanForwardEdges x y++(manhattanForwardEdges x y).reverse,
      latticeL1Distance e.1 e.2=1 ∧ e.1 ≠ e.2 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact manhattan_forward_edges_adjacent x y e he
  · exact manhattan_forward_edges_adjacent x y e (List.mem_reverse.mp he)

theorem manhattan_moved_gate_adjacent {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y) :
    latticeL1Distance (manhattanMovedSite x y) y=1 ∧ manhattanMovedSite x y ≠ y := by
  have hp := manhattan_prefix_append_target x y
  have hchain := manhattanPath_isChain x y
  rw [← hp] at hchain
  have hc := (List.isChain_append.mp hchain).2.2
  have hdist : latticeL1Distance (manhattanMovedSite x y) y=1 :=
    hc _ (by rw [manhattan_prefix_last x y hxy]; exact Option.mem_some_self _)
      y (by simp)
  refine ⟨hdist,?_⟩
  intro hs
  rw [hs,latticeL1Distance_self] at hdist
  omega

/-- An arbitrary ordered two-qubit gate is applied on actual adjacent wires.
Forward swaps and their reverse restore the entire original operator. -/
theorem manhattan_routed_pair_gate {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapRouteMatrix (manhattanForwardEdges x y).reverse *
      embedTwoQubit (manhattanMovedSite x y) y A *
      swapRouteMatrix (manhattanForwardEdges x y)=embedTwoQubit x y A := by
  have h := swapRoute_pair_gate (manhattanForwardEdges x y) x y A
  change swapRouteMatrix (manhattanForwardEdges x y).reverse *
      embedTwoQubit (manhattanRoutePermutation x y x) (manhattanRoutePermutation x y y) A *
      swapRouteMatrix (manhattanForwardEdges x y)=_ at h
  rwa [manhattanRoute_source x y hxy,manhattanRoute_target] at h

theorem manhattan_routed_pair_error {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖swapRouteMatrix (manhattanForwardEdges x y).reverse *
      embedTwoQubit (manhattanMovedSite x y) y A *
      swapRouteMatrix (manhattanForwardEdges x y)-embedTwoQubit x y B‖=‖A-B‖ := by
  rw [manhattan_routed_pair_gate x y hxy]
  exact embedTwoQubit_norm_error x y hxy A B

#print axioms manhattanForwardEdges
#print axioms manhattanMovedSite
#print axioms manhattanRoutePermutation
#print axioms manhattan_prefix_append_target
#print axioms manhattan_prefix_ne_nil
#print axioms manhattan_prefix_head
#print axioms manhattan_prefix_last
#print axioms manhattan_forward_count
#print axioms manhattan_roundtrip_count
#print axioms manhattanRoute_source
#print axioms manhattanRoute_target
#print axioms manhattan_forward_edges_adjacent
#print axioms manhattan_all_swap_edges_adjacent
#print axioms manhattan_moved_gate_adjacent
#print axioms manhattan_routed_pair_gate
#print axioms manhattan_routed_pair_error
end TrotterLongRangeResearch
