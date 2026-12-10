import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeManhattanRouting
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapCX

/-! Flat chronological native instructions. Local unitary matrix words are
paid provider data; this module implements their physical routing and exact
semantics, not finite-alphabet synthesis of arbitrary local matrices. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

inductive RoutedNativeGate (V : Type) where
  | one (v : V) (U : Matrix (Fin 2) (Fin 2) ℂ)
  | pair (u v : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  | cx (u v : V)

def nativeMatrix {V : Type} [Fintype V] [DecidableEq V] :
    RoutedNativeGate V → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | .one v U => embedOneQubit v U
  | .pair u v U => embedTwoQubit u v U
  | .cx u v => physicalCX u v

def nativeAdjacent {d L : ℕ} : RoutedNativeGate (LatticeSite d L) → Prop
  | .one _ _ => True
  | .pair u v _ => latticeL1Distance u v=1
  | .cx u v => latticeL1Distance u v=1

def nativeCXRoute {V : Type} (es : List (V × V)) : List (RoutedNativeGate V) :=
  (routeCXWord es).map (fun e => .cx e.1 e.2)

def routedOneWord {V : Type} (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    List (RoutedNativeGate V) := word.reverse.map (.one v)

def routedPairWord {d L : ℕ} (x y : LatticeSite d L)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    List (RoutedNativeGate (LatticeSite d L)) :=
  nativeCXRoute (manhattanForwardEdges x y) ++
    word.reverse.map (.pair (manhattanMovedSite x y) y) ++
    nativeCXRoute (manhattanForwardEdges x y).reverse

private theorem operation_map {V M K : Type} [Fintype V] [DecidableEq V]
    (f : K → Matrix (V → Fin 2) (V → Fin 2) ℂ) (g : M → K) (xs : List M) :
    operation f (xs.map g)=operation (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,operation,ih]

private theorem operation_append {V M : Type} [Fintype V] [DecidableEq V]
    (f : M → Matrix (V → Fin 2) (V → Fin 2) ℂ) (xs ys : List M) :
    operation f (xs++ys)=operation f ys*operation f xs := by
  simp only [operation_eq_prod,List.reverse_append,List.map_append,List.prod_append]

private theorem one_word_prod {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (word : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    (word.map (embedOneQubit v)).prod=embedOneQubit v word.prod := by
  induction word with
  | nil => exact (MatchingAugmentedSDP.embedOneQubit_one v).symm
  | cons U word ih =>
    simp only [List.map_cons,List.prod_cons,ih,MatchingAugmentedSDP.embedOneQubit_mul_same]

private theorem two_word_prod {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    (word.map (embedTwoQubit u v)).prod=embedTwoQubit u v word.prod := by
  induction word with
  | nil => exact (TriangleSpectralBound.embedTwoQubit_one u v).symm
  | cons U word ih =>
    simp only [List.map_cons,List.prod_cons,ih,embedTwoQubit_mul_same u v huv]

private theorem reverse_pair_operation {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    operation nativeMatrix (word.reverse.map (.pair u v))=embedTwoQubit u v word.prod := by
  rw [operation_eq_prod,← List.map_reverse,List.reverse_reverse,List.map_map]
  exact two_word_prod u v huv word

theorem nativeCXRoute_operation {V : Type} [Fintype V] [DecidableEq V]
    (es : List (V × V)) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    operation nativeMatrix (nativeCXRoute es)=swapRouteMatrix es := by
  rw [nativeCXRoute,operation_map]
  exact routeCXWord_operation es hne

theorem nativeCXRoute_length {V : Type} (es : List (V × V)) :
    (nativeCXRoute es).length=3*es.length := by
  rw [nativeCXRoute,List.length_map,routeCXWord_length]

theorem routedOneWord_operation {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    operation nativeMatrix (routedOneWord v word)=embedOneQubit v word.prod := by
  rw [routedOneWord,operation_eq_prod,← List.map_reverse,List.reverse_reverse,List.map_map]
  exact one_word_prod v word

theorem routedOneWord_length {V : Type} (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    (routedOneWord v word).length=word.length := by
  simp only [routedOneWord,List.length_map,List.length_reverse]

theorem routedOneWord_factors_unitary {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ))
    (hword : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∀ g ∈ routedOneWord v word, nativeMatrix g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  intro g hg
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hg
  exact LocalMacroCompiler.embedOneQubit_unitary v U (hword U (List.mem_reverse.mp hU))

theorem routedOneWord_adjacent {d L : ℕ} (v : LatticeSite d L)
    (word : List (Matrix (Fin 2) (Fin 2) ℂ)) : ∀ g ∈ routedOneWord v word, nativeAdjacent g := by
  intro g hg
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hg
  trivial

private theorem routeCXWord_factors_unitary {V : Type} [Fintype V] [DecidableEq V]
    (es : List (V × V)) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    ∀ e ∈ routeCXWord es, physicalCX e.1 e.2 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  intro e he
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  exact swapCXWord_gates_unitary f.1 f.2 (hne f hf) e he

private theorem nativeCXRoute_factors_unitary {V : Type} [Fintype V] [DecidableEq V]
    (es : List (V × V)) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    ∀ g ∈ nativeCXRoute es, nativeMatrix g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  exact routeCXWord_factors_unitary es hne e he

private theorem nativeCXRoute_adjacent {d L : ℕ}
    (es : List (LatticeSite d L × LatticeSite d L))
    (hnear : ∀ e ∈ es, latticeL1Distance e.1 e.2=1) :
    ∀ g ∈ nativeCXRoute es, nativeAdjacent g := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  simp only [swapCXWord,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hnear f hf
  · change latticeL1Distance f.2 f.1=1
    simpa only [latticeL1Distance,Nat.dist_comm] using hnear f hf
  · exact hnear f hf

theorem routedPairWord_operation {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    operation nativeMatrix (routedPairWord x y word)=embedTwoQubit x y word.prod := by
  have hf : ∀ e ∈ manhattanForwardEdges x y, e.1 ≠ e.2 :=
    fun e he => (manhattan_forward_edges_adjacent x y e he).2
  have hr : ∀ e ∈ (manhattanForwardEdges x y).reverse, e.1 ≠ e.2 :=
    fun e he => hf e (List.mem_reverse.mp he)
  rw [routedPairWord,operation_append,operation_append,
    nativeCXRoute_operation _ hf,nativeCXRoute_operation _ hr,
    reverse_pair_operation _ _ (manhattan_moved_gate_adjacent x y hxy).2]
  rw [← mul_assoc,manhattan_routed_pair_gate x y hxy]

theorem routedPairWord_length {d L : ℕ} (x y : LatticeSite d L)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    (routedPairWord x y word).length=word.length+6*(latticeL1Distance x y-1) := by
  simp only [routedPairWord,List.length_append,List.length_map,List.length_reverse,
    nativeCXRoute_length,manhattan_forward_count]
  omega

theorem routedPairWord_adjacent {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    ∀ g ∈ routedPairWord x y word, nativeAdjacent g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact nativeCXRoute_adjacent _ (fun e he => (manhattan_forward_edges_adjacent x y e he).1) g hg
    · obtain ⟨U,_,rfl⟩ := List.mem_map.mp hg
      exact (manhattan_moved_gate_adjacent x y hxy).1
  · exact nativeCXRoute_adjacent _
      (fun e he => (manhattan_forward_edges_adjacent x y e (List.mem_reverse.mp he)).1) g hg

theorem routedPairWord_factors_unitary {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hword : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∀ g ∈ routedPairWord x y word,
      nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ := by
  have hf : ∀ e ∈ manhattanForwardEdges x y, e.1 ≠ e.2 :=
    fun e he => (manhattan_forward_edges_adjacent x y e he).2
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact nativeCXRoute_factors_unitary _ hf g hg
    · obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hg
      exact embedTwoQubit_unitary _ _ (manhattan_moved_gate_adjacent x y hxy).2 U
        (hword U (List.mem_reverse.mp hU))
  · exact nativeCXRoute_factors_unitary _ (fun e he => hf e (List.mem_reverse.mp he)) g hg

theorem routedOneWord_unitary {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ))
    (hword : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    operation nativeMatrix (routedOneWord v word) ∈ Matrix.unitaryGroup (V → Fin 2) ℂ :=
  operation_unitary nativeMatrix _ (routedOneWord_factors_unitary v word hword)

theorem routedPairWord_unitary {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hword : ∀ U ∈ word, U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    operation nativeMatrix (routedPairWord x y word) ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ :=
  operation_unitary nativeMatrix _ (routedPairWord_factors_unitary x y hxy word hword)

theorem routedOneWord_error {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (word : List (Matrix (Fin 2) (Fin 2) ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖operation nativeMatrix (routedOneWord v word)-embedOneQubit v A‖=‖word.prod-A‖ := by
  rw [routedOneWord_operation]
  exact LocalMacroCompiler.embedOneQubit_norm_error v word.prod A

theorem routedPairWord_error {d L : ℕ} (x y : LatticeSite d L) (hxy : x ≠ y)
    (word : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖operation nativeMatrix (routedPairWord x y word)-embedTwoQubit x y A‖=‖word.prod-A‖ := by
  rw [routedPairWord_operation x y hxy]
  exact embedTwoQubit_norm_error x y hxy word.prod A

#print axioms RoutedNativeGate
#print axioms nativeMatrix
#print axioms nativeAdjacent
#print axioms nativeCXRoute
#print axioms routedOneWord
#print axioms routedPairWord
#print axioms nativeCXRoute_operation
#print axioms nativeCXRoute_length
#print axioms routedOneWord_operation
#print axioms routedOneWord_length
#print axioms routedOneWord_factors_unitary
#print axioms routedOneWord_adjacent
#print axioms routedPairWord_operation
#print axioms routedPairWord_length
#print axioms routedPairWord_adjacent
#print axioms routedPairWord_factors_unitary
#print axioms routedOneWord_unitary
#print axioms routedPairWord_unitary
#print axioms routedOneWord_error
#print axioms routedPairWord_error
end TrotterLongRangeResearch
