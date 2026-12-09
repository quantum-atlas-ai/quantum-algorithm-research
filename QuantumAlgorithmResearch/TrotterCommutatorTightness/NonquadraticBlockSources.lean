import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticTensorSuzuki
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Ordered left and right source projections. Gates outside a block and
the crossing bond become zero entries without changing source positions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def leftBlockSource (M K : ℕ) (ε g : ℝ) : SourceLabel (M+K) → RegisterMatrix M
  | Sum.inl (j,b) =>
    if h : j.val < M then slot ⟨j.val,h⟩ (if b then localB ε g else localA ε g) else 0
  | Sum.inr e =>
    if h : e.val+1 < M then bond g ⟨e.val,by omega⟩ else 0

def rightBlockSource (M K : ℕ) (ε g : ℝ) : SourceLabel (M+K) → RegisterMatrix K
  | Sum.inl (j,b) =>
    if h : M ≤ j.val then
      slot ⟨j.val-M,by have := j.isLt; omega⟩ (if b then localB ε g else localA ε g)
    else 0
  | Sum.inr e =>
    if h : M ≤ e.val then bond g ⟨e.val-M,by have := e.isLt; omega⟩ else 0

def blockSourcePairs (M K : ℕ) (ε g : ℝ) : List (RegisterMatrix M × RegisterMatrix K) :=
  (sourceLabels (M+K)).map (fun l => (leftBlockSource M K ε g l,rightBlockSource M K ε g l))

private theorem ofFn_split_at {α : Type*} {n a b : ℕ} (h : n=a+b) (f : Fin n → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin a => f ⟨i.val,by omega⟩) ++
      List.ofFn (fun i : Fin b => f ⟨a+i.val,by omega⟩) := by
  subst n
  exact List.ofFn_add

private theorem source_map_ofFn {α : Type*} (n : ℕ) (f : SourceLabel n → α) :
    (sourceLabels n).map f =
      (List.ofFn (fun j : Fin n => [f (Sum.inl (j,false)),f (Sum.inl (j,true))])).flatten ++
      List.ofFn (fun e : Fin (n-1) => f (Sum.inr e)) := by
  simp only [sourceLabels,List.map_append,List.map_cons,List.map_nil,
    List.finRange,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def]

private theorem interleaved_ofFn (n : ℕ) (ε g : ℝ) :
    interleaved n (localA ε g) (localB ε g) =
      (List.ofFn (fun j : Fin n => [slot j (localA ε g),slot j (localB ε g)])).flatten := by
  simp only [interleaved,interleavedTags,liftTags,List.map_cons,
    List.map_nil,List.finRange,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def]

private theorem left_source_list (M K : ℕ) (ε g : ℝ) (hM : 0 < M) :
    (sourceLabels (M+K)).map (leftBlockSource M K ε g) =
      interleaved M (localA ε g) (localB ε g) ++
      (List.replicate K [0,0]).flatten ++
      List.ofFn (bond (N:=M) g) ++ List.replicate K 0 := by
  rw [source_map_ofFn,ofFn_split_at rfl
    (fun j : Fin (M+K) => [leftBlockSource M K ε g (Sum.inl (j,false)),
      leftBlockSource M K ε g (Sum.inl (j,true))])]
  have honL : (fun j : Fin M =>
      [leftBlockSource M K ε g (Sum.inl (⟨j.val,by omega⟩,false)),
       leftBlockSource M K ε g (Sum.inl (⟨j.val,by omega⟩,true))]) =
      (fun j => [slot j (localA ε g),slot j (localB ε g)]) := by
    funext j
    simp [leftBlockSource,j.isLt]
  have honR : (fun j : Fin K =>
      [leftBlockSource M K ε g (Sum.inl (⟨M+j.val,by omega⟩,false)),
       leftBlockSource M K ε g (Sum.inl (⟨M+j.val,by omega⟩,true))]) =
      (fun _ => [0,0]) := by
    funext j
    have hnot : ¬M+j.val<M := by omega
    simp [leftBlockSource,hnot]
  have hb : M+K-1=(M-1)+K := by omega
  rw [ofFn_split_at hb (fun e : Fin (M+K-1) => leftBlockSource M K ε g (Sum.inr e))]
  have heL : (fun e : Fin (M-1) =>
      leftBlockSource M K ε g (Sum.inr ⟨e.val,by omega⟩)) = bond (N:=M) g := by
    funext e
    have hi : e.val+1<M := by have := e.isLt; omega
    simp only [leftBlockSource,dif_pos hi]
  have heR : (fun e : Fin K =>
      leftBlockSource M K ε g (Sum.inr ⟨M-1+e.val,by omega⟩)) = (fun _ => 0) := by
    funext e
    have hi : ¬M-1+e.val+1<M := by omega
    simp only [leftBlockSource,dif_neg hi]
  rw [honL,honR,heL,heR,List.ofFn_const,List.ofFn_const,List.flatten_append,
    ← interleaved_ofFn]
  simp only [List.append_assoc]

private theorem right_source_list (M K : ℕ) (ε g : ℝ) (hK : 0 < K) :
    (sourceLabels (M+K)).map (rightBlockSource M K ε g) =
      (List.replicate M [0,0]).flatten ++
      interleaved K (localA ε g) (localB ε g) ++
      List.replicate M 0 ++ List.ofFn (bond (N:=K) g) := by
  rw [source_map_ofFn,ofFn_split_at rfl
    (fun j : Fin (M+K) => [rightBlockSource M K ε g (Sum.inl (j,false)),
      rightBlockSource M K ε g (Sum.inl (j,true))])]
  have honL : (fun j : Fin M =>
      [rightBlockSource M K ε g (Sum.inl (⟨j.val,by omega⟩,false)),
       rightBlockSource M K ε g (Sum.inl (⟨j.val,by omega⟩,true))]) =
      (fun _ => [0,0]) := by
    funext j
    have hi : ¬M≤j.val := by have := j.isLt; omega
    simp [rightBlockSource,hi]
  have honR : (fun j : Fin K =>
      [rightBlockSource M K ε g (Sum.inl (⟨M+j.val,by omega⟩,false)),
       rightBlockSource M K ε g (Sum.inl (⟨M+j.val,by omega⟩,true))]) =
      (fun j => [slot j (localA ε g),slot j (localB ε g)]) := by
    funext j
    have hi : M≤M+j.val := by omega
    simp [rightBlockSource,hi]
  have hb : M+K-1=M+(K-1) := by omega
  rw [ofFn_split_at hb (fun e : Fin (M+K-1) => rightBlockSource M K ε g (Sum.inr e))]
  have heL : (fun e : Fin M =>
      rightBlockSource M K ε g (Sum.inr ⟨e.val,by omega⟩)) = (fun _ => 0) := by
    funext e
    have hi : ¬M≤e.val := by have := e.isLt; omega
    simp only [rightBlockSource,dif_neg hi]
  have heR : (fun e : Fin (K-1) =>
      rightBlockSource M K ε g (Sum.inr ⟨M+e.val,by omega⟩)) = bond (N:=K) g := by
    funext e
    have hi : M≤M+e.val := by omega
    simp [rightBlockSource,hi]
  rw [honL,honR,heL,heR,List.ofFn_const,List.ofFn_const,List.flatten_append,
    ← interleaved_ofFn]
  simp only [List.append_assoc]

private theorem left_zero_source (K : ℕ) (ε g : ℝ) :
    leftBlockSource 0 K ε g = (fun _ => 0) := by
  funext l
  rcases l with ⟨j,b⟩ | e
  · simp [leftBlockSource]
  · simp [leftBlockSource]

private theorem right_zero_source (M : ℕ) (ε g : ℝ) :
    rightBlockSource M 0 ε g = (fun _ => 0) := by
  funext l
  rcases l with ⟨j,b⟩ | e
  · have hi : ¬M≤j.val := by have := j.isLt; omega
    simp only [rightBlockSource,dif_neg hi]
  · have hi : ¬M≤e.val := by have := e.isLt; omega
    simp only [rightBlockSource,dif_neg hi]

/-- The exact ordered projection can contain internal zero positions.
Filtering removes those positions and any genuinely zero physical generators. -/
theorem leftBlockSource_filter_zero (M K : ℕ) (ε g : ℝ) :
    ((sourceLabels (M+K)).map (leftBlockSource M K ε g)).filter
        (fun X => decide (X≠0)) =
      (input M ε g).filter (fun X => decide (X≠0)) := by
  rcases M with _ | M
  · rw [left_zero_source]
    simp [input,interleaved,interleavedTags,liftTags]
  · rw [left_source_list (M+1) K ε g (by omega)]
    simp [input,List.filter_flatten]

theorem rightBlockSource_filter_zero (M K : ℕ) (ε g : ℝ) :
    ((sourceLabels (M+K)).map (rightBlockSource M K ε g)).filter
        (fun X => decide (X≠0)) =
      (input K ε g).filter (fun X => decide (X≠0)) := by
  rcases K with _ | K
  · rw [right_zero_source]
    simp [input,interleaved,interleavedTags,liftTags]
  · rw [right_source_list M (K+1) ε g (by omega)]
    simp [input,List.filter_flatten]

private theorem sum_filter_zero {N : ℕ} (xs : List (RegisterMatrix N)) :
    xs.sum = (xs.filter (fun X => decide (X≠0))).sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    by_cases hX : X=0
    · simp [hX,ih]
    · simp [hX,ih]

theorem leftBlock_sum (M K : ℕ) (ε g : ℝ) :
    ((blockSourcePairs M K ε g).map Prod.fst).sum = hamiltonian M ε g := by
  change (((sourceLabels (M+K)).map (fun l =>
    (leftBlockSource M K ε g l,rightBlockSource M K ε g l))).map Prod.fst).sum = _
  rw [List.map_map]
  change ((sourceLabels (M+K)).map (leftBlockSource M K ε g)).sum = _
  rw [sum_filter_zero,leftBlockSource_filter_zero M K ε g,← sum_filter_zero,input_sum]

theorem rightBlock_sum (M K : ℕ) (ε g : ℝ) :
    ((blockSourcePairs M K ε g).map Prod.snd).sum = hamiltonian K ε g := by
  change (((sourceLabels (M+K)).map (fun l =>
    (leftBlockSource M K ε g l,rightBlockSource M K ε g l))).map Prod.snd).sum = _
  rw [List.map_map]
  change ((sourceLabels (M+K)).map (rightBlockSource M K ε g)).sum = _
  rw [sum_filter_zero,rightBlockSource_filter_zero M K ε g,← sum_filter_zero,input_sum]

/-- Only the analysis reference removes zeros. The original projected list
still has one position per original source label in its recursive execution. -/
theorem leftBlock_execution (M K k r : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiWord ((blockSourcePairs M K ε g).map Prod.fst) k t r).prod =
      (recursiveSuzukiWord (input M ε g) k t r).prod := by
  unfold blockSourcePairs
  rw [List.map_map]
  change (recursiveSuzukiWord ((sourceLabels (M+K)).map (leftBlockSource M K ε g)) k t r).prod = _
  rw [suzuki_execution_filter_zero,leftBlockSource_filter_zero,← suzuki_execution_filter_zero]

theorem rightBlock_execution (M K k r : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiWord ((blockSourcePairs M K ε g).map Prod.snd) k t r).prod =
      (recursiveSuzukiWord (input K ε g) k t r).prod := by
  unfold blockSourcePairs
  rw [List.map_map]
  change (recursiveSuzukiWord ((sourceLabels (M+K)).map (rightBlockSource M K ε g)) k t r).prod = _
  rw [suzuki_execution_filter_zero,rightBlockSource_filter_zero,← suzuki_execution_filter_zero]

#print axioms leftBlockSource
#print axioms rightBlockSource
#print axioms blockSourcePairs
#print axioms leftBlockSource_filter_zero
#print axioms rightBlockSource_filter_zero
#print axioms leftBlock_sum
#print axioms rightBlock_sum
#print axioms leftBlock_execution
#print axioms rightBlock_execution
end TrotterNonquadraticResearch
