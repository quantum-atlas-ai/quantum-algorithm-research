import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedEmbedding
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeGaussianAlphabet
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapCX

/-! Actual Gaussian single-wire/CNOT instructions mapped into arbitrary selected
wires. Whole chronological programs are derived from primitive matrix equalities;
every unselected wire remains an arbitrary identity spectator. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem selectedNestedIte (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (h : p ∧ q ↔ r) (a : ℂ) :
    (if p then (if q then a else 0) else 0)=(if r then a else 0) := by
  by_cases hp : p
  · by_cases hq : q
    · calc
        _ = (if q then a else 0) := if_pos hp
        _ = a := if_pos hq
        _ = (if r then a else 0) := (if_pos (h.mp ⟨hp,hq⟩)).symm
    · have hr : ¬r := fun hr => hq (h.mpr hr).2
      calc
        _ = (if q then a else 0) := if_pos hp
        _ = 0 := if_neg hq
        _ = (if r then a else 0) := (if_neg hr).symm
  · have hr : ¬r := fun hr => hp (h.mpr hr).1
    exact (if_neg hp).trans (if_neg hr).symm

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]

theorem embedSelected_one_wire {K P : Type*} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] (w : K ↪ P) (k : K)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSelected w (embedOneQubit k A)=embedOneQubit (w k) A := by
  ext x y
  have he : ((∀ p : P, p ∉ Set.range w → x p=y p) ∧
      (∀ j : K, j ≠ k → x (w j)=y (w j))) ↔
      (∀ p : P, p ≠ w k → x p=y p) := by
    constructor
    · rintro ⟨ho,hi⟩ p hp
      by_cases hr : p ∈ Set.range w
      · obtain ⟨j,rfl⟩ := hr
        exact hi j (fun h => hp (congrArg w h))
      · exact ho p hr
    · intro h
      constructor
      · intro p hp
        exact h p (fun he => hp ⟨k,he.symm⟩)
      · intro j hj
        exact h (w j) (fun he => hj (w.injective he))
  refine (embedSelected_apply w (embedOneQubit k A) x y).trans ?_
  change (if (∀ p : P, p ∉ Set.range w → x p=y p) then
      (if (∀ j : K, j ≠ k → x (w j)=y (w j)) then A (x (w k)) (y (w k)) else 0)
      else 0)=(if (∀ p : P, p ≠ w k → x p=y p) then A (x (w k)) (y (w k)) else 0)
  exact selectedNestedIte _ _ _ he (A (x (w k)) (y (w k)))

theorem embedSelected_two_wires (w : K ↪ P) (u v : K)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedSelected w (embedTwoQubit u v A)=embedTwoQubit (w u) (w v) A := by
  ext x y
  have he : ((∀ p : P, p ∉ Set.range w → x p=y p) ∧
      (∀ j : K, j ≠ u → j ≠ v → x (w j)=y (w j))) ↔
      (∀ p : P, p ≠ w u → p ≠ w v → x p=y p) := by
    constructor
    · rintro ⟨ho,hi⟩ p hpu hpv
      by_cases hr : p ∈ Set.range w
      · obtain ⟨j,rfl⟩ := hr
        exact hi j (fun h => hpu (congrArg w h)) (fun h => hpv (congrArg w h))
      · exact ho p hr
    · intro h
      constructor
      · intro p hp
        exact h p (fun he => hp ⟨u,he.symm⟩) (fun he => hp ⟨v,he.symm⟩)
      · intro j hju hjv
        exact h (w j) (fun he => hju (w.injective he)) (fun he => hjv (w.injective he))
  refine (embedSelected_apply w (embedTwoQubit u v A) x y).trans ?_
  change (if (∀ p : P, p ∉ Set.range w → x p=y p) then
      (if (∀ j : K, j ≠ u → j ≠ v → x (w j)=y (w j)) then
        A (x (w u),x (w v)) (y (w u),y (w v)) else 0) else 0)=
      (if (∀ p : P, p ≠ w u → p ≠ w v → x p=y p) then
        A (x (w u),x (w v)) (y (w u),y (w v)) else 0)
  exact selectedNestedIte _ _ _ he (A (x (w u),x (w v)) (y (w u),y (w v)))

abbrev SelectedNativeInstruction (V : Type) := Sum (Fin 4 × V) (V × V)

def selectedNativeGate {V : Type} [Fintype V] [DecidableEq V] :
    SelectedNativeInstruction V → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | .inl p => embedOneQubit p.2 (gaussianGateMatrix p.1)
  | .inr p => physicalCX p.1 p.2

def selectedNativeMap (w : K ↪ P) : SelectedNativeInstruction K → SelectedNativeInstruction P
  | .inl p => .inl (p.1,w p.2)
  | .inr p => .inr (w p.1,w p.2)

def selectedNativeWordMatrix {V : Type} [Fintype V] [DecidableEq V]
    (word : List (SelectedNativeInstruction V)) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  operation selectedNativeGate word

def selectedNativeValid {V : Type} : SelectedNativeInstruction V → Prop
  | .inl _ => True
  | .inr p => p.1 ≠ p.2

theorem selectedNativeGate_mapped (w : K ↪ P) (g : SelectedNativeInstruction K) :
    selectedNativeGate (selectedNativeMap w g)=embedSelected w (selectedNativeGate g) := by
  cases g with
  | inl p => exact (embedSelected_one_wire w p.2 (gaussianGateMatrix p.1)).symm
  | inr p => exact (embedSelected_two_wires w p.1 p.2 pairCnot).symm

/-- The mapped word is proved to equal the embedding of its actual matrix. -/
theorem selectedNativeWordMatrix_mapped (w : K ↪ P)
    (word : List (SelectedNativeInstruction K)) :
    selectedNativeWordMatrix (word.map (selectedNativeMap w))=
      embedSelected w (selectedNativeWordMatrix word) := by
  induction word with
  | nil => exact (embedSelected_one w).symm
  | cons g word ih =>
    change selectedNativeWordMatrix (word.map (selectedNativeMap w))*
      selectedNativeGate (selectedNativeMap w g)=
      embedSelected w (selectedNativeWordMatrix word*selectedNativeGate g)
    rw [ih,selectedNativeGate_mapped,embedSelected_mul]

theorem selectedNativeWordMatrix_append {V : Type} [Fintype V] [DecidableEq V]
    (xs ys : List (SelectedNativeInstruction V)) :
    selectedNativeWordMatrix (xs++ys)=selectedNativeWordMatrix ys*selectedNativeWordMatrix xs := by
  simp only [selectedNativeWordMatrix,operation_eq_prod,List.reverse_append,List.map_append,
    List.prod_append]

theorem selectedNativeGate_unitary {V : Type} [Fintype V] [DecidableEq V]
    (g : SelectedNativeInstruction V) (hg : selectedNativeValid g) :
    selectedNativeGate g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  cases g with
  | inl p => exact embedOneQubit_unitary _ _ (gaussianGateMatrix_unitary p.1)
  | inr p => exact physicalCX_unitary _ _ hg

theorem selectedNativeWordMatrix_unitary {V : Type} [Fintype V] [DecidableEq V]
    (word : List (SelectedNativeInstruction V)) (hw : ∀ g ∈ word, selectedNativeValid g) :
    selectedNativeWordMatrix word ∈ Matrix.unitaryGroup (V → Fin 2) ℂ :=
  operation_unitary _ word (fun g hg => selectedNativeGate_unitary g (hw g hg))

def selectedRouteCXProgram (es : List (P × P)) : List (SelectedNativeInstruction P) :=
  (routeCXWord es).map Sum.inr

theorem selectedRouteCXProgram_matrix (es : List (P × P))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    selectedNativeWordMatrix (selectedRouteCXProgram es)=swapRouteMatrix es := by
  have he (word : List (P × P)) :
      selectedNativeWordMatrix (word.map Sum.inr)=operation (fun e => physicalCX e.1 e.2) word := by
    induction word with
    | nil => rfl
    | cons e word ih =>
      change selectedNativeWordMatrix (word.map Sum.inr)*physicalCX e.1 e.2=_
      rw [ih]
      rfl
  rw [selectedRouteCXProgram,he]
  exact routeCXWord_operation es hne

omit [Fintype P] [DecidableEq P] in
theorem selectedRouteCXProgram_reverse (es : List (P × P)) :
    (selectedRouteCXProgram es).reverse=selectedRouteCXProgram es.reverse := by
  simp only [selectedRouteCXProgram,← List.map_reverse,routeCXWord,List.reverse_flatMap]
  congr 2

def selectedRoutedProgram (es : List (P × P)) (w : K ↪ P)
    (word : List (SelectedNativeInstruction K)) : List (SelectedNativeInstruction P) :=
  selectedRouteCXProgram es ++
    word.map (selectedNativeMap (w.trans (swapRoutePermutation es).toEmbedding)) ++
      (selectedRouteCXProgram es).reverse

omit [Fintype P] in
private theorem selectedSwapPermutation_append (xs ys : List (P × P)) :
    swapRoutePermutation (xs++ys)=swapRoutePermutation ys*swapRoutePermutation xs := by
  induction xs with
  | nil => simp [swapRoutePermutation]
  | cons e xs ih => simp only [List.cons_append,swapRoutePermutation,ih,mul_assoc]

omit [Fintype P] in
private theorem selectedSwapPermutation_reverse (es : List (P × P)) :
    swapRoutePermutation es.reverse=(swapRoutePermutation es)⁻¹ := by
  induction es with
  | nil => simp [swapRoutePermutation]
  | cons e es ih =>
    rw [List.reverse_cons,selectedSwapPermutation_append,ih]
    simp only [swapRoutePermutation,one_mul,_root_.mul_inv_rev,Equiv.swap_inv]

/-- Full-register restoration holds for every actual local word, not just
clean inputs or a target matrix. Arbitrary moved spectators are restored. -/
theorem selectedRoutedProgram_matrix (es : List (P × P))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) (w : K ↪ P)
    (word : List (SelectedNativeInstruction K)) :
    selectedNativeWordMatrix (selectedRoutedProgram es w word)=
      embedSelected w (selectedNativeWordMatrix word) := by
  have hner : ∀ e ∈ es.reverse, e.1 ≠ e.2 :=
    fun e he => hne e (List.mem_reverse.mp he)
  rw [selectedRoutedProgram,selectedNativeWordMatrix_append,selectedNativeWordMatrix_append,
    selectedRouteCXProgram_reverse,selectedRouteCXProgram_matrix _ hner,
    selectedRouteCXProgram_matrix _ hne,selectedNativeWordMatrix_mapped,
    swapRouteMatrix_eq_permutation,swapRouteMatrix_eq_permutation,selectedSwapPermutation_reverse]
  let π := swapRoutePermutation es
  have hw : (w.trans π.toEmbedding).trans (π⁻¹).toEmbedding=w := by
    ext k
    change (π⁻¹) (π (w k))=w k
    exact π.symm_apply_apply (w k)
  have h := qubitPermutation_selected_transport π⁻¹ (w.trans π.toEmbedding)
    (selectedNativeWordMatrix word)
  rw [inv_inv,hw] at h
  simpa only [Matrix.mul_assoc] using h

theorem selectedRoutedProgram_error (es : List (P × P))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) (w : K ↪ P)
    (word : List (SelectedNativeInstruction K))
    (A : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    ‖selectedNativeWordMatrix (selectedRoutedProgram es w word)-embedSelected w A‖=
      ‖selectedNativeWordMatrix word-A‖ := by
  rw [selectedRoutedProgram_matrix es hne]
  exact embedSelected_norm_error w _ _

omit [Fintype K] [Fintype P] [DecidableEq K] in
theorem selectedRoutedProgram_length (es : List (P × P)) (w : K ↪ P)
    (word : List (SelectedNativeInstruction K)) :
    (selectedRoutedProgram es w word).length=word.length+6*es.length := by
  simp only [selectedRoutedProgram,List.length_append,List.length_map,List.length_reverse,
    selectedRouteCXProgram,routeCXWord_length]
  omega

#print axioms embedSelected_one_wire
#print axioms embedSelected_two_wires
#print axioms SelectedNativeInstruction
#print axioms selectedNativeGate
#print axioms selectedNativeMap
#print axioms selectedNativeWordMatrix
#print axioms selectedNativeValid
#print axioms selectedNativeGate_mapped
#print axioms selectedNativeWordMatrix_mapped
#print axioms selectedNativeWordMatrix_append
#print axioms selectedNativeGate_unitary
#print axioms selectedNativeWordMatrix_unitary
#print axioms selectedRouteCXProgram
#print axioms selectedRouteCXProgram_matrix
#print axioms selectedRouteCXProgram_reverse
#print axioms selectedRoutedProgram
#print axioms selectedRoutedProgram_matrix
#print axioms selectedRoutedProgram_error
#print axioms selectedRoutedProgram_length
end TrotterLongRangeResearch
