import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeRoutedNativeWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePhysicalProviderStep

/-! The current physical label selects actual flat native instructions.
Only its positive-time local provider contract is used; negative-time
factors are literal adjoints and zero time retains the charged route. -/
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

def nativeRoutingCharge {d L : ℕ} : PhysicalLabel (LatticeSite d L) → ℕ
  | .inl _ => 0
  | .inr e => 6*(latticeL1Distance e.1 e.2-1)

def nativePhysicalProviderWord {d L : ℕ}
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (q : ℚ) : List (RoutedNativeGate (LatticeSite d L)) :=
  match lab with
  | .inl v => routedOneWord v (canonicalLocalWord (one v) q)
  | .inr e => routedPairWord e.1 e.2 (canonicalLocalWord (pair e) q)

private theorem canonical_factors_unitary {I : Type} [Fintype I] [DecidableEq I]
    (positive : ℚ → List (Matrix I I ℂ))
    (hpositive : ∀ q : ℚ, 0 < q → ∀ U ∈ positive q, U ∈ Matrix.unitaryGroup I ℂ)
    (q : ℚ) : ∀ U ∈ canonicalLocalWord positive q, U ∈ Matrix.unitaryGroup I ℂ := by
  unfold canonicalLocalWord
  split_ifs with hzero hneg
  · simp
  · intro U hU
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hU
    have hw := hpositive |q| (abs_pos.mpr hzero) W (List.mem_reverse.mp hW)
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hw
  · exact hpositive |q| (abs_pos.mpr hzero)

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

variable {d L : ℕ}

theorem nativePhysicalProviderWord_operation
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    operation nativeMatrix (nativePhysicalProviderWord one pair lab q)=
      (physicalProviderWord one pair lab q).prod := by
  cases lab with
  | inl v =>
    rw [nativePhysicalProviderWord,routedOneWord_operation,physicalProviderWord,one_word_prod]
  | inr e =>
    rw [nativePhysicalProviderWord,routedPairWord_operation e.1 e.2 h.1,
      physicalProviderWord,two_word_prod e.1 e.2 h.1]

theorem nativePhysicalProviderWord_length
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (q : ℚ) :
    (nativePhysicalProviderWord one pair lab q).length=
      (physicalProviderWord one pair lab q).length+nativeRoutingCharge lab := by
  cases lab <;> simp only [nativePhysicalProviderWord,routedOneWord_length,routedPairWord_length,
    physicalProviderWord,List.length_map,nativeRoutingCharge,Nat.add_zero]

theorem nativePhysicalProviderWord_factors_unitary
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    ∀ g ∈ nativePhysicalProviderWord one pair lab q,
      nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ := by
  cases lab with
  | inl v =>
    exact routedOneWord_factors_unitary v _ (canonical_factors_unitary _ h.2.1 q)
  | inr e =>
    exact routedPairWord_factors_unitary e.1 e.2 h.1 _ (canonical_factors_unitary _ h.2.2.1 q)

theorem nativePhysicalProviderWord_adjacent
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    ∀ g ∈ nativePhysicalProviderWord one pair lab q, nativeAdjacent g := by
  cases lab with
  | inl v => exact routedOneWord_adjacent v _
  | inr e => exact routedPairWord_adjacent e.1 e.2 h.1 _

theorem nativePhysicalProviderWord_unitary
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    operation nativeMatrix (nativePhysicalProviderWord one pair lab q) ∈
      Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ :=
  operation_unitary nativeMatrix _ (nativePhysicalProviderWord_factors_unitary A B one pair lab eta h q)

theorem nativePhysicalProviderWord_error
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ) (heta : 0 ≤ eta)
    (h : PhysicalProviderContract A B one pair lab eta) (q : ℚ) :
    ‖operation nativeMatrix (nativePhysicalProviderWord one pair lab q)-
      NormedSpace.exp ((q : ℝ) • physicalLabelGenerator A B lab)‖ ≤ eta := by
  rw [nativePhysicalProviderWord_operation A B one pair lab eta h q]
  exact physicalProviderWord_error A B one pair lab eta heta h q

/-- A zero-time pair keeps the complete forward and reverse route data. -/
theorem nativePhysicalProviderWord_zero_pair
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) (x y : LatticeSite d L) :
    nativePhysicalProviderWord one pair (.inr (x,y)) 0=
      nativeCXRoute (manhattanForwardEdges x y)++nativeCXRoute (manhattanForwardEdges x y).reverse := by
  simp only [nativePhysicalProviderWord,canonicalLocalWord_zero,routedPairWord,List.reverse_nil,
    List.map_nil,List.append_nil]

theorem nativePhysicalProviderWord_zero_length
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) :
    (nativePhysicalProviderWord one pair lab 0).length=nativeRoutingCharge lab := by
  rw [nativePhysicalProviderWord_length,physicalProviderWord_zero,List.length_nil,Nat.zero_add]

theorem nativePhysicalProviderWord_zero_operation
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (lab : PhysicalLabel (LatticeSite d L)) (eta : ℝ)
    (h : PhysicalProviderContract A B one pair lab eta) :
    operation nativeMatrix (nativePhysicalProviderWord one pair lab 0)=1 := by
  rw [nativePhysicalProviderWord_operation A B one pair lab eta h 0,physicalProviderWord_zero,List.prod_nil]

private theorem operation_append {I M : Type} [Fintype I] [DecidableEq I]
    (f : M → Matrix I I ℂ) (xs ys : List M) :
    operation f (xs++ys)=operation f ys*operation f xs := by
  simp only [operation_eq_prod,List.reverse_append,List.map_append,List.prod_append]

/-- Flattening chronological blocks preserves their actual ordered operation. -/
theorem chronological_operation_flatMap {I M K : Type} [Fintype I] [DecidableEq I]
    (f : K → Matrix I I ℂ) (word : M → List K) (xs : List M) :
    operation f (xs.flatMap word)=operation (fun x => operation f (word x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,operation_append,ih,operation]

#print axioms nativeRoutingCharge
#print axioms nativePhysicalProviderWord
#print axioms nativePhysicalProviderWord_operation
#print axioms nativePhysicalProviderWord_length
#print axioms nativePhysicalProviderWord_factors_unitary
#print axioms nativePhysicalProviderWord_adjacent
#print axioms nativePhysicalProviderWord_unitary
#print axioms nativePhysicalProviderWord_error
#print axioms nativePhysicalProviderWord_zero_pair
#print axioms nativePhysicalProviderWord_zero_length
#print axioms nativePhysicalProviderWord_zero_operation
#print axioms chronological_operation_flatMap
end TrotterLongRangeResearch
