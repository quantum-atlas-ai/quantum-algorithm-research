import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedModel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual decoded record order, ordinary query directions and CP-fold action. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
open Matrix
open scoped Classical

theorem forwardCalls_append {H : Type*} (xs ys : List (AdjointStep H)) :
    forwardCalls (xs ++ ys) = forwardCalls xs + forwardCalls ys := by
  induction xs with
  | nil => simp [forwardCalls]
  | cons x xs ih => cases x <;> simp [forwardCalls, ih, Nat.add_right_comm]

theorem backwardCalls_append {H : Type*} (xs ys : List (AdjointStep H)) :
    backwardCalls (xs ++ ys) = backwardCalls xs + backwardCalls ys := by
  induction xs with
  | nil => simp [backwardCalls]
  | cons x xs ih => cases x <;> simp [backwardCalls, ih, Nat.add_right_comm]

theorem forwardCalls_reverse {H : Type*} (xs : List (AdjointStep H)) :
    forwardCalls xs.reverse = forwardCalls xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, forwardCalls_append, ih]
    cases x <;> simp [forwardCalls]

theorem backwardCalls_reverse {H : Type*} (xs : List (AdjointStep H)) :
    backwardCalls xs.reverse = backwardCalls xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, backwardCalls_append, ih]
    cases x <;> simp [backwardCalls]

theorem queryCount_directions {H : Type*} (xs : List (AdjointStep H)) :
    adjointQueryCount xs = forwardCalls xs + backwardCalls xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [adjointQueryCount, forwardCalls, backwardCalls, ih] <;> omega

theorem gateCount_reverse {H : Type*} (xs : List (AdjointStep H)) :
    adjointGateCount xs.reverse = adjointGateCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, adjointGateCount_append, ih]
    cases x <;> simp [adjointGateCount]

private theorem directions_zero {H : Type*} (xs : List (AdjointStep H))
    (hq : adjointQueryCount xs = 0) : forwardCalls xs = 0 ∧ backwardCalls xs = 0 := by
  have h := queryCount_directions xs
  omega

private theorem directions_repeat {H : Type*} (xs : List (AdjointStep H)) (r : ℕ) :
    forwardCalls (List.replicate r xs).flatten = r * forwardCalls xs ∧
      backwardCalls (List.replicate r xs).flatten = r * backwardCalls xs := by
  induction r with
  | zero => simp [forwardCalls, backwardCalls]
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, forwardCalls_append,
      backwardCalls_append, ih.1, ih.2]
    constructor <;> ring

theorem localWord_directions (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ) :
    forwardCalls (localPhysicalAAWord n p q c h d b i₀ r) = r+1 ∧
      backwardCalls (localPhysicalAAWord n p q c h d b i₀ r) = r := by
  let W := localPhysicalLCUWord n p q c h d b
  let round := W ++ [.forward] ++ localPhysicalSourceWord n i₀ ++ [.backward] ++
    adjointCircuit W ++ localPhysicalMarkWord n
  have hWq : adjointQueryCount W = 0 := (localPhysicalLCUWord_counts n p q c h d b).1
  obtain ⟨hWf,hWb⟩ := directions_zero W hWq
  obtain ⟨hAf,hAb⟩ := directions_zero (adjointCircuit W)
    ((adjointQueryCount_adjointCircuit W).trans hWq)
  obtain ⟨hSf,hSb⟩ := directions_zero (localPhysicalSourceWord n i₀)
    (localPhysicalSourceWord_counts n i₀).1
  obtain ⟨hMf,hMb⟩ := directions_zero (localPhysicalMarkWord n)
    (localPhysicalMarkWord_counts n).1
  have hround : forwardCalls round = 1 ∧ backwardCalls round = 1 := by
    simp only [round, forwardCalls_append, backwardCalls_append, hWf,hWb,hAf,hAb,
      hSf,hSb,hMf,hMb,forwardCalls,backwardCalls]
    norm_num
  obtain ⟨hRf,hRb⟩ := directions_repeat round r
  change forwardCalls ((List.replicate r round).flatten ++ W ++ [.forward]) = r+1 ∧
    backwardCalls ((List.replicate r round).flatten ++ W ++ [.forward]) = r
  simp only [forwardCalls_append,backwardCalls_append,hRf,hRb,hround.1,hround.2,
    hWf,hWb,forwardCalls,backwardCalls]
  constructor <;> omega

theorem chronologicalRun_product {H : Type*} [Fintype H] [DecidableEq H]
    (O : Matrix H H ℂ) (word : List (AdjointStep H)) (ψ : Qatlib.Foundations.PureStateMath.QState H) :
    chronologicalRun O word ψ = ApplyGate (evaluate O word.reverse) ψ := by
  induction word generalizing ψ with
  | nil => simp [chronologicalRun,evaluate,applyGate_one]
  | cons token rest ih =>
    change chronologicalRun O rest (ApplyGate (instructionMatrix O token) ψ) = _
    rw [ih]
    simp only [List.reverse_cons,evaluate_append,evaluate,Matrix.mul_one,applyGate_mul]

theorem cpFold_product (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (word : List (AdjointStep (LocalPhysicalRegister n))) :
    cpFold n B word = conjBranch (relabelGate (localPhysicalFinCode n)
      (evaluate (localPhysicalInput n B) word.reverse)) := by
  induction word with
  | nil =>
    rw [cpFold,List.reverse_nil,evaluate,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
    ext X i j
    simp
  | cons token rest ih =>
    rw [cpFold,ih,stepMap,conjBranch_comp,← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
    simp only [List.reverse_cons,evaluate_append,evaluate,Matrix.mul_one]

theorem windowBits_eq (A Ω T E Z : BinaryRationalInput) :
    windowBits A Ω T E Z = rationalAmplificationBits
      (rationalTightFamilyRadius A.value Ω.value T.value E.value) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := raw_generated_schedule_semantics A Ω T E Z
  exact hs

attribute [local irreducible] computedRawSchedule NativeWord.expectedOutput
  NativeWord.expectedOps NativeWord.numericTapes

theorem emittedSteps_eq (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) :
    emittedSteps A Ω T E Z n p q i₀ r =
      (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r).reverse := by
  have hg := NativeWord.generated_semantics A Ω T E Z ha haw n p q i₀ r
  dsimp only [NativeWord.GeneratedSemantics] at hg
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_⟩ := raw_generated_schedule_semantics A Ω T E Z
  have hw : NativeWord.denote n (NativeWord.expectedOps A Ω T E Z n p q i₀ r) =
      rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r := by
    simpa only [rationalLocalGeneratedWord,hb] using hg.2.2.1
  simp only [emittedSteps,steps,chronologicalRecords,decodedRecords,emittedBytes,hg.1,
    List.map_reverse]
  exact congrArg List.reverse hw

theorem run_eq (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (r : ℕ) :
    run A Ω T E Z n p q i₀ B r =
      rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀ r := by
  rw [run,emittedSteps_eq A Ω T E Z ha haw,chronologicalRun_product,List.reverse_reverse]
  rfl

theorem emitted_cpFold (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (r : ℕ) :
    cpFold n B (emittedSteps A Ω T E Z n p q i₀ r) =
      conjBranch (relabelGate (localPhysicalFinCode n)
        (evaluate (localPhysicalInput n B)
          (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r))) := by
  rw [emittedSteps_eq A Ω T E Z ha haw,cpFold_product,List.reverse_reverse]

theorem emitted_directions (A Ω T E Z : BinaryRationalInput)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) :
    forwardCalls (emittedSteps A Ω T E Z n p q i₀ r) = r+1 ∧
      backwardCalls (emittedSteps A Ω T E Z n p q i₀ r) = r := by
  rw [emittedSteps_eq A Ω T E Z ha haw,forwardCalls_reverse,backwardCalls_reverse]
  exact localWord_directions n p q _ _ _ _ i₀ r

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
