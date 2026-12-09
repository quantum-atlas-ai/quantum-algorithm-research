import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! Exact syntax receipts of the local numerical amplification word.
Only input preparation and its inverse remain queries. Every occurrence of a
local table or a source-reflection gate contributes to the fixed-gate count.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix

private theorem fixed_table_word_counts {A H : Type*}
    (f : A → Matrix H H ℂ) (xs : List A) :
    adjointQueryCount (xs.map (fun x => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (f x))) = 0 ∧
      adjointGateCount (xs.map (fun x => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (f x))) = xs.length := by
  induction xs with
  | nil => simp [adjointQueryCount, adjointGateCount]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, adjointQueryCount, adjointGateCount,
      ih.1, ih.2, and_self]

/-- Each numerical PREPARE consists of its two actual label tables. -/
theorem localPhysicalPrepareWord_counts (n : ℕ) (c h d : ℚ) (b : ℕ) :
    adjointQueryCount (localPhysicalPrepareWord n c h d b) = 0 ∧
      adjointGateCount (localPhysicalPrepareWord n c h d b) = 2 := by
  simp [localPhysicalPrepareWord, adjointQueryCount, adjointGateCount]

/-- SELECT includes both strings' complete wire tables and its label phase. -/
theorem localPhysicalSelectWord_counts (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    adjointQueryCount (localPhysicalSelectWord n p q c h d) = 0 ∧
      adjointGateCount (localPhysicalSelectWord n p q c h d) = 2 * n + 1 := by
  have hcodes : (localPauliSelectCodes n p q c h d).length = 2 * n + 1 := by
    simp [localPauliSelectCodes, two_mul, Nat.add_assoc]
  have hh := fixed_table_word_counts
    (fun g => localPhysicalLift n (localSelectMatrix g))
    (localPauliSelectCodes n p q c h d).reverse
  rw [List.length_reverse, hcodes] at hh
  exact hh

/-- Source reflection retains every gate in the actual clean implementation. -/
theorem localPhysicalSourceWord_counts (n : ℕ) (i₀ : Reg n) :
    adjointQueryCount (localPhysicalSourceWord n i₀) = 0 ∧
      adjointGateCount (localPhysicalSourceWord n i₀) =
        (localSourceSteps (2 + n)
          (localDataJoin n (explicitThreeLabelCode none, i₀))).length := by
  have hh := fixed_table_word_counts reflectionGateMatrix
    (localSourceSteps (2 + n)
      (localDataJoin n (explicitThreeLabelCode none, i₀))).reverse
  rw [List.length_reverse] at hh
  exact hh

/-- The success mark is one finite label-phase table. -/
theorem localPhysicalMarkWord_counts (n : ℕ) :
    adjointQueryCount (localPhysicalMarkWord n) = 0 ∧
      adjointGateCount (localPhysicalMarkWord n) = 1 := by
  simp [localPhysicalMarkWord, adjointQueryCount, adjointGateCount]

/-- A complete LCU occurrence has two PREPARE directions and the paid SELECT. -/
theorem localPhysicalLCUWord_counts (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ) :
    adjointQueryCount (localPhysicalLCUWord n p q c h d b) = 0 ∧
      adjointGateCount (localPhysicalLCUWord n p q c h d b) = 2 * n + 5 := by
  obtain ⟨hpq, hpg⟩ := localPhysicalPrepareWord_counts n c h d b
  obtain ⟨hsq, hsg⟩ := localPhysicalSelectWord_counts n p q c h d
  simp only [localPhysicalLCUWord, adjointQueryCount_append,
    adjointQueryCount_adjointCircuit, adjointGateCount_append,
    adjointGateCount_adjointCircuit, hpq, hpg, hsq, hsg]
  constructor
  · norm_num
  · ring

private theorem local_word_repetition_counts {H : Type*}
    (word : List (AdjointStep H)) (r : ℕ) :
    adjointQueryCount (List.replicate r word).flatten = r * adjointQueryCount word ∧
      adjointGateCount (List.replicate r word).flatten = r * adjointGateCount word := by
  induction r with
  | zero => simp [adjointQueryCount, adjointGateCount]
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, adjointQueryCount_append,
      adjointGateCount_append, ih.1, ih.2]
    constructor <;> ring

/-- The local expansion pays `2r+1` input queries and the exact original
fixed-table/source-gate receipt. No SELECT or source synthesis theorem is assumed. -/
theorem localPhysicalAAWord_counts (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ) :
    adjointQueryCount (localPhysicalAAWord n p q c h d b i₀ r) = 2 * r + 1 ∧
      adjointGateCount (localPhysicalAAWord n p q c h d b i₀ r) =
        (2 * r + 1) * (2 * n + 5) + r *
          ((localSourceSteps (2 + n)
            (localDataJoin n (explicitThreeLabelCode none, i₀))).length + 1) := by
  let W := localPhysicalLCUWord n p q c h d b
  let source := localSourceSteps (2 + n)
    (localDataJoin n (explicitThreeLabelCode none, i₀))
  let round := W ++ [.forward] ++ localPhysicalSourceWord n i₀ ++ [.backward] ++
    adjointCircuit W ++ localPhysicalMarkWord n
  have hWq : adjointQueryCount W = 0 :=
    (localPhysicalLCUWord_counts n p q c h d b).1
  have hWg : adjointGateCount W = 2 * n + 5 :=
    (localPhysicalLCUWord_counts n p q c h d b).2
  obtain ⟨hsq, hsg⟩ := localPhysicalSourceWord_counts n i₀
  obtain ⟨hmq, hmg⟩ := localPhysicalMarkWord_counts n
  have hround : adjointQueryCount round = 2 ∧
      adjointGateCount round = 2 * (2 * n + 5) + source.length + 1 := by
    simp only [round, adjointQueryCount_append, adjointGateCount_append,
      adjointQueryCount_adjointCircuit, adjointGateCount_adjointCircuit,
      hWq, hWg, hsq, hsg, hmq, hmg, adjointQueryCount, adjointGateCount]
    constructor
    · norm_num
    · dsimp only [source]
      ring
  have hrepeat := local_word_repetition_counts round r
  change adjointQueryCount ((List.replicate r round).flatten ++ W ++ [.forward]) =
      2 * r + 1 ∧
    adjointGateCount ((List.replicate r round).flatten ++ W ++ [.forward]) =
      (2 * r + 1) * (2 * n + 5) + r * (source.length + 1)
  simp only [adjointQueryCount_append, adjointGateCount_append, hrepeat.1, hrepeat.2,
    hround.1, hround.2, hWq, hWg, adjointQueryCount, adjointGateCount]
  constructor <;> ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
