module

public import QuantumAlgorithmResearch.QlsParallelDepth.FixedGates

/-!

Wire-local conditional routing into the common output slot requires
a fixed-word controlled swap. The action is checked on dirty inputs.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SwapWord

open FixedGates

/-- Route two wires conditionally using two CX gates and one exact
Toffoli word. -/
def word {n : ℕ} (control a b : Fin n) : List (Gate n) :=
  [.cx b a] ++ toffoli control a b ++ [.cx b a]

/-- The same tape has the exact conditional swap action and preserves
all other wires. -/
theorem run_word {n : ℕ} (control a b : Fin n)
    (hca : control ≠ a) (hcb : control ≠ b) (hab : a ≠ b) (x : Reg n) :
    run (word control a b) (Ket x) =
      Ket (if x control then Function.update (Function.update x a (x b)) b (x a) else x) := by
  have hc (y : Reg n) : run [.cx b a] (Ket y) =
      Ket (Function.update y a (y a ^^ y b)) := applyGate_cnotGate_ket n b a hab.symm y
  have ht (y : Reg n) : run (toffoli control a b) (Ket y) =
      Ket (Function.update y b (y b ^^ (y control && y a))) := by
    unfold run
    rw [toffoli_denote]
    exact (local_toffoli_fifteen_exact n control a b hca hcb hab).2.2 y
  unfold word
  rw [FixedGates.run_append, FixedGates.run_append, hc, ht, hc]
  congr 1
  funext i
  by_cases hi : i = a
  · subst i
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_of_ne hca]
    cases x control <;> simp [Function.update_of_ne hab]
  · by_cases hj : i = b
    · subst i
      simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hca]
      cases x control
      · simp
      · simp
        cases x a <;> cases x b <;> rfl
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
      cases x control <;> simp [hi, hj]

/-- No arbitrary permutations or extra oracle reads are hidden in the
charged output routing. -/
theorem resources {n : ℕ} (control a b : Fin n)
    (hca : control ≠ a) (hcb : control ≠ b) (hab : a ≠ b) :
    reflectionLegal ((word control a b).map denote) ∧ (word control a b).length = 17 ∧
      QueryCount (reflectionCompile ((word control a b).map denote)) = 0 := by
  refine ⟨?_, rfl, queryCount_reflectionCompile _⟩
  have hc : reflectionLegal (([.cx b a] : List (Gate n)).map denote) := by
    simp [denote, reflectionLegal, reflectionGateLegal, hab.symm]
  unfold word
  rw [List.map_append, List.map_append, reflectionLegal_append, reflectionLegal_append, toffoli_denote]
  exact ⟨⟨hc, toffoliLocalSteps_legal control a b hca hcb hab⟩, hc⟩

end QuantumAlgorithmResearch.QlsParallelDepth.SwapWord
