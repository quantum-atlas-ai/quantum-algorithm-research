module

public import QuantumAlgorithmResearch.QlsParallelDepth.ControlHadamard

/-!

An enabled bridge acts by the actual Bell preparation sequence.
A disabled bridge preserves even dirty target registers.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.GuardedBell

open FixedGates

/-- Enable a Bell pair by applying a controlled Hadamard and a
controlled CX with the same intact flag. -/
def word {n : ℕ} (c a b : Fin n) : List (Gate n) :=
  ControlHadamard.word c a ++ toffoli c a b

/-- The physical pair activation has exactly thirty ordinary gates and
requires no point-table calls. -/
theorem resources {n : ℕ} (c a b : Fin n) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    reflectionLegal ((word c a b).map denote) ∧ (word c a b).length = 30 ∧
      QueryCount (reflectionCompile ((word c a b).map denote)) = 0 := by
  refine ⟨?_, rfl, queryCount_reflectionCompile _⟩
  unfold word
  rw [List.map_append, reflectionLegal_append, toffoli_denote]
  exact ⟨(ControlHadamard.resources c a hca).1, toffoliLocalSteps_legal c a b hca hcb hab⟩

/-- A disabled bridge is exactly identity on its basis fibre; on
an enabled clean pair the emitted word creates the normalized Bell
superposition and preserves every other wire. -/
theorem run_clean {n : ℕ} (c a b : Fin n) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (x : Reg n) (hxa : x a = false) (hxb : x b = false) :
    run (word c a b) (Ket x) =
      if x c then
        (Real.sqrt 2 : ℂ)⁻¹ •
          (Ket x + Ket (Function.update (Function.update x a true) b true))
      else Ket x := by
  have hT (y : Reg n) : run (toffoli c a b) (Ket y) =
      Ket (Function.update y b (y b ^^ (y c && y a))) := by
    unfold run
    rw [toffoli_denote]
    exact (local_toffoli_fifteen_exact n c a b hca hcb hab).2.2 y
  have hf : Function.update x a false = x := by
    rw [← hxa]
    exact Function.update_eq_self _ _
  have hg : Function.update x b false = x := by
    rw [← hxb]
    exact Function.update_eq_self _ _
  unfold word
  rw [FixedGates.run_append, ControlHadamard.run_word _ _ hca]
  by_cases hc : x c = true
  · simp only [hc, ite_true]
    rw [applyGate_wireGate_ket, hxa]
    have hs (z : QState (Reg n)) (c' : ℂ) :
        run (toffoli c a b) (c' • z) = c' • run (toffoli c a b) z :=
      run_reflectionCompile_smul _ _ _
    have hsum (u v : QState (Reg n)) :
        run (toffoli c a b) (u + v) = run (toffoli c a b) u + run (toffoli c a b) v := by
      simp only [run, run_reflectionCompile, reflectionApplyGate_add]
    rw [hsum, hs, hs, hf, hT, hT, hc, hxb, hxa, Function.update_of_ne hca, hc,
      Function.update_of_ne hab.symm, hxb, Function.update_self]
    simp [Hadamard, hg, smul_add]
  · simp only [hc, Bool.false_eq_true, ite_false, wireGate_one, applyGate_one]
    rw [hT]
    simp [Bool.eq_false_of_not_eq_true hc, hxb, hg]

/-- The emitted adjoint implements coherently unpreparing the very
same guarded bridge. It has the same physical gate cost. -/
theorem adjoint_restores {n : ℕ} (c a b : Fin n) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (ψ : QState (Reg n)) :
    run (adjoint (word c a b)) (run (word c a b) ψ) = ψ ∧
      (adjoint (word c a b)).length = 30 := by
  refine ⟨run_adjoint _ (resources c a b hca hcb hab).1 ψ, ?_⟩
  rw [adjoint, List.length_map, List.length_reverse, (resources c a b hca hcb hab).2.1]

end QuantumAlgorithmResearch.QlsParallelDepth.GuardedBell
