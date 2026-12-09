module

public import QuantumAlgorithmResearch.QlsParallelDepth.GuardedBell
public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!

A bank of guarded Bell bridges on disjoint data pairs and a shared flag.
The forward and adjoint words consist of the same counted instructions
used by the point-access tape.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.BellBank

open FixedGates PhysicalTape

/-- Every pair names both physical qubits. Different pairs never
overlap, even if the controlling flag is shared. -/
def disjoint {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

def valid {n : ℕ} (c : Fin n) (p : Fin n × Fin n) : Prop :=
  c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2

def word {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n)) : List (Gate n) :=
  pairs.flatMap fun p => GuardedBell.word c p.1 p.2

theorem word_length {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n)) :
    (word c pairs).length = 30 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [word, List.flatMap_cons, List.length_append, List.length_cons]
    change 30 + (word c ps).length = _
    rw [ih, Nat.mul_succ, Nat.add_comm]

theorem word_legal {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n))
    (h : ∀ p ∈ pairs, valid c p) : reflectionLegal ((word c pairs).map denote) := by
  induction pairs with
  | nil => simp [word, reflectionLegal]
  | cons p ps ih =>
    rw [word, List.flatMap_cons, List.map_append, reflectionLegal_append]
    obtain ⟨h₁, h₂, h₃⟩ := h p List.mem_cons_self
    exact ⟨(GuardedBell.resources _ _ _ h₁ h₂ h₃).1,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

/-- Follow the zero and one amplitudes of each active Bell pair. The
mathematical tensor expansion is separate from the emitted gate word. -/
noncomputable def activeState {n : ℕ} : List (Fin n × Fin n) → Reg n → QState (Reg n)
  | [], x => Ket x
  | p :: ps, x => (Real.sqrt 2 : ℂ)⁻¹ •
      (activeState ps x + activeState ps (Function.update (Function.update x p.1 true) p.2 true))

/-- Execute all bridge activations on the same full state. Every
amplitude of the enabled bank has the product of the physical pair
factors, and the inactive bank preserves the original state. -/
theorem run_word {n : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n)) (x : Reg n)
    (h : ∀ p ∈ pairs, valid c p) (hd : pairs.Pairwise disjoint)
    (hz : ∀ p ∈ pairs, x p.1 = false ∧ x p.2 = false) :
    FixedGates.run (word c pairs) (Ket x) = if x c then activeState pairs x else Ket x := by
  induction pairs generalizing x with
  | nil => simp [word, activeState, FixedGates.run, reflectionCompile]
  | cons p ps ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h p List.mem_cons_self
    obtain ⟨hz₁, hz₂⟩ := hz p List.mem_cons_self
    have hh : ∀ q ∈ ps, valid c q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hzz : ∀ q ∈ ps, x q.1 = false ∧ x q.2 = false :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    obtain ⟨hd₁, hd₂⟩ := List.pairwise_cons.mp hd
    let y := Function.update (Function.update x p.1 true) p.2 true
    have hy : y c = x c := by simp [y, Function.update_of_ne h₁, Function.update_of_ne h₂]
    have hyz (q : Fin n × Fin n) (hq : q ∈ ps) : y q.1 = false ∧ y q.2 = false := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hd₁ q hq
      simpa only [y, Function.update_of_ne h₃.symm, Function.update_of_ne h₁.symm,
        Function.update_of_ne h₂.symm, Function.update_of_ne h₄.symm] using hzz q hq
    rw [word, List.flatMap_cons, FixedGates.run_append, GuardedBell.run_clean _ _ _ h₁ h₂ h₃ _ hz₁ hz₂]
    change FixedGates.run (word c ps)
      (if x c then (Real.sqrt 2 : ℂ)⁻¹ • (Ket x + Ket y) else Ket x) = _
    by_cases hc : x c = true
    · simp only [hc, ite_true, activeState]
      have hsmul (z : ℂ) (v : QState (Reg n)) :
          FixedGates.run (word c ps) (z • v) = z • FixedGates.run (word c ps) v :=
        run_reflectionCompile_smul _ _ _
      have hadd (u v : QState (Reg n)) :
          FixedGates.run (word c ps) (u + v) = FixedGates.run (word c ps) u + FixedGates.run (word c ps) v := by
        simp only [FixedGates.run, run_reflectionCompile, reflectionApplyGate_add]
      rw [hsmul, hadd, ih x hh hd₂ hzz, ih y hh hd₂ hyz, hy, hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc, ih x hh hd₂ hzz, ite_eq_right hc]

/-- The Bell bank is an ordinary physical tape with exact gate work,
and its emitted inverse has the same totals. -/
theorem tape_resources {n aw slots vw : ℕ} (c : Fin n) (pairs : List (Fin n × Fin n)) :
    let forward := serial (aw := aw) (slots := slots) (vw := vw) (word c pairs)
    PhysicalTape.resources forward = (30 * pairs.length, 0, 30 * pairs.length) ∧
      PhysicalTape.resources (PhysicalTape.adjoint forward) = PhysicalTape.resources forward := by
  exact ⟨by rw [serial_resources, word_length], adjoint_resources _⟩

end QuantumAlgorithmResearch.QlsParallelDepth.BellBank
