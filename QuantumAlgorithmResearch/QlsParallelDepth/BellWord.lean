module

public import QuantumAlgorithmResearch.QlsParallelDepth.BellContraction
public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseBatch
public import QuantumAlgorithmResearch.QlsParallelDepth.FixedGates
public import Qatlib.Concepts.QftPreparation.LocalQFTImplementation

/-!

An independent Bell bridge has one Hadamard and one CNOT per wire
pair. Disjoint pairs prepare and unprepare in two layers each.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.BellWord

open FixedGates

/-- Prepare a Bell pair on two clean physical wires. -/
def pairWord : List (Gate 2) := [.h 0, .cx 0 1]

private theorem pair_legal : reflectionLegal (pairWord.map denote) := by
  simp [pairWord, denote, reflectionLegal, reflectionGateLegal, hadamard_unitary]

/-- The actual two-gate pair prepares exactly the diagonal Bell
amplitudes. -/
theorem pair_correct (z : Reg 2) :
    run pairWord (Ket (fun _ => false)) z = bellEntry ((Real.sqrt 2 : ℂ)⁻¹) (z 0) (z 1) := by
  change ApplyGate (cnotGate 2 0 1)
    (ApplyGate (wireGate 2 0 Hadamard) (Ket (fun _ => false))) z = _
  rw [applyGate_wireGate_ket, reflectionApplyGate_add, reflectionApplyGate_smul,
    reflectionApplyGate_smul, applyGate_cnotGate_ket _ _ _ (by decide),
    applyGate_cnotGate_ket _ _ _ (by decide)]
  have hff : Function.update (Function.update (fun _ : Fin 2 => false) 0 false) 1
      ((Function.update (fun _ : Fin 2 => false) 0 false) 1 ^^
        (Function.update (fun _ : Fin 2 => false) 0 false) 0) = fun _ => false := by
    funext j
    fin_cases j <;> decide
  have htt : Function.update (Function.update (fun _ : Fin 2 => false) 0 true) 1
      ((Function.update (fun _ : Fin 2 => false) 0 true) 1 ^^
        (Function.update (fun _ : Fin 2 => false) 0 true) 0) = fun _ => true := by
    funext j
    fin_cases j <;> decide
  rw [hff, htt]
  have hf : z = (fun _ => false) ↔ z 0 = false ∧ z 1 = false := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  have ht : z = (fun _ => true) ↔ z 0 = true ∧ z 1 = true := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  simp only [Hadamard, Matrix.of_apply, Bool.and_false, Bool.false_eq_true, ite_false, mul_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, hf, ht, bellEntry]
  cases z 0 <;> cases z 1 <;> simp

/-- Register ordering pairs the corresponding wires of the two bases. -/
def pair (x y : Bool) : Reg 2 := ![x, y]

/-- Execute the disjoint Bell pairs. Their tensor product state
has the normalized Bell amplitude used in the walk composition. -/
theorem product_amplitude {w : ℕ} (x y : Reg w) :
    (∏ i : Fin w, run pairWord (Ket (fun _ => false)) (pair (x i) (y i))) =
      bellEntry (((Real.sqrt 2 : ℂ)⁻¹) ^ w) x y := by
  simp only [pair_correct, bellEntry, pair, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h : y = x
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The tensor of the emitted pairs has the exact amplitude used by
the scheduled success-block contraction. -/
theorem normalized_product {w : ℕ} (x y : Reg w) :
    (∏ i : Fin w, run pairWord (Ket (fun _ => false)) (pair (x i) (y i))) =
      bellEntry (normalizedBellAmp (Reg w)) x y := by
  rw [product_amplitude, normalizedBellAmp, inv_pow, ← Complex.ofReal_pow,
    Qatlib.Concepts.QftPreparation.LocalQFTImplementation.sqrt_two_pow]
  simp [Reg]

/-- The physical preparation and inverse each run two layers of
disjoint instructions and use exactly two gates per Bell pair. -/
theorem resources (w : ℕ) :
    let prep := CoarseBatch.wave w pairWord
    let unprep := CoarseBatch.wave w (adjoint pairWord)
    reflectionLegal (pairWord.map denote) ∧ reflectionLegal ((adjoint pairWord).map denote) ∧
      prep.length = 2 ∧ unprep.length = 2 ∧ (prep.map List.length).sum = 2 * w ∧
      (unprep.map List.length).sum = 2 * w ∧
      ∀ layer ∈ prep ++ unprep, (layer.map Prod.fst).Nodup := by
  refine ⟨pair_legal, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [adjoint_denote]
    exact reflectionAdjoint_legal _ pair_legal
  · simp [CoarseBatch.wave, pairWord, Nat.two_mul]
  · simp [CoarseBatch.wave, adjoint, pairWord, Nat.two_mul]
  · intro layer h
    exact (List.mem_append.mp h).elim
      (fun h' => (CoarseBatch.wave_disjoint _ _ _ h').1)
      (fun h' => (CoarseBatch.wave_disjoint _ _ _ h').1)

end QuantumAlgorithmResearch.QlsParallelDepth.BellWord
