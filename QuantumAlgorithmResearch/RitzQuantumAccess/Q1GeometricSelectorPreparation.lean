import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricSelectorSemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! The actual Hadamard and Boolean words prepare the coherent prefix bank.
No distribution, prepared state, or correct-predicate oracle is supplied. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

theorem data_coin_disjoint {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (i : Fin (B p d)) (j : Fin ((d+1)*b)) :
    dataWires p d b i ≠ coinEmbedding p d b j :=
  data_prefix_disjoint p d b i ⟨j.val, by have := j.isLt; dsimp only [K]; omega⟩

theorem extend_read {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L) :
    wireContextExtend e s (fun i => s (e i)) = s := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    exact (wire_context_extend a L e s).1 _ i
  · exact (wire_context_extend a L e s).2.1 _ j h

/-- The standalone coin embedding is exactly the clean input bank of the
actual Boolean-prefix program. -/
theorem coin_input {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) :
    wireContextExtend (coinEmbedding p d b) (ZeroStr (width p d b)) x =
      wireContextExtend (prefixWires p d b) (ZeroStr (width p d b))
        (booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x (ZeroStr (d+1+1))) := by
  funext k
  by_cases hp : ∃ j, prefixWires p d b j = k
  · obtain ⟨j, rfl⟩ := hp
    rw [(wire_context_extend _ _ (prefixWires p d b) _).1]
    by_cases hj : j.val < (d+1)*b
    · let i : Fin ((d+1)*b) := ⟨j.val, hj⟩
      have he : prefixWires p d b j = coinEmbedding p d b i := by
        apply Fin.ext
        rfl
      rw [he, (wire_context_extend _ _ (coinEmbedding p d b) _).1]
      simp only [booleanDAGInput, dif_pos hj]
      rfl
    · have hn : ¬ ∃ i, coinEmbedding p d b i = prefixWires p d b j := by
        rintro ⟨i, hi⟩
        have hval := congrArg Fin.val hi
        have hil := i.isLt
        dsimp only [coinEmbedding, coinWire, prefixWires, Function.Embedding.coeFn_mk] at hval
        omega
      rw [(wire_context_extend _ _ (coinEmbedding p d b) _).2.1 _ _ hn]
      simp only [booleanDAGInput, dif_neg hj, ZeroStr]
      split_ifs <;> rfl
  · have hc : ¬ ∃ i, coinEmbedding p d b i = k := by
      rintro ⟨i, hi⟩
      apply hp
      exact ⟨⟨i.val, by have := i.isLt; dsimp only [K]; omega⟩, hi⟩
    rw [(wire_context_extend _ _ (coinEmbedding p d b) _).2.1 _ _ hc,
      (wire_context_extend _ _ (prefixWires p d b) _).2.1 _ _ hp]

noncomputable def bankAddress {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) (y : Reg (d+1+1)) (u : Reg (B p d)) : Reg (width p d b) :=
  wireContextExtend (dataWires p d b)
    (wireContextExtend (prefixWires p d b) (ZeroStr (width p d b))
      (booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x y)) u

/-- Uniform preparation on actual coin wires with arbitrary raw old work. -/
theorem coin_basis_prepare {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (u : Reg (B p d)) :
    Run 1 (reflectionCompile (coinSteps p d b))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b) (ZeroStr (width p d b)) u)) =
      ((Real.sqrt 2 : ℂ)⁻¹)^((d+1)*b) •
        ∑ x : Reg ((d+1)*b), Qatlib.Foundations.PureStateMath.Ket (bankAddress p d b x (ZeroStr (d+1+1)) u) := by
  let s := wireContextExtend (dataWires p d b) (ZeroStr (width p d b)) u
  have hz : (fun i => s (coinEmbedding p d b i)) = ZeroStr ((d+1)*b) := by
    funext i
    apply (wire_context_extend _ _ (dataWires p d b) _).2.1
    rintro ⟨j, hj⟩
    exact data_coin_disjoint p d b j i hj
  have h := coin_prepare p d b s
  rw [← hz, extend_read] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg Qatlib.Foundations.PureStateMath.Ket
  change wireContextExtend (coinEmbedding p d b)
    (wireContextExtend (dataWires p d b) (ZeroStr (width p d b)) u) x = _
  rw [contexts_commute _ _ (fun i j => (data_coin_disjoint p d b j i).symm), coin_input]
  rfl

noncomputable def prepare {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :=
  coinSteps p d b ++ prefixSteps p d b

/-- The emitted prefix producer, applied to the emitted uniform state,
returns the conjunctions of the ORIGINAL coherent coin blocks. -/
theorem prepare_basis {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (u : Reg (B p d)) :
    Run 1 (reflectionCompile (prepare p d b))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b) (ZeroStr (width p d b)) u)) =
      ((Real.sqrt 2 : ℂ)⁻¹)^((d+1)*b) •
        ∑ x : Reg ((d+1)*b), Qatlib.Foundations.PureStateMath.Ket (bankAddress p d b x
          (fun j => GeometricCoinPrefix.prefix (d+1) b x j.val) u) := by
  rw [prepare, reflectionCompile_append, run_append, coin_basis_prepare,
    run_reflectionCompile_smul, run_reflectionCompile_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h := prefix_raw_action p d b (ZeroStr (width p d b)) (Qatlib.Foundations.PureStateMath.Ket u) x (ZeroStr (d+1+1))
  simpa only [wire_context_ket, ZeroStr, Bool.false_xor, bankAddress] using h

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
