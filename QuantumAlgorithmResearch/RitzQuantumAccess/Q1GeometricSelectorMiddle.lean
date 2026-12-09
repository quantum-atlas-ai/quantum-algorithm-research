import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricSelectorPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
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

/-! Actual selected history execution and the independently retained omitted
branch. The control bits below are the outputs of the proved coin producer. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def preparedBackground {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) : Reg (width p d b) :=
  wireContextExtend (prefixWires p d b) (ZeroStr (width p d b))
    (booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x
      (fun j => GeometricCoinPrefix.prefix (d+1) b x j.val))

theorem output_background {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) (j : Fin (d+1+1)) :
    preparedBackground p d b x (outputWire p d b j) =
      GeometricCoinPrefix.prefix (d+1) b x j.val := by
  unfold preparedBackground outputWire
  rw [(wire_context_extend _ _ (prefixWires p d b) _).1]
  simp only [booleanDAGInput]
  rw [dif_neg (by omega), dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem reject_outside_data {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    ¬ ∃ i, dataWires p d b i = rejectWire p d b := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  have hb := i.isLt
  dsimp only [dataWires, rejectWire, Function.Embedding.coeFn_mk, Fin.val_last] at hv
  omega

theorem reject_background {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) : preparedBackground p d b x (rejectWire p d b) = false := by
  apply (wire_context_extend _ _ (prefixWires p d b) _).2.1
  rintro ⟨j, hj⟩
  have hv := congrArg Fin.val hj
  have hk := j.isLt
  dsimp only [prefixWires, rejectWire, Function.Embedding.coeFn_mk, Fin.val_last] at hv
  omega

theorem omitted_outside_data {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    ¬ ∃ i, dataWires p d b i = omittedWire p d b := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  have hb := i.isLt
  dsimp only [dataWires, omittedWire, outputWire, prefixWires,
    Function.Embedding.coeFn_mk, Fin.val_last] at hv
  omega

private theorem extend_update_outside {a L : ℕ} (e : Fin a ↪ Fin L)
    (s : Reg L) (x : Reg a) (j : Fin L) (hj : ¬ ∃ i, e i = j) (v : Bool) :
    Function.update (wireContextExtend e s x) j v =
      wireContextExtend e (Function.update s j v) x := by
  funext k
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    have hn : e i ≠ j := fun h => hj ⟨i, h⟩
    rw [Function.update_of_ne hn, (wire_context_extend _ _ e s).1,
      (wire_context_extend _ _ e _).1]
  · rw [(wire_context_extend _ _ e _).2.1 _ _ hk]
    by_cases hkj : k = j
    · subst k
      simp only [Function.update_self]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hkj,
        (wire_context_extend _ _ e s).2.1 _ _ hk]

/-- The omitted bit is copied into a distinct retained rejection wire. It
does not get erased by the later inverse preparation. -/
theorem kill_action {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (B p d))) :
    Run 1 (reflectionCompile (killSteps p d b))
      (wireContextEmbed (dataWires p d b) (preparedBackground p d b x) ψ) =
      wireContextEmbed (dataWires p d b)
        (Function.update (preparedBackground p d b x) (rejectWire p d b)
          (GeometricCoinPrefix.prefix (d+1) b x (d+1))) ψ := by
  have hb (u : Reg (B p d)) :
      Run 1 (reflectionCompile (killSteps p d b))
        (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b) (preparedBackground p d b x) u)) =
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b)
          (Function.update (preparedBackground p d b x) (rejectWire p d b)
            (GeometricCoinPrefix.prefix (d+1) b x (d+1))) u) := by
    rw [run_reflectionCompile]
    simp only [killSteps, reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul]
    rw [applyGate_cnotGate_ket _ _ _ (omitted_ne_reject p d b)]
    rw [(wire_context_extend _ _ (dataWires p d b) _).2.1 _ _ (reject_outside_data p d b),
      (wire_context_extend _ _ (dataWires p d b) _).2.1 _ _ (omitted_outside_data p d b),
      reject_background, omittedWire, output_background, Fin.val_last, Bool.false_xor,
      extend_update_outside _ _ _ _ (reject_outside_data p d b)]
  simp only [wireContextEmbed, run_reflectionCompile_sum, run_reflectionCompile_smul]
  exact Finset.sum_congr rfl (fun u _ => congrArg (fun t => ψ u • t) (hb u))

noncomputable def middle {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (d b : ℕ) :=
  historySteps p gs d b ++ killSteps p d b

def selectedRounds {W : ℕ} (_p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) : List (Fin d) :=
  (List.finRange d).filter (fun j => GeometricCoinPrefix.prefix (d+1) b x (j.val+1))

theorem selectedRounds_nodup {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (x : Reg ((d+1)*b)) : (selectedRounds p d b x).Nodup :=
  (List.nodup_finRange d).filter _

/-- Both the branch-dependent raw word and its omission flag are consequences
of the actual physical list, for arbitrary old work and history amplitudes. -/
theorem middle_action {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (d b : ℕ)
    (x : Reg ((d+1)*b)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (B p d))) :
    Run 1 (reflectionCompile (middle p gs d b))
      (wireContextEmbed (dataWires p d b) (preparedBackground p d b x) ψ) =
      wireContextEmbed (dataWires p d b)
        (Function.update (preparedBackground p d b x) (rejectWire p d b)
          (GeometricCoinPrefix.prefix (d+1) b x (d+1)))
        (Run 1 (reflectionCompile (PaidFilterPower.wordFor p gs (selectedRounds p d b x))) ψ) := by
  have hs : ControlledHistorySelection.selected (controlWire p b)
      (preparedBackground p d b x) (List.finRange d) = selectedRounds p d b x := by
    unfold ControlledHistorySelection.selected selectedRounds
    congr 1
    funext j
    exact output_background p d b x ⟨j.val+1, by have := j.isLt; omega⟩
  rw [middle, reflectionCompile_append, run_append]
  have hh := ControlledHistorySelection.action p gs hgs (dataWires p d b)
    (controlWire p b) (controls_outside p b) (preparedBackground p d b x) (List.finRange d) ψ
  change Run 1 (reflectionCompile (historySteps p gs d b)) _ = _ at hh
  rw [hh, hs, kill_action]

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
