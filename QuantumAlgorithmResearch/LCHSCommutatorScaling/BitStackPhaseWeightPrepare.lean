import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseWeightPrepareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficient
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackWeightPrepare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCoefficientWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual paid phase/table/weight-data composition. Framed vectors below are
only proof embeddings for the real instruction-by-instruction simulation. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

attribute [local instance] phaseWeightPrepareStacks_neZero

private theorem frame_left (v : Fin 43 → List Bool) (f : Fin 90 → List Bool) :
    framedTapes phaseWeightLeftPorts v f = ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,v 35,v 36,v 37,v 38,v 39,v 40,v 41,v 42,f 43,f 44,f 45,f 46,f 47,f 48,f 49,f 50,f 51,f 52,f 53,f 54,f 55,f 56,f 57,f 58,f 59,f 60,f 61,f 62,f 63,f 64,f 65,f 66,f 67,f 68,f 69,f 70,f 71,f 72,f 73,f 74,f 75,f 76,f 77,f 78,f 79,f 80,f 81,f 82,f 83,f 84,f 85,f 86,f 87,f 88,f 89] := by
  funext i; fin_cases i
  · exact framed_at phaseWeightLeftPorts v f 0
  · exact framed_at phaseWeightLeftPorts v f 1
  · exact framed_at phaseWeightLeftPorts v f 2
  · exact framed_at phaseWeightLeftPorts v f 3
  · exact framed_at phaseWeightLeftPorts v f 4
  · exact framed_at phaseWeightLeftPorts v f 5
  · exact framed_at phaseWeightLeftPorts v f 6
  · exact framed_at phaseWeightLeftPorts v f 7
  · exact framed_at phaseWeightLeftPorts v f 8
  · exact framed_at phaseWeightLeftPorts v f 9
  · exact framed_at phaseWeightLeftPorts v f 10
  · exact framed_at phaseWeightLeftPorts v f 11
  · exact framed_at phaseWeightLeftPorts v f 12
  · exact framed_at phaseWeightLeftPorts v f 13
  · exact framed_at phaseWeightLeftPorts v f 14
  · exact framed_at phaseWeightLeftPorts v f 15
  · exact framed_at phaseWeightLeftPorts v f 16
  · exact framed_at phaseWeightLeftPorts v f 17
  · exact framed_at phaseWeightLeftPorts v f 18
  · exact framed_at phaseWeightLeftPorts v f 19
  · exact framed_at phaseWeightLeftPorts v f 20
  · exact framed_at phaseWeightLeftPorts v f 21
  · exact framed_at phaseWeightLeftPorts v f 22
  · exact framed_at phaseWeightLeftPorts v f 23
  · exact framed_at phaseWeightLeftPorts v f 24
  · exact framed_at phaseWeightLeftPorts v f 25
  · exact framed_at phaseWeightLeftPorts v f 26
  · exact framed_at phaseWeightLeftPorts v f 27
  · exact framed_at phaseWeightLeftPorts v f 28
  · exact framed_at phaseWeightLeftPorts v f 29
  · exact framed_at phaseWeightLeftPorts v f 30
  · exact framed_at phaseWeightLeftPorts v f 31
  · exact framed_at phaseWeightLeftPorts v f 32
  · exact framed_at phaseWeightLeftPorts v f 33
  · exact framed_at phaseWeightLeftPorts v f 34
  · exact framed_at phaseWeightLeftPorts v f 35
  · exact framed_at phaseWeightLeftPorts v f 36
  · exact framed_at phaseWeightLeftPorts v f 37
  · exact framed_at phaseWeightLeftPorts v f 38
  · exact framed_at phaseWeightLeftPorts v f 39
  · exact framed_at phaseWeightLeftPorts v f 40
  · exact framed_at phaseWeightLeftPorts v f 41
  · exact framed_at phaseWeightLeftPorts v f 42
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=43 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=44 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=45 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=46 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=47 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=48 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=49 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=50 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=51 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=52 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=53 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=54 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=55 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=56 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=57 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=58 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=59 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=60 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=61 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=62 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=63 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=64 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=65 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=66 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=67 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=68 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=69 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=70 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=71 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=72 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=73 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=74 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=75 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=76 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=77 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=78 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=79 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=80 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=81 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=82 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=83 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=84 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=85 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=86 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=87 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=88 at hv
    omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    change i.val=89 at hv
    omega


private theorem right_val (i : Fin 50) :
    (phaseWeightRightPorts i).val = if i.val<3 then 17+i.val else i.val+40 := by
  fin_cases i <;> rfl

private theorem frame_right (v : Fin 50 → List Bool) (f : Fin 90 → List Bool) :
    framedTapes phaseWeightRightPorts v f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,v 0,v 1,v 2,f 20,f 21,f 22,f 23,f 24,f 25,f 26,f 27,f 28,f 29,f 30,f 31,f 32,f 33,f 34,f 35,f 36,f 37,f 38,f 39,f 40,f 41,f 42,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,v 35,v 36,v 37,v 38,v 39,v 40,v 41,v 42,v 43,v 44,v 45,v 46,v 47,v 48,v 49] := by
  funext i; fin_cases i
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · exact framed_at phaseWeightRightPorts v f 0
  · exact framed_at phaseWeightRightPorts v f 1
  · exact framed_at phaseWeightRightPorts v f 2
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · apply framed_off
    rintro ⟨i,hi⟩
    have hv := congrArg (fun x : Fin 90 => x.val) hi
    dsimp (config := {proj := false}) only at hv
    rw [right_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  · exact framed_at phaseWeightRightPorts v f 3
  · exact framed_at phaseWeightRightPorts v f 4
  · exact framed_at phaseWeightRightPorts v f 5
  · exact framed_at phaseWeightRightPorts v f 6
  · exact framed_at phaseWeightRightPorts v f 7
  · exact framed_at phaseWeightRightPorts v f 8
  · exact framed_at phaseWeightRightPorts v f 9
  · exact framed_at phaseWeightRightPorts v f 10
  · exact framed_at phaseWeightRightPorts v f 11
  · exact framed_at phaseWeightRightPorts v f 12
  · exact framed_at phaseWeightRightPorts v f 13
  · exact framed_at phaseWeightRightPorts v f 14
  · exact framed_at phaseWeightRightPorts v f 15
  · exact framed_at phaseWeightRightPorts v f 16
  · exact framed_at phaseWeightRightPorts v f 17
  · exact framed_at phaseWeightRightPorts v f 18
  · exact framed_at phaseWeightRightPorts v f 19
  · exact framed_at phaseWeightRightPorts v f 20
  · exact framed_at phaseWeightRightPorts v f 21
  · exact framed_at phaseWeightRightPorts v f 22
  · exact framed_at phaseWeightRightPorts v f 23
  · exact framed_at phaseWeightRightPorts v f 24
  · exact framed_at phaseWeightRightPorts v f 25
  · exact framed_at phaseWeightRightPorts v f 26
  · exact framed_at phaseWeightRightPorts v f 27
  · exact framed_at phaseWeightRightPorts v f 28
  · exact framed_at phaseWeightRightPorts v f 29
  · exact framed_at phaseWeightRightPorts v f 30
  · exact framed_at phaseWeightRightPorts v f 31
  · exact framed_at phaseWeightRightPorts v f 32
  · exact framed_at phaseWeightRightPorts v f 33
  · exact framed_at phaseWeightRightPorts v f 34
  · exact framed_at phaseWeightRightPorts v f 35
  · exact framed_at phaseWeightRightPorts v f 36
  · exact framed_at phaseWeightRightPorts v f 37
  · exact framed_at phaseWeightRightPorts v f 38
  · exact framed_at phaseWeightRightPorts v f 39
  · exact framed_at phaseWeightRightPorts v f 40
  · exact framed_at phaseWeightRightPorts v f 41
  · exact framed_at phaseWeightRightPorts v f 42
  · exact framed_at phaseWeightRightPorts v f 43
  · exact framed_at phaseWeightRightPorts v f 44
  · exact framed_at phaseWeightRightPorts v f 45
  · exact framed_at phaseWeightRightPorts v f 46
  · exact framed_at phaseWeightRightPorts v f 47
  · exact framed_at phaseWeightRightPorts v f 48
  · exact framed_at phaseWeightRightPorts v f 49


private theorem left_input (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    (⟨0,fun i => phaseWeightInputFrame nn ns ds ps ss qs fn fs (phaseWeightLeftPorts i)⟩ :
      BitStackConfig 4560 43) = binaryPhaseCoefficientInput nn ns ds ps ss fn fs := by
  congr 1
  funext i
  change (if h : i.val<43 then (binaryPhaseCoefficientInput nn ns ds ps ss fn fs).tapes ⟨i.val,h⟩
    else if i.val=43 then qs else []) = _
  rw [dif_pos i.isLt]
  rfl

private theorem outside_left (v : Fin 43 → List Bool) (f : Fin 90 → List Bool)
    (j : Fin 90) (hj : 43 ≤ j.val) : framedTapes phaseWeightLeftPorts v f j = f j := by
  apply framed_off
  rintro ⟨i,hi⟩
  have hv := congrArg (fun x : Fin 90 => x.val) hi
  change i.val=j.val at hv
  omega

private theorem outside_right (v : Fin 50 → List Bool) (f : Fin 90 → List Bool)
    (j : Fin 90) (hj : j.val<43) (h17 : j.val≠17) (h18 : j.val≠18) (h19 : j.val≠19) :
    framedTapes phaseWeightRightPorts v f j = f j := by
  apply framed_off
  rintro ⟨i,hi⟩
  have hv := congrArg (fun x : Fin 90 => x.val) hi
  rw [right_val] at hv
  split_ifs at hv <;> omega

private theorem right_input_abstract (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (z : IntegerHornerRecord) (y : ℤ × ℤ) (c : ℤ × ℤ × ℤ) :
    (⟨0,fun i => (framedTapes phaseWeightLeftPorts
      (binaryPhaseCoefficientOutput nn ns ds ps ss fn fs z y c).tapes
      (phaseWeightInputFrame nn ns ds ps ss qs fn fs)) (phaseWeightRightPorts i)⟩ : BitStackConfig 2897 50) =
    binaryWeightPrepareInput (fun i => decide ((![c.1,c.2.1,c.2.2] : Fin 3 → ℤ) i<0))
      (fun i => ((![c.1,c.2.1,c.2.2] : Fin 3 → ℤ) i).natAbs.bits) qs := by
  apply congrArg (fun ts : Fin 50 → List Bool => (⟨0,ts⟩ : BitStackConfig 2897 50))
  funext i; fin_cases i
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightLeftPorts 17) = _
    rewrite [framed_at]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightLeftPorts 18) = _
    rewrite [framed_at]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightLeftPorts 19) = _
    rewrite [framed_at]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 3) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 4) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 5) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 6) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 7) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 8) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 9) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 10) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 11) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 12) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 13) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 14) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 15) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 16) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 17) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 18) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 19) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 20) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 21) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 22) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 23) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 24) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 25) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 26) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 27) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 28) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 29) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 30) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 31) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 32) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 33) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 34) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 35) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 36) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 37) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 38) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 39) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 40) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 41) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 42) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 43) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 44) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 45) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 46) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 47) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 48) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes phaseWeightLeftPorts _ _ (phaseWeightRightPorts 49) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl


private theorem right_input (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    (⟨0,fun i => phaseWeightMiddleFrame nn ns ds ps ss qs fn fs (phaseWeightRightPorts i)⟩ :
      BitStackConfig 2897 50) = binaryWeightPrepareInput (phaseWeightSigns nn ns ds ps ss fn fs)
        (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs := by
  unfold phaseWeightSigns phaseWeightMagnitudes phaseWeightCoefficients
  dsimp (config := {proj := false}) only [phaseWeightMiddleFrame,phaseWeightPhaseOutput]
  with_reducible exact (right_input_abstract nn ns ds ps ss qs fn fs
    (rawPhaseRecord nn ns ds ps ss) (rawPhaseValue nn ns ds ps ss)
    (phaseCoefficientTable (rawPhaseValue nn ns ds ps ss) fn fs))

private theorem output_phase_abstract (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (z : IntegerHornerRecord) (y : ℤ × ℤ) (c : ℤ × ℤ × ℤ) :
    phaseWeightPhaseView (⟨7456,Fin.snoc (framedTapes phaseWeightRightPorts
      (binaryWeightPrepareOutput (fun i => decide ((![c.1,c.2.1,c.2.2] : Fin 3 → ℤ) i<0))
        (fun i => ((![c.1,c.2.1,c.2.2] : Fin 3 → ℤ) i).natAbs.bits) qs).tapes
      (framedTapes phaseWeightLeftPorts (binaryPhaseCoefficientOutput nn ns ds ps ss fn fs z y c).tapes
        (phaseWeightInputFrame nn ns ds ps ss qs fn fs))) []⟩ : BitStackConfig 7457 91) =
      binaryPhaseCoefficientOutput nn ns ds ps ss fn fs z y c := by
  unfold phaseWeightPhaseView
  apply congrArg (fun ts : Fin 43 → List Bool => (⟨4559,ts⟩ : BitStackConfig 4560 43))
  funext i; fin_cases i
  all_goals simp only [Fin.snoc_castSucc]
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 0
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 1
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 2
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 3
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 4
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 5
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 6
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 7
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 8
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 9
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 10
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 11
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 12
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 13
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 14
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 15
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 16
  · change framedTapes phaseWeightRightPorts _ _ (phaseWeightRightPorts 0) = _
    rewrite [framed_at]
    rfl
  · change framedTapes phaseWeightRightPorts _ _ (phaseWeightRightPorts 1) = _
    rewrite [framed_at]
    rfl
  · change framedTapes phaseWeightRightPorts _ _ (phaseWeightRightPorts 2) = _
    rewrite [framed_at]
    rfl
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 20
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 21
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 22
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 23
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 24
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 25
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 26
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 27
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 28
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 29
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 30
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 31
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 32
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 33
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 34
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 35
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 36
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 37
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 38
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 39
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 40
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 41
  · rewrite [outside_right _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact framed_at phaseWeightLeftPorts _ _ 42


private theorem output_phase_view (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    phaseWeightPhaseView (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs) =
      phaseWeightPhaseOutput nn ns ds ps ss fn fs := by
  unfold binaryPhaseWeightPrepareOutput phaseWeightPrepareOutput phaseWeightSigns phaseWeightMagnitudes phaseWeightCoefficients
  dsimp (config := {proj := false}) only [phaseWeightMiddleFrame,phaseWeightPhaseOutput]
  with_reducible exact (output_phase_abstract nn ns ds ps ss qs fn fs
    (rawPhaseRecord nn ns ds ps ss) (rawPhaseValue nn ns ds ps ss)
    (phaseCoefficientTable (rawPhaseValue nn ns ds ps ss) fn fs))

private theorem output_prepare_view (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    phaseWeightPrepareView (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs) =
      phaseWeightPrepareOutput nn ns ds ps ss qs fn fs := by
  unfold phaseWeightPrepareView binaryPhaseWeightPrepareOutput
  simp only [Fin.snoc_castSucc,framed_at]
  rfl

private theorem staged (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0 < binaryLSBValue ds) :
    let fuel := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
    let input := binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs
    let final := binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs
    bitStackRun binaryPhaseWeightPrepareProgram fuel input = final ∧
    binaryPhaseWeightPrepareProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseWeightPrepareProgram (fuel+extra) input = final) ∧
    (∀ j, (bitStackRun binaryPhaseWeightPrepareProgram j input).tapes 90 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPhaseWeightPrepareProgram j input) ≤
      bitStackStoredBits input+j) := by
  let f := phaseWeightInputFrame nn ns ds ps ss qs fn fs
  let m := binaryPhaseCoefficientBudget nn ns ds ps ss fs
  let n := binaryWeightPrepareBudget (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs
  let xL : BitStackConfig 4560 43 := ⟨0,fun i => f (phaseWeightLeftPorts i)⟩
  have hLI : xL = binaryPhaseCoefficientInput nn ns ds ps ss fn fs := left_input nn ns ds ps ss qs fn fs
  have hLF := phase_coefficient_machine_execution
  unfold BinaryPhaseCoefficientContract at hLF
  have hl := hLF nn ns ds ps ss fn fs hD
  dsimp (config := {proj := false}) only at hl
  have hRF := binary_weight_prepare_execution
  unfold BinaryWeightPrepareContract at hRF
  have hq := hRF (phaseWeightSigns nn ns ds ps ss fn fs) (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs
  dsimp (config := {proj := false}) only at hq
  have hL : bitStackRun binaryPhaseCoefficientProgram m xL = phaseWeightPhaseOutput nn ns ds ps ss fn fs := by
    rw [hLI]
    dsimp (config := {proj := false}) only [m,phaseWeightPhaseOutput]
    with_reducible exact hl.1
  let mid := framedTapes phaseWeightLeftPorts (bitStackRun binaryPhaseCoefficientProgram m xL).tapes f
  have hM : mid = phaseWeightMiddleFrame nn ns ds ps ss qs fn fs := by
    dsimp only [mid]
    rw [hL]
    rfl
  let xR : BitStackConfig 2897 50 := ⟨0,fun i => mid (phaseWeightRightPorts i)⟩
  have hRI : xR = binaryWeightPrepareInput (phaseWeightSigns nn ns ds ps ss fn fs)
      (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs := by
    dsimp only [xR]
    rw [hM]
    exact right_input nn ns ds ps ss qs fn fs
  have hR : bitStackRun binaryWeightPrepareProgram n xR = phaseWeightPrepareOutput nn ns ds ps ss qs fn fs := by
    rw [hRI]
    dsimp (config := {proj := false}) only [n,phaseWeightPrepareOutput]
    with_reducible exact hq.1
  have hs := sequential_execution 4560 2897 43 50 90 binaryPhaseCoefficientProgram binaryWeightPrepareProgram
    phaseWeightLeftPorts phaseWeightRightPorts 0 0 f m n
    (by change binaryPhaseCoefficientProgram (bitStackRun binaryPhaseCoefficientProgram m xL).pc = .halt
        rw [hLI]
        with_reducible exact hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by change binaryWeightPrepareProgram (bitStackRun binaryWeightPrepareProgram n xR).pc = .halt
        rw [hRI]
        with_reducible exact hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  dsimp only at hs
  let final : BitStackConfig 7457 91 :=
    ⟨Fin.natAdd 4560 (bitStackRun binaryWeightPrepareProgram n xR).pc,
      Fin.snoc (framedTapes phaseWeightRightPorts (bitStackRun binaryWeightPrepareProgram n xR).tapes mid) []⟩
  have hf : final = binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs := by
    dsimp only [final]
    rw [hR,hM]
    rfl
  have hp : seqProgram binaryPhaseCoefficientProgram binaryWeightPrepareProgram phaseWeightLeftPorts
    phaseWeightRightPorts 0 = binaryPhaseWeightPrepareProgram := rfl
  have hi : seqInput (q:=2897) 0 f = binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs := rfl
  rw [hp,hi] at hs
  have hlast : Fin.last 90 = (90 : Fin 91) := rfl
  rw [hlast] at hs
  with_reducible
    change bitStackRun binaryPhaseWeightPrepareProgram (m+1+n) (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) = final ∧
      binaryPhaseWeightPrepareProgram final.pc = .halt ∧
      (∀ extra, bitStackRun binaryPhaseWeightPrepareProgram (m+1+n+extra)
        (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) = final) ∧
      (∀ j, (bitStackRun binaryPhaseWeightPrepareProgram j
        (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)).tapes 90 = []) ∧
      (∀ j, j ≤ m+1+n → bitStackStoredBits (bitStackRun binaryPhaseWeightPrepareProgram j
        (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)) ≤
        bitStackStoredBits (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)+j) at hs
  rw [hf] at hs
  dsimp (config := {proj := false}) only [binaryPhaseWeightPrepareBudget]
  with_reducible exact hs

private theorem initial_size (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    bitStackStoredBits (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) =
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7 := by
  let input := binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs
  change bitStackStoredBits input = _
  have hpoint : ∀ i : Fin 91, (input.tapes i).length =
        (if i=0 then ns.length+1 else 0) +
        (if i=1 then ds.length else 0) +
        (if i=2 then ps.length else 0) +
        (if i=3 then ss.length else 0) +
        (if i=36 then (fs 0).length+1 else 0) +
        (if i=37 then (fs 1).length+1 else 0) +
        (if i=38 then (fs 2).length+1 else 0) +
        (if i=39 then (fs 3).length+1 else 0) +
        (if i=40 then (fs 4).length+1 else 0) +
        (if i=41 then (fs 5).length+1 else 0) +
        (if i=43 then qs.length else 0) := by
    intro i
    fin_cases i <;> simp [input,binaryPhaseWeightPrepareInput,seqInput,phaseWeightInputFrame,
      binaryPhaseCoefficientInput,seqInput,phaseCoefficientInputFrame,Fin.snoc]
  unfold bitStackStoredBits
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib,phaseCoefficientFieldWidth,Fin.sum_univ_succ]
  omega

private theorem output_clear (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (i : Fin 91)
    (hi : i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨ (20 ≤ i.val ∧ i.val<36) ∨
      i.val=42 ∨ 71 ≤ i.val) : (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes i = [] := by
  fin_cases i
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 5)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 8)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 12)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 13)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 14)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 15)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 16)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 20)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 21)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 22)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 23)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 24)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 25)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 26)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 27)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 28)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 29)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 30)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 31)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 32)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 33)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 34)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 35)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 4560 43 => a.tapes 42)
      (output_phase_view nn ns ds ps ss qs fn fs)).trans rfl
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · dsimp only at hi; omega
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 31)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 32)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 33)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 34)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 35)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 36)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 37)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 38)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 39)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 40)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 41)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 42)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 43)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 44)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 45)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 46)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 47)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 48)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · exact (congrArg (fun a : BitStackConfig 2897 50 => a.tapes 49)
      (output_prepare_view nn ns ds ps ss qs fn fs)).trans rfl
  · rfl

/-- Entire combined run and both complete subprogram output views. -/
theorem binary_phase_weight_prepare_execution : BinaryPhaseWeightPrepareContract := by
  intro nn ns ds ps ss qs fn fs hD
  have hs := staged nn ns ds ps ss qs fn fs hD
  have hQ := binary_weight_prepare_execution
  unfold BinaryWeightPrepareContract at hQ
  have hq := hQ (phaseWeightSigns nn ns ds ps ss fn fs) (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs
  dsimp (config := {proj := false}) only at hq
  have hA := hq.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hq.1] at hA hB
  with_reducible refine ⟨hs.1,?_,?_,?_,?_,?_,?_,?_,hs.2.2.1,hs.2.2.2.1,?_⟩
  · rw [hs.1]; exact output_phase_view nn ns ds ps ss qs fn fs
  · rw [hs.1]; exact output_prepare_view nn ns ds ps ss qs fn fs
  · rw [hs.1]
    unfold binaryPhaseWeightPrepareOutput
    rw [frame_right]
    rfl
  · rw [hs.1,output_prepare_view]
    exact hA
  · rw [hs.1,output_prepare_view]
    exact hB
  · rw [hs.1]
    exact output_clear nn ns ds ps ss qs fn fs
  · rw [hs.1]; exact hs.2.1
  · intro j hj
    have h := hs.2.2.2.2 j hj
    rw [initial_size] at h
    exact h.trans (Nat.add_le_add_left hj _)

private theorem decode (N : ℤ) : binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N<0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

private theorem output_data (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    let C := phaseWeightCoefficients nn ns ds ps ss fn fs
    let w := rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareOutput nn ns ds ps ss qs fn fs) j
      cs = rationalPayoffCS (rationalWeightRatio w j) (binaryLSBValue qs) ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w (binaryLSBValue qs) j := by
  have hQ := binary_weight_prepare_execution
  unfold BinaryWeightPrepareContract at hQ
  have hq := hQ (phaseWeightSigns nn ns ds ps ss fn fs) (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs
  dsimp (config := {proj := false}) only at hq
  have hD := weight_prepare_machine_data
  unfold WeightPrepareRawConsumer at hD
  have hd := hD (phaseWeightSigns nn ns ds ps ss fn fs) (phaseWeightMagnitudes nn ns ds ps ss fn fs) qs
  dsimp (config := {proj := false}) only at hd
  rw [hq.1] at hd
  have hw : rationalRescaledWeights
      (binarySignedValue (phaseWeightSigns nn ns ds ps ss fn fs 0) (phaseWeightMagnitudes nn ns ds ps ss fn fs 0) : ℚ)
      (binarySignedValue (phaseWeightSigns nn ns ds ps ss fn fs 1) (phaseWeightMagnitudes nn ns ds ps ss fn fs 1) : ℚ)
      (binarySignedValue (phaseWeightSigns nn ns ds ps ss fn fs 2) (phaseWeightMagnitudes nn ns ds ps ss fn fs 2) : ℚ) =
      rationalRescaledWeights (phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ)
        (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ) (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ) := by
    simp only [phaseWeightSigns,phaseWeightMagnitudes,decode]
  rw [hw] at hd
  dsimp (config := {proj := false}) only [phaseWeightPrepareOutput]
  with_reducible exact hd

/-- Native gate data read from this same phase/table/weight program. -/
theorem phase_weight_prepare_machine_data : PhaseWeightPrepareDataConsumer := by
  intro nn ns ds ps ss qs fn fs hD
  have hR := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hR
  have hr := hR nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hr ⊢
  rw [hr.2.2.1]
  exact output_data nn ns ds ps ss qs fn fs

private theorem raw_size (nn : Bool) (xs : List Bool) :
    (binarySignedValue nn xs).natAbs.size ≤ xs.length := by
  have hh : (binarySignedValue nn xs).natAbs = binaryLSBValue xs := by
    cases nn <;> simp [binarySignedValue]
  rw [hh]
  exact Nat.size_le.mpr (binary_lsb_value_lt_pow_length xs)

private theorem mul_size (x y : ℤ) : (x*y).natAbs.size ≤ x.natAbs.size+y.natAbs.size := by
  have h := binary_signed_product_width (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits
  simpa only [decode,Nat.size_eq_bits_len] using h

private theorem mul4_size (a b c d : ℤ) :
    (a*b*c*d).natAbs.size ≤ a.natAbs.size+b.natAbs.size+c.natAbs.size+d.natAbs.size := by
  have h1 := mul_size a b
  have h2 := mul_size (a*b) c
  have h3 := mul_size (a*b*c) d
  omega

private theorem table_width (y : ℤ × ℤ) (p : ℕ) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool)
    (hY : y.1.natAbs.size ≤ p+2 ∧ y.2.natAbs.size ≤ p+2) :
    let c := phaseCoefficientTable y fn fs
    c.1.natAbs.size+c.2.1.natAbs.size+c.2.2.natAbs.size ≤ 3*(p+phaseCoefficientFieldWidth fs+2) := by
  let v := fun i => binarySignedValue (fn i) (fs i)
  have h0 := raw_size (fn 0) (fs 0)
  have h1 := raw_size (fn 1) (fs 1)
  have h2 := raw_size (fn 2) (fs 2)
  have h3 := raw_size (fn 3) (fs 3)
  have h4 := raw_size (fn 4) (fs 4)
  have h5 := raw_size (fn 5) (fs 5)
  have hc := mul4_size y.1 (v 1) (v 3) (v 4)
  have hh := mul4_size (v 2) y.2 (v 1) (v 5)
  have hd := mul4_size (v 0) y.2 (v 3) (v 5)
  dsimp only [v] at hc hh hd
  dsimp only [phaseCoefficientTable,integerCoefficientTuple]
  simp [phaseCoefficientFieldWidth,Fin.sum_univ_succ]
  omega

/-- Actual C widths and all costs are bounded by the original input sources. -/
theorem phase_weight_prepare_machine_source_cost : PhaseWeightPrepareSourceCostConsumer := by
  intro nn ns ds ps ss qs fn fs h hD hscale hp
  dsimp (config := {proj := false}) only
  let p := binaryLSBValue ps
  let s := binaryLSBValue ss
  let k := binaryLSBValue qs
  let L := phaseCoefficientFieldWidth fs
  let y := rawPhaseValue nn ns ds ps ss
  let v := phaseWeightMagnitudes nn ns ds ps ss fn fs
  have hprec : p=2*s+2+h := hp
  have hY : y.1.natAbs.size ≤ p+2 ∧ y.2.natAbs.size ≤ p+2 := by
    have hh := raw_phase_scheduled_prefix_width (binarySignedValue nn ns)
      (binaryLSBValue ds) s h s hD hscale le_rfl
    dsimp only at hh
    simpa only [y,rawPhaseValue,rawPhaseRecord,← hprec] using hh
  have hM : (v 0).length+(v 1).length+(v 2).length ≤ 3*(p+L+2) := by
    have hc := table_width y p fn fs hY
    simpa only [v,phaseWeightMagnitudes,phaseWeightCoefficients,Nat.size_eq_bits_len,
      Matrix.cons_val,y,L] using hc
  have hP := phase_coefficient_machine_source_cost
  unfold PhaseCoefficientSourceCostContract at hP
  have hpc := hP nn ns ds ps ss fn fs h hD hscale hp
  dsimp (config := {proj := false}) only at hpc
  have hq : binaryWeightPrepareBudget v qs ≤
      134217728*(k+1)*(3*(p+L+2)+qs.length+k+3)^2 := by
    have hw : (v 0).length+(v 1).length+(v 2).length+qs.length+k+3 ≤
        3*(p+L+2)+qs.length+k+3 := by omega
    have hsq : ((v 0).length+(v 1).length+(v 2).length+qs.length+k+3)^2 ≤
        (3*(p+L+2)+qs.length+k+3)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hw hw
    exact Nat.mul_le_mul_left (134217728*(k+1)) hsq
  refine ⟨hM,?_,?_⟩
  · change binaryPhaseCoefficientBudget nn ns ds ps ss fs+1+binaryWeightPrepareBudget v qs ≤ _
    exact Nat.add_le_add (Nat.add_le_add_right hpc.1 1) hq
  · have hB := binary_phase_weight_prepare_execution
    unfold BinaryPhaseWeightPrepareContract at hB
    have hb := hB nn ns ds ps ss qs fn fs hD
    dsimp (config := {proj := false}) only at hb
    rw [hb.2.1]
    have hC := phase_coefficient_machine_execution
    unfold BinaryPhaseCoefficientContract at hC
    have hc := hC nn ns ds ps ss fn fs hD
    dsimp (config := {proj := false}) only at hc
    have he := hpc.2
    rw [hc.1] at he
    dsimp (config := {proj := false}) only [phaseCoefficientReadPhase,phaseWeightPhaseOutput]
    with_reducible exact he

private theorem reference_table (nn : Bool) (ns ds ps ss : List Bool) (fn : Fin 6 → Bool)
    (fs : Fin 6 → List Bool) (z : IntegerHornerRecord) (y : ℤ × ℤ) (c : ℤ × ℤ × ℤ) :
    phaseCoefficientReadTable (binaryPhaseCoefficientOutput nn ns ds ps ss fn fs z y c) =
      ((c.1 : ℚ),(c.2.1 : ℚ),(c.2.2 : ℚ)) := by
  change ((binarySignedValue (decide (c.1<0)) c.1.natAbs.bits : ℚ),
    (binarySignedValue (decide (c.2.1<0)) c.2.1.natAbs.bits : ℚ),
    (binarySignedValue (decide (c.2.2<0)) c.2.2.natAbs.bits : ℚ)) = _
  rw [decode,decode,decode]

private theorem native_from_table (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    let run := bitStackRun binaryPhaseWeightPrepareProgram
      (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
      (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs)
    let c := phaseCoefficientReadTable (phaseWeightPhaseView run)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      rationalThreeLabelRotationData j cs.1 cs.2 =
        rationalThreeLabelGateData (rationalRescaledWeights c.1 c.2.1 c.2.2) (binaryLSBValue qs) j := by
  have hR := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hR
  have hr := hR nn ns ds ps ss qs fn fs hD
  have hD' := phase_weight_prepare_machine_data
  unfold PhaseWeightPrepareDataConsumer at hD'
  have hd := hD' nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hr hd ⊢
  generalize he : bitStackRun binaryPhaseWeightPrepareProgram
    (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
    (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs) = actual at hr hd ⊢
  have ht : phaseCoefficientReadTable (phaseWeightPhaseView actual) =
      ((phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ),
        (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ),
        (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ)) := by
    rw [hr.2.1]
    unfold phaseWeightPhaseOutput
    simpa only [phaseWeightCoefficients,Matrix.cons_val] using reference_table nn ns ds ps ss fn fs
      (rawPhaseRecord nn ns ds ps ss) (rawPhaseValue nn ns ds ps ss)
      (phaseCoefficientTable (rawPhaseValue nn ns ds ps ss) fn fs)
  rw [ht]
  intro j
  exact (hd j).2

private def canonical_run (N : ℤ) (D p s k : ℕ) (v : Fin 6 → ℤ) : BitStackConfig 7457 91 :=
  bitStackRun binaryPhaseWeightPrepareProgram
    (binaryPhaseWeightPrepareBudget (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits k.bits
      (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits))
    (binaryPhaseWeightPrepareInput (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits k.bits
      (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits))

private theorem canonical_phase_view (N : ℤ) (D p s k : ℕ) (v : Fin 6 → ℤ) (hD : 0<D) :
    phaseWeightPhaseView (canonical_run N D p s k v) = phaseCoefficientMachineRun N D p s v := by
  have hd : 0<binaryLSBValue D.bits := by simpa only [binary_lsb_value_bits] using hD
  have hB := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hB
  have hb := hB (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits k.bits
    (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits) hd
  have hP := phase_coefficient_machine_execution
  unfold BinaryPhaseCoefficientContract at hP
  have hp := hP (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits
    (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits) hd
  dsimp (config := {proj := false}) only at hb hp
  unfold canonical_run phaseCoefficientMachineRun
  dsimp (config := {proj := false}) only [phaseWeightPhaseOutput] at hb
  with_reducible exact hb.2.1.trans hp.1.symm

private theorem canonical_native (N : ℤ) (D p s k : ℕ) (v : Fin 6 → ℤ) (hD : 0<D) :
    let run := canonical_run N D p s k v
    let c := phaseCoefficientReadTable (phaseWeightPhaseView run)
    ∀ j : Fin 2, let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      rationalThreeLabelRotationData j cs.1 cs.2 =
        rationalThreeLabelGateData (rationalRescaledWeights c.1 c.2.1 c.2.2) k j := by
  unfold canonical_run
  have h := native_from_table (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits k.bits
    (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits)
    (by simpa only [binary_lsb_value_bits] using hD)
  dsimp (config := {proj := false}) only at h ⊢
  simpa only [binary_lsb_value_bits] using h

private theorem native_positive_scale (c h d u : ℚ) (hu : 0<u) (k : ℕ) (j : Fin 2) :
    rationalThreeLabelGateData (rationalRescaledWeights (u*c) (u*h) (u*d)) k j =
      rationalThreeLabelGateData (rationalRescaledWeights c h d) k j := by
  have hw : rationalRescaledWeights (u*c) (u*h) (u*d) =
      fun a => u*rationalRescaledWeights c h d a := by
    funext a
    cases a with
    | none => simp [rationalRescaledWeights,abs_mul,abs_of_pos hu]
    | some a => fin_cases a <;> simp [rationalRescaledWeights,abs_mul,abs_of_pos hu]
  have ht : rationalWeightTail (fun a => u*rationalRescaledWeights c h d a) j =
      u*rationalWeightTail (rationalRescaledWeights c h d) j := by
    simp [rationalWeightTail,mul_add,Finset.mul_sum,mul_ite]
  have hr : rationalWeightRatio (fun a => u*rationalRescaledWeights c h d a) j =
      rationalWeightRatio (rationalRescaledWeights c h d) j := by
    unfold rationalWeightRatio
    rw [ht,mul_div_mul_left _ _ hu.ne']
  rw [hw]
  simp only [rationalThreeLabelGateData,hr]

/-- Original schedule coefficients, with their automatic positive common scale. -/
theorem raw_lchs_phase_weight_prepare_data : RawLchsPhaseWeightPrepareConsumer := by
  intro A Ω T E Z ha haω
  dsimp (config := {proj := false}) only
  generalize hs : (computedRawSchedule A Ω T E Z).value = r
  let v := rawScheduleCoefficientFields A Ω r
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp (config := {proj := false}) only at hsem
  rw [hs] at hsem
  have hd : 0<r.phaseArgument.den := hsem.1 r.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hD : 0<r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hview := canonical_phase_view r.phaseArgument.num r.phaseArgument.den.natAbs
    r.phasePrecision r.phaseScale r.prepareBits v hD
  have hO := raw_lchs_phase_coefficient_word
  unfold RawLchsCoefficientWordContract at hO
  have ho := hO A Ω T E Z ha haω
  dsimp (config := {proj := false}) only at ho
  rw [hs] at ho
  let run := canonical_run r.phaseArgument.num r.phaseArgument.den.natAbs
    r.phasePrecision r.phaseScale r.prepareBits v
  change phaseCoefficientReadPhase r.phasePrecision (phaseWeightPhaseView run) =
      rationalGeneratedPhase A.value Ω.value T.value E.value ∧
    0<phaseCoefficientCommonScale r.phasePrecision v ∧
    phaseCoefficientReadTable (phaseWeightPhaseView run) =
      (phaseCoefficientCommonScale r.phasePrecision v*(rationalGeneratedCoefficients A.value Ω.value T.value E.value).1,
       phaseCoefficientCommonScale r.phasePrecision v*(rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1,
       phaseCoefficientCommonScale r.phasePrecision v*(rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2) ∧
    ∀ j : Fin 2, let cs := weightPrepareReadCS (phaseWeightPrepareView run) j
      rationalThreeLabelRotationData j cs.1 cs.2 =
      rationalThreeLabelGateData (rationalRescaledWeights
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2) r.prepareBits j
  refine ⟨?_,ho.2.1,?_,?_⟩
  · rw [hview]; exact ho.1
  · rw [hview]; exact ho.2.2.1
  · have hn := canonical_native r.phaseArgument.num r.phaseArgument.den.natAbs
      r.phasePrecision r.phaseScale r.prepareBits v hD
    dsimp (config := {proj := false}) only at hn
    dsimp (config := {proj := false}) only [run]
    have hv := hview
    have ho' := ho
    generalize hx : canonical_run r.phaseArgument.num r.phaseArgument.den.natAbs
      r.phasePrecision r.phaseScale r.prepareBits v = actual at hn hv ⊢
    generalize hy : phaseCoefficientMachineRun r.phaseArgument.num r.phaseArgument.den.natAbs
      r.phasePrecision r.phaseScale v = old at ho' hv
    intro j
    have hn' := hn j
    rw [hv,ho'.2.2.1] at hn'
    exact hn'.trans (native_positive_scale
      (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1
      (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1
      (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2
      (phaseCoefficientCommonScale r.phasePrecision v) ho'.2.1 r.prepareBits j)

/-- G95: real phase, integer coefficients and both native PREPARE data. -/
theorem binary_stack_phase_weight_prepare_execution : PhaseWeightPreparePackage :=
  ⟨binary_phase_weight_prepare_execution,phase_weight_prepare_machine_data,
    phase_weight_prepare_machine_source_cost,raw_lchs_phase_weight_prepare_data⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
