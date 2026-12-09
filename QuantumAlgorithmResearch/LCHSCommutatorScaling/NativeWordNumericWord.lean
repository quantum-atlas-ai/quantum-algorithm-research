import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordNumericSemantics
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordLocalGates
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! The actual integer and phase payloads denote the original prepared word. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix
attribute [local irreducible] numericTapes RawSchedulePreparedWord.referenceOutput
  RawSchedulePreparedWord.parameters computedRawSchedule

theorem native_rotation_read_matrix (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (j : Fin 2) :
    nativeRotationMatrix n j
      (payload (numericTapes A Ω T E Z) (if j=0 then 89 else 100))
      (payload (numericTapes A Ω T E Z) (if j=0 then 90 else 101))
      (payload (numericTapes A Ω T E Z) (if j=0 then 91 else 102))=
    localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalThreeLabelRotationData j
        (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).1
        (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).2))
      (1 : Matrix (Reg n) (Reg n) ℂ)) := by
  have hc := congrArg Prod.fst (numeric_read_cs A Ω T E Z j)
  have hs := congrArg Prod.snd (numeric_read_cs A Ω T E Z j)
  dsimp only at hc hs
  unfold nativeRotationMatrix
  rw [hc,hs]

theorem denote_rotation_from (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (j : Fin 2) (inv : Bool) :
    denoteOpcode n (rotationFrom (numericTapes A Ω T E Z) j inv)=
      .gate (let U := localPhysicalLift n (TensorGate
        (gaussianSmallMatrix (rationalThreeLabelRotationData j
          (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).1
          (preparedWordReadCS (RawSchedulePreparedWord.referenceOutput A Ω T E Z) j).2))
        (1 : Matrix (Reg n) (Reg n) ℂ)); if inv then Uᴴ else U) := by
  simp only [rotationFrom,denoteOpcode,native_rotation_read_matrix]

theorem native_phase_read_matrix (A Ω T E Z : BinaryRationalInput) (n : ℕ) :
    nativePhaseMatrix n (phaseCode (numericTapes A Ω T E Z) 123)
      (phaseCode (numericTapes A Ω T E Z) 124)
      (phaseCode (numericTapes A Ω T E Z) 125)=
    localPhysicalLift n
      (preparedWordPhaseMatrix n (RawSchedulePreparedWord.referenceOutput A Ω T E Z)) := by
  unfold nativePhaseMatrix
  rw [numeric_phase_table]
  congr 1
  funext x y
  by_cases h : x.2=y.2 <;>
    simp [TensorGate,gaussianSmallMatrix,preparedWordPhaseMatrix,Matrix.one_apply,h]

theorem denote_phase_from (A Ω T E Z : BinaryRationalInput) (n : ℕ) (inv : Bool) :
    denoteOpcode n (phaseFrom (numericTapes A Ω T E Z) inv)=
      .gate (if inv then (localPhysicalLift n
        (preparedWordPhaseMatrix n (RawSchedulePreparedWord.referenceOutput A Ω T E Z)))ᴴ
        else localPhysicalLift n
          (preparedWordPhaseMatrix n (RawSchedulePreparedWord.referenceOutput A Ω T E Z))) := by
  simp only [phaseFrom,denoteOpcode,native_phase_read_matrix]

theorem expectedW_denote (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) :
    denote n (expectedW (numericTapes A Ω T E Z) p q)=
      preparedWordLCU n p q (RawSchedulePreparedWord.referenceOutput A Ω T E Z) := by
  simp [expectedW,denote,preparedWordLCU,preparedWordPrepare,preparedWordSelect,
    adjointCircuit,adjointInstruction,denote_rotation_from,denote_phase_from,
    Function.comp_def,denote_pauli,List.map_reverse,List.map_ofFn,List.reverse_append,List.append_assoc]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
