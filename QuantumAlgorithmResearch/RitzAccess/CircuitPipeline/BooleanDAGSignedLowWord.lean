/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWordData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDot
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open scoped Classical BigOperators
set_option autoImplicit false

/-- Splits an unsigned word value into its low part plus the high part scaled by the low width
power of two. -/
private theorem lw_split (v d : ℕ) (a : Reg (v+d)) :
    booleanWordLSBValue (v+d) a =
      booleanWordLSBValue v (fun k => a (Fin.castAdd d k))+
        2^v*booleanWordLSBValue d (fun k => a (Fin.natAdd v k)) := by
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value,boolean_word_lsb_value,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fin.val_natAdd,pow_add]
  ring

/-- The magnitude of the low signed word equals the original magnitude modulo the corresponding
power of two. -/
theorem boolean_signed_word_low_magnitude (w v : ℕ) (hv : v≤w) (a : Reg (w+1)) :
    booleanWordLSBValue v (fun k => booleanSignedWordLow w v hv a k.castSucc)=
      booleanWordLSBValue w (fun k => a k.castSucc) % 2^v := by
  rcases Nat.exists_eq_add_of_le hv with ⟨d,rfl⟩
  have h := lw_split v d (fun k => a k.castSucc)
  have hlo : booleanWordLSBValue v (fun k => a ((Fin.castAdd d k).castSucc))<2^v :=
    (bitVecEquiv v (fun k => a ((Fin.castAdd d (Fin.rev k)).castSucc))).isLt
  have he (M H : ℕ) (hM : M<2^v) : (M+2^v*H)%2^v=M := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hM]
  simp only [booleanSignedWordLow,Fin.snoc_castSucc]
  change booleanWordLSBValue v (fun k => a ((Fin.castAdd d k).castSucc))=_
  rw [h]
  exact (he _ _ hlo).symm

/-- Taking the low signed word preserves its value when the original magnitude fits in the
retained width. -/
theorem boolean_signed_word_low_value (w v : ℕ) (hv : v≤w) (a : Reg (w+1))
    (hfit : (booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))).natAbs.size≤v) :
    booleanWordSignedValue v (fun k => booleanSignedWordLow w v hv a k.castSucc)
      (booleanSignedWordLow w v hv a (Fin.last v))=
      booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w)) := by
  have habs : (booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))).natAbs=
      booleanWordLSBValue w (fun k => a k.castSucc) := by
    cases hs : a (Fin.last w) <;> simp [booleanWordSignedValue]
  have hlt : booleanWordLSBValue w (fun k => a k.castSucc)<2^v := by
    apply Nat.size_le.mp
    simpa only [habs] using! hfit
  have hm := boolean_signed_word_low_magnitude w v hv a
  unfold booleanWordSignedValue
  rw [hm,Nat.mod_eq_of_lt hlt]
  simp only [booleanSignedWordLow,Fin.snoc_last]

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
