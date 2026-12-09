import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
This records one actual local
negative-column-phase word, not a complete J access word or theorem.
All dyadic exponents and signs are static finite data. The model remains exact
derived-dyadic U(2)+CNOT; no arbitrary data-angle oracle is supplied.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

/-- Two n-bit original coarse frequencies and two original input parity bits. -/
def q1NodalNewNodePhaseWidth (n : ℕ) : ℕ := 2*n+2

def q1NodalNewNodePhaseFrequencyWire (n : ℕ) (a : Fin 2) (j : Fin n) :
    Fin (q1NodalNewNodePhaseWidth n) :=
  ⟨a.val*n+j.val,by
    have ha := a.isLt
    have hj := j.isLt
    dsimp [q1NodalNewNodePhaseWidth]
    nlinarith⟩

def q1NodalNewNodePhaseParityWire (n : ℕ) (a : Fin 2) :
    Fin (q1NodalNewNodePhaseWidth n) :=
  ⟨2*n+a.val,by have ha := a.isLt; dsimp [q1NodalNewNodePhaseWidth]; omega⟩

def q1NodalNewNodePhaseFrequency (n : ℕ) (x : Reg (q1NodalNewNodePhaseWidth n))
    (a : Fin 2) : Reg n :=
  fun j => x (q1NodalNewNodePhaseFrequencyWire n a j)

def q1NodalNewNodePhaseParity (n : ℕ) (x : Reg (q1NodalNewNodePhaseWidth n))
    (a : Fin 2) : Bool :=
  x (q1NodalNewNodePhaseParityWire n a)

/-- Exactly the existing actual five-gate CP macro. Double Fin.rev cancels
its static address reversal, placing it on the original low k bit and p bit. -/
noncomputable def q1NodalNewNodePhaseBitSteps (n : ℕ) (a : Fin 2) (j : Fin n) :
    List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
  q1LSBQFTGateSteps (q1NodalNewNodePhaseWidth n)
    (.cp (Fin.rev (q1NodalNewNodePhaseFrequencyWire n a j))
      (Fin.rev (q1NodalNewNodePhaseParityWire n a)) (n+1-j.val) true)

/-- Fixed axis-major/LSB-bit-major list: two groups of n actual CP macros. -/
noncomputable def q1NodalNewNodePhaseSteps (n : ℕ) :
    List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
  (List.finRange 2).flatMap (fun a =>
    (List.finRange n).flatMap (q1NodalNewNodePhaseBitSteps n a))

/-- The original negative offset phase on all raw inputs, independently of
any circuit corner. Each frequency uses the existing physical LSB convention. -/
noncomputable def q1NodalNewNodePhaseRawAngle (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)) : ℝ :=
  -Real.pi/(2:ℝ)^n *
    ((booleanWordLSBValue n (q1NodalNewNodePhaseFrequency n x 0) : ℝ)*
        (if q1NodalNewNodePhaseParity n x 0 then 1 else 0) +
      (booleanWordLSBValue n (q1NodalNewNodePhaseFrequency n x 1) : ℝ)*
        (if q1NodalNewNodePhaseParity n x 1 then 1 else 0))

noncomputable def q1NodalNewNodePhaseRawValue (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)) : ℂ :=
  Complex.exp ((q1NodalNewNodePhaseRawAngle n x : ℂ)*Complex.I)

noncomputable def q1NodalNewNodePhaseTarget (n : ℕ) :
    Matrix (Reg (q1NodalNewNodePhaseWidth n)) (Reg (q1NodalNewNodePhaseWidth n)) ℂ :=
  Matrix.diagonal (q1NodalNewNodePhaseRawValue n)

/-- Mathematical label for the same actual physical register. Frequencies
are original Fin(2^n), parity is the original pair (including padded 00).
This definition does not claim coherent preparation of the label. -/
noncomputable def q1NodalNewNodePhaseLabelWord (n : ℕ)
    (k : Fin (2^n) × Fin (2^n)) (p : Fin 2 × Fin 2) :
    Reg (q1NodalNewNodePhaseWidth n) := fun i =>
  if hi : i.val<n then booleanWordLSBFromNat n k.1.val ⟨i.val,hi⟩
  else if hi : i.val<2*n then
    booleanWordLSBFromNat n k.2.val ⟨i.val-n,by omega⟩
  else if i.val=2*n then decide (p.1=1) else decide (p.2=1)

/-- Original Fin3 order is exactly q1DetailIndex: 01,10,11. -/
noncomputable def q1NodalNewNodePhaseInput (n : ℕ)
    (k : Fin (2^n) × Fin (2^n)) (d : Fin 3) :
    Reg (q1NodalNewNodePhaseWidth n) :=
  q1NodalNewNodePhaseLabelWord n k (q1DetailIndex d)

end QuantumAlgorithmResearch.RitzQuantumAccess
