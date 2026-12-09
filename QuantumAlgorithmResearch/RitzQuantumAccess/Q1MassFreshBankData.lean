import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccessData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Literal fresh-bank placements and complete local-gate words for mass-weighted
alias targets. Arithmetic wire bounds define embeddings; no successful-corner
or correctness premise is part of these deciding objects. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

def q1MassFreshAux (N r : ℕ) : ℕ :=
  (q1MassAmplitudeProgram N r).nodes + (4*q1MassAmplitudeThresholdBits r+1)

def q1MassFreshWidth (N r W0 banks : ℕ) : ℕ := W0+banks*q1MassFreshAux N r

def q1MassFreshOldMap (N r W0 banks : ℕ) :
    Fin W0 ↪ Fin (q1MassFreshWidth N r W0 banks) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; unfold q1MassFreshWidth; omega⟩,
    by
      intro i j h
      exact Fin.ext (congrArg
        (fun x : Fin (q1MassFreshWidth N r W0 banks) => x.val) h)⟩

/-- Shared raw frequencies and old column aliases; everything else is fresh.
Raw permanent padding belongs to the input and may be read as controls. -/
def q1MassFreshMassMap (N r W0 banks : ℕ) (h0 : 2*N.size+4 ≤ W0)
    (bank : Fin banks) :
    Fin (q1MassAmplitudeAccessWidth N r) ↪ Fin (q1MassFreshWidth N r W0 banks) where
  toFun i :=
    if hi : i.val<2*N.size then ⟨i.val,by unfold q1MassFreshWidth; omega⟩
    else if i.val=2*N.size then ⟨2*N.size+2,by unfold q1MassFreshWidth; omega⟩
    else if i.val=2*N.size+1 then ⟨2*N.size+3,by unfold q1MassFreshWidth; omega⟩
    else ⟨W0+bank.val*q1MassFreshAux N r+(i.val-(2*N.size+2)),by
      have hi := i.isLt
      change i.val < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
        (4*q1MassAmplitudeThresholdBits r+1) at hi
      have hb := Nat.mul_le_mul_right (q1MassFreshAux N r)
        (show bank.val+1 ≤ banks by have := bank.isLt; omega)
      rw [add_mul,one_mul] at hb
      unfold q1MassFreshWidth q1MassFreshAux at *
      omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
      (4*q1MassAmplitudeThresholdBits r+1) at hi
    change j.val < (2*N.size+2)+(q1MassAmplitudeProgram N r).nodes+
      (4*q1MassAmplitudeThresholdBits r+1) at hj
    dsimp only at hv
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega

noncomputable def q1MassFreshFrame {a b : ℕ} {A : Type*}
    (e : Fin a ↪ Fin b) (F : Matrix (Reg a) A ℂ) : Matrix (Reg b) A ℂ :=
  fun x c => wireContextEmbed e (fun _ => false) (fun z => F z c) x

noncomputable def q1MassFreshMeanDiagonal (N r : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.diagonal (fun a => (q1ComparisonValue (q1MassAmplitudeThresholdBits r)
    (q1MassAmplitudeResult N r (q1NodalGreenInput N a.2.1 a.2.2 a.1)) : ℂ))

def q1MassFreshDWidth (n p : ℕ) : ℕ :=
  q1MassFreshWidth (2^n) (p+6) (q1NodalDirectAccessWidth n (p+1)) 2

def q1MassFreshDOldMap (n p : ℕ) :
    Fin (q1NodalDirectAccessWidth n (p+1)) ↪ Fin (q1MassFreshDWidth n p) :=
  q1MassFreshOldMap (2^n) (p+6) (q1NodalDirectAccessWidth n (p+1)) 2

def q1MassFreshDMassMap (n p : ℕ) (bank : Fin 2) :
    Fin (q1MassAmplitudeAccessWidth (2^n) (p+6)) ↪ Fin (q1MassFreshDWidth n p) :=
  q1MassFreshMassMap (2^n) (p+6) (q1NodalDirectAccessWidth n (p+1)) 2
    (by dsimp only [q1NodalDirectAccessWidth,q1ComputedMeanWires]; omega) bank

noncomputable def q1MassFreshDMassSteps (n p : ℕ) (bank : Fin 2) :
    List (ReflectionGate (q1MassFreshDWidth n p)) :=
  (q1MassAmplitudeAccessSteps (2^n) (p+6)).map
    (knownWireGateMap (q1MassFreshDMassMap n p bank))

noncomputable def q1MassFreshDSteps (n p : ℕ) :
    List (ReflectionGate (q1MassFreshDWidth n p)) :=
  q1MassFreshDMassSteps n p 0 ++
    (q1NodalDirectAccessFrequencySteps n (p+1)).map (knownWireGateMap (q1MassFreshDOldMap n p)) ++
      q1MassFreshDMassSteps n p 1

noncomputable def q1MassFreshDFrame (n p : ℕ) :
    Matrix (Reg (q1MassFreshDWidth n p)) (Q1AliasCoords (2^n)) ℂ :=
  q1MassFreshFrame (q1MassFreshDOldMap n p) (q1NodalDirectAccessFamilyFrame n (p+1))

noncomputable def q1MassFreshDTarget (n : ℕ) :
    Matrix (Q1AliasCoords (2^n)) (Q1AliasCoords (2^n)) ℂ :=
  q1MassAmplitudeFamily (2^n) * q1NodalRationalRitzFamily (2^n) * q1MassAmplitudeFamily (2^n)

def q1MassFreshJWidth (n p : ℕ) : ℕ :=
  q1MassFreshWidth (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1

def q1MassFreshJOldMap (n p : ℕ) :
    Fin (q1NodalNewNodeAccessWidth n (p+1)) ↪ Fin (q1MassFreshJWidth n p) :=
  q1MassFreshOldMap (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1

def q1MassFreshJMassMap (n p : ℕ) :
    Fin (q1MassAmplitudeAccessWidth (2^n) (p+4)) ↪ Fin (q1MassFreshJWidth n p) :=
  q1MassFreshMassMap (2^n) (p+4) (q1NodalNewNodeAccessWidth n (p+1)) 1
    (by dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]; omega) 0

/-- Existing original coefficient-to-real-tail sequence, with no final fine QFT. -/
noncomputable def q1MassFreshJOldSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n (p+1))) :=
  q1NodalNewNodeAccessCoarseAdjointSteps n (p+1) ++
    q1NodalNewNodeAccessPhaseSteps n (p+1) ++ q1NodalNewNodeAccessFrequencySteps n (p+1)

noncomputable def q1MassFreshJMassSteps (n p : ℕ) :
    List (ReflectionGate (q1MassFreshJWidth n p)) :=
  (q1MassAmplitudeAccessSteps (2^n) (p+4)).map (knownWireGateMap (q1MassFreshJMassMap n p))

noncomputable def q1MassFreshJSteps (n p : ℕ) :
    List (ReflectionGate (q1MassFreshJWidth n p)) :=
  (q1MassFreshJOldSteps n p).map (knownWireGateMap (q1MassFreshJOldMap n p)) ++
    q1MassFreshJMassSteps n p

noncomputable def q1MassFreshJFamilyFrame (n p : ℕ) :
    Matrix (Reg (q1MassFreshJWidth n p)) (Q1AliasCoords (2^n)) ℂ :=
  q1MassFreshFrame (q1MassFreshJOldMap n p) (q1NodalNewNodeAccessFamilyFrame n (p+1))

noncomputable def q1MassFreshJRightFrame (n p : ℕ) :
    Matrix (Reg (q1MassFreshJWidth n p)) (Q1NodalNewNodeCoords (2^n)) ℂ :=
  q1MassFreshFrame (q1MassFreshJOldMap n p) (q1NodalNewNodeAccessRightFrame n (p+1))

noncomputable def q1MassFreshJTarget (n : ℕ) :
    Matrix (Q1AliasCoords (2^n)) (Q1NodalNewNodeCoords (2^n)) ℂ :=
  q1MassAmplitudeFamily (2^n) * q1NodalNewNodeLiftFourierFamily (2^n) *
    (q1NodalNewNodeCoarseFourier (2^n))ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
