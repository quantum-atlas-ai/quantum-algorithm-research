import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Total mathematical interpretation of the fixed native opcode vocabulary.
Only fixed one-, two- and three-wire gate families occur in the data syntax.
Illegal addresses have an identity fallback; generated-output legality will
exclude those branches. This file contains definitions only, not a new proof. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix

/-- The source reflection uses exactly2*n+3 physical wires. -/
def physicalWire (n w : ℕ) (h : w<2*n+3) :
    Fin ((2+n)+((2+n)-1)) :=
  ⟨w,by omega⟩

/-- Native phase codes are the values of the actual two-bit SELECT records. -/
def phaseCodeValue (code : Fin 4) : GaussianRat :=
  ![(1,0),(-1,0),(0,1),(0,-1)] code

/-- Exactly the three used label phases; the unused fourth label is fixed. -/
def nativePhaseTable (first second third : Fin 4) :
    Matrix (Reg 2) (Reg 2) GaussianRat := fun x y =>
  if x=y then
    if x=explicitThreeLabelCode none then phaseCodeValue first
    else if x=explicitThreeLabelCode (some 0) then phaseCodeValue second
    else if x=explicitThreeLabelCode (some 1) then phaseCodeValue third
    else (1,0)
  else (0,0)

def nativeRotationMatrix (n : ℕ) (j : Fin 2) (c s d : ℕ) :
    Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ :=
  localPhysicalLift n (TensorGate
    (gaussianSmallMatrix (rationalThreeLabelRotationData j
      ((c : ℚ)/(d : ℚ)) ((s : ℚ)/(d : ℚ))))
    (1 : Matrix (Reg n) (Reg n) ℂ))

def nativePhaseMatrix (n : ℕ) (first second third : Fin 4) :
    Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ :=
  localPhysicalLift n (TensorGate
    (gaussianSmallMatrix (nativePhaseTable first second third))
    (1 : Matrix (Reg n) (Reg n) ℂ))

private def oneWire (n w : ℕ) (U : Matrix Bool Bool ℂ) :
    AdjointStep (LocalPhysicalRegister n) :=
  if h : w<2*n+3 then
    .gate (reflectionGateMatrix (.inl (physicalWire n w h,U)))
  else .gate 1

/-- Product-order instruction semantics. Numerical adjoints are actual
conjugate transposes; no rational normalization is performed or assumed. -/
def denoteOpcode (n : ℕ) : Opcode → AdjointStep (LocalPhysicalRegister n)
  | .h w => oneWire n w Hadamard
  | .x w => oneWire n w PauliX
  | .t w => oneWire n w tGate
  | .tdg w => oneWire n w tGateAdj
  | .rzPi w => oneWire n w (Rz Real.pi)
  | .cx c target =>
    if h : c<2*n+3 ∧ target<2*n+3 ∧ c≠target then
      .gate (reflectionGateMatrix
        (.inr (physicalWire n c h.1,physicalWire n target h.2.1)))
    else .gate 1
  | .rotation j c s d inv =>
    let U := nativeRotationMatrix n j c s d
    .gate (if inv then Uᴴ else U)
  | .pauli j w axis =>
    if h : 2≤w ∧ w<2+n then
      .gate (localPhysicalLift n
        (localSelectMatrix (.pauli j ⟨w-2,by omega⟩ axis)))
    else .gate 1
  | .phase first second third inv =>
    let U := nativePhaseMatrix n first second third
    .gate (if inv then Uᴴ else U)
  | .mark =>
    .gate (localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0))
      (1 : Matrix (Reg n) (Reg n) ℂ)))
  | .forward => .forward
  | .backward => .backward

def denote (n : ℕ) (ops : List Opcode) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  ops.map (denoteOpcode n)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
