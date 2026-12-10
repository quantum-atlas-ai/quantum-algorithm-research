import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSelectModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSourceModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalWordModel
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! The actual expanded local word. SELECT is generated from constant-size
finite tables, PREPARE uses the two numerical label tables, and source reflection
uses its paid clean local gate list. Only the supplied input preparation and its
inverse remain queries. All words below use matrix-product order. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

abbrev LocalPhysicalRegister (n : ℕ) := Reg ((2 + n) + ((2 + n) - 1))

def localDataJoin (n : ℕ) : Reg 2 × Reg n ≃ Reg (2 + n) :=
  (regAppendEquiv 2 n).symm

def localPhysicalEmbed (n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n) :=
  reflectionEmbed (2 + n)
    (relabelState (localDataJoin n) (localLabelDataPadding n *ᵥ ψ))

def localPhysicalLift (n : ℕ) (U : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) :
    Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ :=
  reflectionLift (2 + n) (relabelGate (localDataJoin n) U)

def localPhysicalInput (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ :=
  localPhysicalLift n (TensorGate (1 : Matrix (Reg 2) (Reg 2) ℂ) B)

def localPhysicalSelectWord (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  (localPauliSelectCodes n p q c h d).reverse.map
    (fun g => .gate (localPhysicalLift n (localSelectMatrix g)))

def localPhysicalPrepareWord (n : ℕ) (c h d : ℚ) (b : ℕ) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  [ .gate (localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalThreeLabelGateData (rationalRescaledWeights c h d) b 1))
      (1 : Matrix (Reg n) (Reg n) ℂ))),
    .gate (localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalThreeLabelGateData (rationalRescaledWeights c h d) b 0))
      (1 : Matrix (Reg n) (Reg n) ℂ))) ]

def localPhysicalLCUWord (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) (b : ℕ) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  adjointCircuit (localPhysicalPrepareWord n c h d b) ++
    localPhysicalSelectWord n p q c h d ++ localPhysicalPrepareWord n c h d b

def localPhysicalSourceWord (n : ℕ) (i₀ : Reg n) :
    List (AdjointStep (LocalPhysicalRegister n)) :=
  (localSourceSteps (2 + n) (localDataJoin n (explicitThreeLabelCode none, i₀))).reverse.map
    (fun g => .gate (reflectionGateMatrix g))

/-- The success mark is the finite label phase diag(-1,1,1,1). -/
def localPhysicalMarkWord (n : ℕ) : List (AdjointStep (LocalPhysicalRegister n)) :=
  [.gate (localPhysicalLift n (TensorGate
    (gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0))
    (1 : Matrix (Reg n) (Reg n) ℂ)))]

def localPhysicalAAWord (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) (b : ℕ)
    (i₀ : Reg n) (r : ℕ) : List (AdjointStep (LocalPhysicalRegister n)) :=
  let W := localPhysicalLCUWord n p q c h d b
  let round := W ++ [.forward] ++ localPhysicalSourceWord n i₀ ++ [.backward] ++
    adjointCircuit W ++ localPhysicalMarkWord n
  (List.replicate r round).flatten ++ W ++ [.forward]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
