import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! Executable finite data for two actual two-qubit label gates.
The fourth basis label is unused and fixed by both gates. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def explicitThreeLabelCode : Option (Fin 2) → Reg 2
  | none => ![false, false]
  | some j => if j = 0 then ![false, true] else ![true, false]

noncomputable def gaussianSmallMatrix {b : ℕ}
    (d : Matrix (Reg b) (Reg b) GaussianRat) : Matrix (Reg b) (Reg b) ℂ :=
  fun x y => gaussianRatComplex (d x y)

def rationalThreeLabelRotationData (j : Fin 2) (c s : ℚ) :
    Matrix (Reg 2) (Reg 2) GaussianRat := fun x y =>
  if x = explicitThreeLabelCode none then
    if y = explicitThreeLabelCode none then (c, 0)
    else if y = explicitThreeLabelCode (some j) then (-s, 0) else (0, 0)
  else if x = explicitThreeLabelCode (some j) then
    if y = explicitThreeLabelCode none then (s, 0)
    else if y = explicitThreeLabelCode (some j) then (c, 0) else (0, 0)
  else if x = y then (1, 0) else (0, 0)

def rationalThreeLabelGateData (w : Option (Fin 2) → ℚ) (k : ℕ) (j : Fin 2) :
    Matrix (Reg 2) (Reg 2) GaussianRat :=
  let cs := rationalPayoffCS (rationalWeightRatio w j) k
  rationalThreeLabelRotationData j cs.1 cs.2

noncomputable def rationalThreeLabelPrepareCircuit (w : Option (Fin 2) → ℚ) (k : ℕ) :
    Circuit (Reg 2) :=
  [.gate (gaussianSmallMatrix (rationalThreeLabelGateData w k 0)),
   .gate (gaussianSmallMatrix (rationalThreeLabelGateData w k 1))]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
