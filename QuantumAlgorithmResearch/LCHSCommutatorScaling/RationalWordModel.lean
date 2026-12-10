import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalModel
import Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! # The expanded numerical preparation and amplification word

The word exposes SELECT and its inverse separately from input preparation and
its inverse. Numerical preparation gates, source reflection, and label marking
are explicit fixed macros. Product order matches `evaluatePrepared`.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

/-- Expand the actual numerical LCU word and its actual reverse at every round. -/
def rationalRescaledAAWord (I : Type) [Fintype I] [DecidableEq I]
    (c h d : ℚ) (b : ℕ) (i₀ : I) (r : ℕ) :
    List (PreparedStep (Option (Fin 2) × I)) :=
  let W := rationalWeightLCUWord I (rationalRescaledWeights c h d) b
  let fw := W.map preparedOfAdjoint
  let bw := (adjointCircuit W).map preparedOfAdjoint
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  let round := fw ++ [.prepareForward,
    .gate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (none, i₀)))), .prepareBackward] ++
    bw ++ [.gate (preparedMark S)]
  (List.replicate r round).flatten ++ fw ++ [.prepareForward]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
