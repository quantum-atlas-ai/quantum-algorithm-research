import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler PellGateParameters PellRationalSelection
open UPMMacroPreparation

-- Executed rational comparisons preserve the first tie, including a later
-- strictly better candidate followed by an equal one.
example : scan (fun i : Fin 3 => if i = 0 then (2 : ℚ) else 0) 0 [0, 1, 2] = 1 := by decide

private def rationalIdentity : RationalQubit := fun i j => if i = j then (1, 0) else (0, 0)

example : (indices 0).length = 2 := by decide
example : (indices 1).length = 16 := by decide
example : selected 0 rationalIdentity (fun _ => rationalIdentity) = initial 0 := by
  rw [selected, show indices 0 = [initial 0, ((initial 0).1, true)] by decide]
  norm_num [initial, scan, scores, rationalSquared, signedRational, rationalIdentity, Fin.sum_univ_two]
example : (selected 0 (-rationalIdentity) (fun _ => rationalIdentity)).2 = true := by
  rw [selected, show indices 0 = [initial 0, ((initial 0).1, true)] by decide]
  norm_num [initial, scan, scores, rationalSquared, signedRational, rationalIdentity, Fin.sum_univ_two]
example : selectedCodes 0 (-rationalIdentity) (fun _ => rationalIdentity) = [] := by
  norm_num [selectedCodes, selected, indices, initial, scan, scores, rationalSquared, signedRational,
    rationalIdentity, Fin.sum_univ_two, denominator, pair, meshCodes, meshIndex, address, yCodes, zCodes]

-- The score is squared Frobenius distance; the consumer uses L2 operator norm.
example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ^ 2 ≤ squared A ∧ squared A ≤ 2 * ‖A‖ ^ 2 := squared_norm_bounds A

-- Actual complex-phase Schmidt macro: only coordinate enclosures are inputs,
-- not an argmin, angle, or operator-error certificate.
example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (η : ℂ) (hη : ‖η‖ = 1)
    (A : RationalQubit) (G : Triple (precisionIndex ζ) → RationalQubit)
    (hA : Approximates A (schmidtGate η) (scoreTolerance (precisionIndex ζ)))
    (hG : ∀ i, Approximates (G i) (grid (precisionIndex ζ) i) (scoreTolerance (precisionIndex ζ))) :
    let k := precisionIndex ζ
    ‖selectedPhase k A G‖ = 1 ∧
      ‖oneWordMatrix (selectedCodes k A G) - selectedPhase k A G • schmidtGate η‖ < (ζ : ℝ) ∧
      ((selectedCodes k A G).length : ℚ) < 288 / ζ :=
  selected_precision ζ hζ hζ1 _ (schmidtGate_unitary η hη) (schmidtGate_det η hη) A G hA hG

-- The actual selected word is executed on the original physical wire; an
-- arbitrary normalized input may be entangled with the spectator register.
example {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (G : Triple (precisionIndex ζ) → RationalQubit)
    (hA : Approximates A U (scoreTolerance (precisionIndex ζ)))
    (hG : ∀ i, Approximates (G i) (grid (precisionIndex ζ) i) (scoreTolerance (precisionIndex ζ)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    (outerProduct (Run 1 (fixedCircuit (onWire w (selectedCodes k A G))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) :=
  selected_wire_density w ζ hζ hζ1 U hU hdet A G hA hG ψ hψ
