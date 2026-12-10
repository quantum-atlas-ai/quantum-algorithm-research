import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLabelModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! # Two actual rational two-qubit gates for the three-label preparation

The three labels occupy `00`, `01`, and `10`. Each explicit sixteen-entry
Gaussian-rational table is the corresponding actual two-level weight gate
extended by the identity on `11`. The two-gate circuit preserves every input
amplitude and follows the execution order of the original numerical PREPARE.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical

private theorem three_label_code_injective : Function.Injective explicitThreeLabelCode := by
  decide

private theorem two_bit_cases (x : Reg 2) :
    x = ![false, false] ∨ x = ![false, true] ∨
      x = ![true, false] ∨ x = ![true, true] := by
  cases h0 : x 0 <;> cases h1 : x 1
  · left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right; left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right; right; left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right; right; right
    ext i
    fin_cases i <;> simp [h0, h1]

private theorem three_label_rotation_padding (j : Fin 2) (c s : ℚ) :
    gaussianSmallMatrix (rationalThreeLabelRotationData j c s) =
      finiteBasisPadUnitary explicitThreeLabelCode (weightTwoLevel j (c : ℂ) (s : ℂ)) := by
  ext x y
  rcases two_bit_cases x with rfl | rfl | rfl | rfl <;>
    rcases two_bit_cases y with rfl | rfl | rfl | rfl
  all_goals fin_cases j <;>
    simp [gaussianSmallMatrix, rationalThreeLabelRotationData, gaussianRatComplex,
      finiteBasisPadUnitary, finiteBasisPadding, explicitThreeLabelCode, weightTwoLevel,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.vecCons_inj]

private theorem three_label_rotation_unused (j : Fin 2) (c s : ℚ) :
    gaussianSmallMatrix (rationalThreeLabelRotationData j c s) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) = Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) := by
  ext x
  have hcolumn :
      (gaussianSmallMatrix (rationalThreeLabelRotationData j c s) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) x =
      gaussianSmallMatrix (rationalThreeLabelRotationData j c s) x ![true, true] := by
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]
  rw [hcolumn]
  rcases two_bit_cases x with rfl | rfl | rfl | rfl
  all_goals fin_cases j <;>
    simp [gaussianSmallMatrix, rationalThreeLabelRotationData, gaussianRatComplex,
      explicitThreeLabelCode, Qatlib.Foundations.PureStateMath.Ket, Matrix.vecCons_inj]

/-- G34: the actual two finite gate tables implement the original three-label PREPARE. -/
theorem rational_three_label_prepare_local (w : Option (Fin 2) → ℚ) (k : ℕ) :
    let E := finiteBasisPadding explicitThreeLabelCode
    let U := fun j : Fin 2 => gaussianSmallMatrix (rationalThreeLabelGateData w k j)
    let C := rationalThreeLabelPrepareCircuit w k
    Function.Injective explicitThreeLabelCode ∧ Eᴴ * E = 1 ∧
    (∀ j : Fin 2,
      U j = finiteBasisPadUnitary explicitThreeLabelCode (rationalWeightGate w k j) ∧
      U j ∈ Matrix.unitaryGroup (Reg 2) ℂ ∧
      U j *ᵥ Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) = Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ∧
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C = 2 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2)),
      Run (1 : Matrix (Reg 2) (Reg 2) ℂ) C (finiteBasisPadState explicitThreeLabelCode ψ) =
        finiteBasisPadState explicitThreeLabelCode (rationalWeightPrepare w k *ᵥ ψ)) ∧
    Run (1 : Matrix (Reg 2) (Reg 2) ℂ) C (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) =
      Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) := by
  dsimp only
  have hcode := three_label_code_injective
  have hgate (j : Fin 2) :
      gaussianSmallMatrix (rationalThreeLabelGateData w k j) =
        finiteBasisPadUnitary explicitThreeLabelCode (rationalWeightGate w k j) ∧
      gaussianSmallMatrix (rationalThreeLabelGateData w k j) ∈ Matrix.unitaryGroup (Reg 2) ℂ ∧
      gaussianSmallMatrix (rationalThreeLabelGateData w k j) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) = Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2) := by
    have he := three_label_rotation_padding j
      (rationalPayoffCS (rationalWeightRatio w j) k).1
      (rationalPayoffCS (rationalWeightRatio w j) k).2
    change gaussianSmallMatrix (rationalThreeLabelGateData w k j) =
      finiteBasisPadUnitary explicitThreeLabelCode (rationalWeightGate w k j) at he
    refine ⟨he, ?_, three_label_rotation_unused j _ _⟩
    rw [he]
    exact finiteBasisPadUnitary_unitary explicitThreeLabelCode hcode _
      (rationalWeightGate_unitary w k j)
  have hprepare : rationalWeightPrepare w k =
      rationalWeightGate w k (1 : Fin 2) * rationalWeightGate w k (0 : Fin 2) := by
    simp [rationalWeightPrepare, rationalWeightWord, List.ofFn_succ,
      evaluate, instructionMatrix]
  refine ⟨hcode, finiteBasisPadding_isometry explicitThreeLabelCode hcode,
    hgate, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rationalThreeLabelPrepareCircuit, isUnitaryCircuit_gate,
      isUnitaryCircuit_nil, and_true] using And.intro (hgate 0).2.1 (hgate 1).2.1
  · simp [rationalThreeLabelPrepareCircuit]
  · simp [rationalThreeLabelPrepareCircuit]
  · intro ψ
    simp only [rationalThreeLabelPrepareCircuit, run_gate, run_nil]
    rw [(hgate 0).1, (hgate 1).1,
      finiteBasisPadUnitary_apply explicitThreeLabelCode hcode,
      finiteBasisPadUnitary_apply explicitThreeLabelCode hcode]
    change finiteBasisPadState explicitThreeLabelCode
      (rationalWeightGate w k 1 *ᵥ (rationalWeightGate w k 0 *ᵥ ψ)) =
        finiteBasisPadState explicitThreeLabelCode (rationalWeightPrepare w k *ᵥ ψ)
    rw [Matrix.mulVec_mulVec, hprepare]
  · simp only [rationalThreeLabelPrepareCircuit, run_gate, run_nil, ApplyGate]
    rw [(hgate 0).2.2, (hgate 1).2.2]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
