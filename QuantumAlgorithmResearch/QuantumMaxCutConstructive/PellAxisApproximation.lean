import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.OperatorErrors.Robustness
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Projective error of the actual Pell-addressed axis words

The 2*pi winding is paid as an explicit unit global phase. Spectral-norm
continuity is proved for the original Euler matrices, then applied to the
actual finite opcode words and their internally generated Pell addresses.
SU(2) mesh coverage and certified numerical scoring remain separate.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAxisApproximation
open FixedGateExecution LocalMacroCompiler PellGateParameters

noncomputable section

theorem rotation_difference (s t : ℝ) : qubitEulerRotation s - qubitEulerRotation t =
    ((Real.cos (s / 2) - Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
      ((Real.sin (s / 2) - Real.sin (t / 2) : ℝ) : ℂ) • qubitEulerRotation Real.pi := by
  ext i j
  cases i <;> cases j <;>
    simp [qubitEulerRotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  all_goals ring

/-- A conservative spectral-norm Lipschitz constant, sufficient for the
fixed q*zeta>=32 mesh budget. The norm is not an entrywise matrix norm. -/
theorem rotation_lipschitz (s t : ℝ) : ‖qubitEulerRotation s - qubitEulerRotation t‖ ≤ |s - t| := by
  rw [rotation_difference]
  have h := norm_add_le
    (((Real.cos (s / 2) - Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ))
    (((Real.sin (s / 2) - Real.sin (t / 2) : ℝ) : ℂ) • qubitEulerRotation Real.pi)
  simp only [norm_smul, l2_norm_one_eq, l2_norm_unitary_eq_one (qubitEulerRotation_unitary _),
    mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  have hc := Real.abs_cos_sub_cos_le (s / 2) (t / 2)
  have hs := Real.abs_sin_sub_sin_le (s / 2) (t / 2)
  rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div] at hc hs
  norm_num at hc hs
  linarith

theorem exp_axis_lipschitz (s t : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |s - t| := by
  have he : Complex.exp ((t : ℂ) * Complex.I) *
      (Complex.exp (((s - t : ℝ) : ℂ) * Complex.I) - 1) =
        Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [← he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

theorem phase_lipschitz (s t : ℝ) : ‖qubitEulerPhase s - qubitEulerPhase t‖ ≤ |s - t| / 2 := by
  have he : qubitEulerPhase s - qubitEulerPhase t = Matrix.diagonal (fun b : Bool =>
      if b then Complex.exp (((-s / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-t / 2 : ℝ) : ℂ) * Complex.I)
      else Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)) := by
    ext i j
    cases i <;> cases j <;> simp [qubitEulerPhase_apply, Matrix.diagonal, neg_div]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |s - t| / 2)).mpr
  intro b
  cases b with
  | false =>
    have h := exp_axis_lipschitz (s / 2) (t / 2)
    rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div] at h
    simpa using h
  | true =>
    have h := exp_axis_lipschitz (-s / 2) (-t / 2)
    rw [show -s / 2 - -t / 2 = -(s - t) / 2 by ring, abs_div, abs_neg] at h
    simpa using h

def windingPhase (l : ℤ) : ℂ := (-1 : ℂ) ^ l

theorem windingPhase_norm (l : ℤ) : ‖windingPhase l‖ = 1 := by simp [windingPhase, norm_zpow]

theorem windingPhase_neg (l : ℤ) : windingPhase (-l) = windingPhase l := by
  simp only [windingPhase, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]

theorem exp_winding (l : ℤ) : Complex.exp ((l : ℂ) * Real.pi * Complex.I) = windingPhase l := by
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rfl

theorem rotation_winding (a : ℝ) (l : ℤ) :
    qubitEulerRotation (a + 2 * (l : ℝ) * Real.pi) = windingPhase l • qubitEulerRotation a := by
  rw [← qubitEulerRotation_mul]
  have he : qubitEulerRotation (2 * (l : ℝ) * Real.pi) = windingPhase l • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    cases i <;> cases j <;>
      simp [qubitEulerRotation_apply, show 2 * (l : ℝ) * Real.pi / 2 = (l : ℝ) * Real.pi by ring,
        Real.cos_int_mul_pi, Real.sin_int_mul_pi, windingPhase]
  rw [he, Matrix.mul_smul, Matrix.mul_one]

theorem phase_winding (a : ℝ) (l : ℤ) :
    qubitEulerPhase (a + 2 * (l : ℝ) * Real.pi) = windingPhase l • qubitEulerPhase a := by
  rw [← qubitEulerPhase_mul]
  have he : qubitEulerPhase (2 * (l : ℝ) * Real.pi) = windingPhase l • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    cases i <;> cases j
    · simp only [qubitEulerPhase_ff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      convert exp_winding l using 2 <;> push_cast <;> ring
    · simp [qubitEulerPhase_ft]
    · simp [qubitEulerPhase_tf]
    · simp only [qubitEulerPhase_tt, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [← windingPhase_neg]
      convert exp_winding (-l) using 2 <;> push_cast <;> ring
  rw [he, Matrix.mul_smul, Matrix.mul_one]

def gridAngle (k r : ℕ) : ℝ := -(2 * Real.pi * (r : ℝ) / denominator k)
def residualAngle (k r : ℕ) : ℝ :=
  -2 * Real.pi * ((meshIndex k r : ℝ) * Real.sqrt 2 - (r : ℝ) / denominator k - (meshWinding k r : ℝ))
def axisPhase (k r : ℕ) : ℂ := windingPhase (-meshWinding k r)

theorem axisPhase_norm (k r : ℕ) : ‖axisPhase k r‖ = 1 := windingPhase_norm _

theorem angle_identity (k r : ℕ) : -(meshIndex k r : ℝ) * fixedAngle =
    gridAngle k r + residualAngle k r + 2 * ((-meshWinding k r : ℤ) : ℝ) * Real.pi := by
  unfold gridAngle residualAngle fixedAngle
  push_cast
  ring

theorem residualAngle_bound (k r : ℕ) : |residualAngle k r| < 2 * Real.pi / denominator k := by
  unfold residualAngle
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
  norm_num
  convert mul_lt_mul_of_pos_left (mesh_residual k r) (by positivity : 0 < 2 * Real.pi) using 1
  ring

theorem relabel_smul (c : ℂ) (A : Matrix Bool Bool ℂ) :
    relabelGate boolEquivFin2 (c • A) = c • relabelGate boolEquivFin2 A := by
  ext i j
  rfl

/-- The actual repeated Ry word approximates its grid rotation up to the
computed integer-winding phase. No operator-error certificate is an input. -/
theorem yCodes_projective (k r : ℕ) :
    ‖oneWordMatrix (yCodes (meshIndex k r)) -
      axisPhase k r • relabelGate boolEquivFin2 (qubitEulerRotation (gridAngle k r))‖ <
        2 * Real.pi / denominator k := by
  rw [yCodes_matrix, angle_identity, rotation_winding]
  change ‖relabelGate boolEquivFin2
    (windingPhase (-meshWinding k r) • qubitEulerRotation (gridAngle k r + residualAngle k r)) -
      windingPhase (-meshWinding k r) • relabelGate boolEquivFin2 (qubitEulerRotation (gridAngle k r))‖ < _
  rw [relabel_smul, ← smul_sub, norm_smul, windingPhase_norm, one_mul, l2_norm_relabelGate_sub]
  have h := rotation_lipschitz (gridAngle k r + residualAngle k r) (gridAngle k r)
  rw [add_sub_cancel_left] at h
  exact h.trans_lt (residualAngle_bound k r)

theorem zCodes_projective (k r : ℕ) :
    ‖oneWordMatrix (zCodes (meshIndex k r)) -
      axisPhase k r • relabelGate boolEquivFin2 (qubitEulerPhase (gridAngle k r))‖ <
        Real.pi / denominator k := by
  rw [zCodes_matrix, angle_identity, phase_winding]
  change ‖relabelGate boolEquivFin2
    (windingPhase (-meshWinding k r) • qubitEulerPhase (gridAngle k r + residualAngle k r)) -
      windingPhase (-meshWinding k r) • relabelGate boolEquivFin2 (qubitEulerPhase (gridAngle k r))‖ < _
  rw [relabel_smul, ← smul_sub, norm_smul, windingPhase_norm, one_mul, l2_norm_relabelGate_sub]
  have h := phase_lipschitz (gridAngle k r + residualAngle k r) (gridAngle k r)
  rw [add_sub_cancel_left] at h
  have hb := div_lt_div_of_pos_right (residualAngle_bound k r) (by norm_num : (0 : ℝ) < 2)
  convert h.trans_lt hb using 1
  ring

def gridY (k r : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate boolEquivFin2 (qubitEulerRotation (gridAngle k r))
def gridZ (k r : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate boolEquivFin2 (qubitEulerPhase (gridAngle k r))
def gridMesh (k r s t : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := gridZ k r * gridY k s * gridZ k t
def meshPhase (k r s t : ℕ) : ℂ := axisPhase k r * axisPhase k s * axisPhase k t

theorem gridY_unitary (k r : ℕ) : gridY k r ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerRotation_unitary _)
theorem gridZ_unitary (k r : ℕ) : gridZ k r ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerPhase_unitary _)

theorem gridMesh_unitary (k r s t : ℕ) : gridMesh k r s t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem (gridZ_unitary k r) (gridY_unitary k s)) (gridZ_unitary k t)

theorem meshPhase_norm (k r s t : ℕ) : ‖meshPhase k r s t‖ = 1 := by
  simp [meshPhase, axisPhase_norm]

theorem triple_product_error (A B C U V W : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖A * B * C - U * V * W‖ ≤ ‖A - U‖ + ‖B - V‖ + ‖C - W‖ := by
  have h1 := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error A B U V
    (l2_norm_unitary_le_one hA) (l2_norm_unitary_le_one hV)
  have h2 := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error (A * B) C (U * V) W
    (l2_norm_unitary_le_one (mul_mem hA hB)) (l2_norm_unitary_le_one hW)
  linarith

theorem triple_smul (U V W : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℂ) :
    (a • U) * (b • V) * (c • W) = (a * b * c) • (U * V * W) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

theorem meshCodes_split (k r s t : ℕ) : oneWordMatrix (meshCodes k r s t) =
    oneWordMatrix (zCodes (meshIndex k r)) * oneWordMatrix (yCodes (meshIndex k s)) *
      oneWordMatrix (zCodes (meshIndex k t)) := by
  rw [meshCodes, oneWordMatrix_append, oneWordMatrix_append]
  simp only [Matrix.mul_assoc]

/-- Every actual three-axis candidate approximates its associated ideal mesh
point, with a phase computed from the three integer windings. -/
theorem meshCodes_projective (k r s t : ℕ) : ‖meshPhase k r s t‖ = 1 ∧
    ‖oneWordMatrix (meshCodes k r s t) - meshPhase k r s t • gridMesh k r s t‖ <
      4 * Real.pi / denominator k := by
  refine ⟨meshPhase_norm k r s t, ?_⟩
  have h := triple_product_error
    (oneWordMatrix (zCodes (meshIndex k r))) (oneWordMatrix (yCodes (meshIndex k s)))
    (oneWordMatrix (zCodes (meshIndex k t)))
    (axisPhase k r • gridZ k r) (axisPhase k s • gridY k s) (axisPhase k t • gridZ k t)
    (oneWordMatrix_unitary _) (oneWordMatrix_unitary _)
    (smul_mem_unitaryGroup (axisPhase_norm k s) (gridY_unitary k s))
    (smul_mem_unitaryGroup (axisPhase_norm k t) (gridZ_unitary k t))
  rw [triple_smul, ← meshCodes_split] at h
  have hr := zCodes_projective k r
  have hs := yCodes_projective k s
  have ht := zCodes_projective k t
  change ‖oneWordMatrix (zCodes (meshIndex k r)) - axisPhase k r • gridZ k r‖ < _ at hr
  change ‖oneWordMatrix (yCodes (meshIndex k s)) - axisPhase k s • gridY k s‖ < _ at hs
  change ‖oneWordMatrix (zCodes (meshIndex k t)) - axisPhase k t • gridZ k t‖ < _ at ht
  change ‖oneWordMatrix (meshCodes k r s t) - meshPhase k r s t • gridMesh k r s t‖ ≤ _ at h
  have hb := add_lt_add (add_lt_add hr hs) ht
  convert h.trans_lt hb using 1
  ring

theorem meshCodes_precision_projective (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (r s t : ℕ) :
    let k := precisionIndex ζ
    ‖meshPhase k r s t‖ = 1 ∧
      ‖oneWordMatrix (meshCodes k r s t) - meshPhase k r s t • gridMesh k r s t‖ < (ζ : ℝ) / 2 := by
  intro k
  have h := meshCodes_projective k r s t
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
  have hs : (32 : ℝ) ≤ (denominator k : ℝ) * (ζ : ℝ) := by
    exact_mod_cast (precision_scale ζ hζ hζ1).1
  have hp : 4 * Real.pi < (16 : ℝ) := by linarith [Real.pi_lt_four]
  refine ⟨h.1, h.2.trans ?_⟩
  apply (div_lt_iff₀ hq).mpr
  nlinarith

theorem meshCodes_wire_error {n : ℕ} (w : Fin n) (k r s t : ℕ) :
    ‖MatchingAugmentedSDP.embedOneQubit w (oneWordMatrix (meshCodes k r s t)) -
      meshPhase k r s t • MatchingAugmentedSDP.embedOneQubit w (gridMesh k r s t)‖ <
        4 * Real.pi / denominator k := by
  rw [← embedOneQubit_smul, embedOneQubit_norm_error]
  exact (meshCodes_projective k r s t).2

/-- Full trace-norm output error on an arbitrary normalized whole-register
input, including entanglement with the unaddressed wires. -/
theorem meshCodes_wire_density {n : ℕ} (w : Fin n) (k r s t : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (onWire w (meshCodes k r s t))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (gridMesh k r s t)) ψ)).traceNorm <
        8 * Real.pi / denominator k := by
  rw [run_onWire]
  have h := UPMDensityError.projective_output_traceNorm
    (MatchingAugmentedSDP.embedOneQubit w (oneWordMatrix (meshCodes k r s t)))
    (MatchingAugmentedSDP.embedOneQubit w (gridMesh k r s t))
    (embedOneQubit_unitary _ _ (oneWordMatrix_unitary _))
    (embedOneQubit_unitary _ _ (gridMesh_unitary k r s t))
    (meshPhase k r s t) (meshPhase_norm k r s t) ψ hψ
  have hb := mul_lt_mul_of_pos_left (meshCodes_wire_error w k r s t) (by norm_num : (0 : ℝ) < 2)
  convert h.trans_lt hb using 1
  ring

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAxisApproximation
