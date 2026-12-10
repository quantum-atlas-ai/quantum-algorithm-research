import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAxisApproximation
import Mathlib.Algebra.Order.Floor.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Finite ZYZ mesh coverage

Exact real Euler extraction is used only in the coverage proof. It is not a
runtime angle-extraction algorithm or a finite-bit scoring implementation.
-/

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoverage
open FixedGateExecution LocalMacroCompiler PellGateParameters PellAxisApproximation

noncomputable section

/-- Rounding on the circle, retaining the integer winding explicitly. -/
theorem angle_covered (k : ℕ) (a : ℝ) :
    ∃ (r : ℕ) (_ : r < denominator k) (l : ℤ),
      |a - (gridAngle k r + 2 * (l : ℝ) * Real.pi)| ≤ Real.pi / denominator k := by
  let q := denominator k
  have hq : 0 < q := (positive_and_range k).1
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let x : ℝ := -a * q / (2 * Real.pi)
  let j : ℤ := ⌊x + 1 / 2⌋
  let r : ℕ := (j % (q : ℤ)).toNat
  have hrZ : (r : ℤ) = j % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqZ))
  have hr : r < q := by
    exact_mod_cast (show (r : ℤ) < q by rw [hrZ]; exact Int.emod_lt_of_pos _ hqZ)
  have hjZ : (r : ℤ) + (q : ℤ) * (j / (q : ℤ)) = j := by
    rw [hrZ]
    exact Int.emod_add_mul_ediv _ _
  have hjR : (r : ℝ) + (q : ℝ) * ((j / (q : ℤ) : ℤ) : ℝ) = (j : ℝ) := by
    exact_mod_cast hjZ
  refine ⟨r, hr, -(j / (q : ℤ)), ?_⟩
  have hlo : (j : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hhi : x + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have he : a - (gridAngle k r + 2 * ((-(j / (q : ℤ)) : ℤ) : ℝ) * Real.pi) =
      (2 * Real.pi / q) * ((j : ℝ) - x) := by
    dsimp [gridAngle, x, q] at *
    push_cast
    field_simp
    linear_combination 2 * Real.pi * hjR
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / q)]
  have hj : |(j : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (2 * Real.pi / q) * |(j : ℝ) - x| ≤ (2 * Real.pi / q) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = Real.pi / denominator k := by dsimp [q]; ring

/-- The winding phases belong to the two signs that a finite scorer can enumerate. -/
theorem windingPhase_sign (l : ℤ) : windingPhase l = 1 ∨ windingPhase l = -1 := by
  simp only [windingPhase, neg_one_zpow_eq_ite]
  split <;> simp

/-- A mesh axis covers any angle, with a phase in {1,-1}. -/
theorem axes_covered (k : ℕ) (a : ℝ) :
    ∃ (r : ℕ) (_ : r < denominator k) (l : ℤ),
      ‖relabelGate boolEquivFin2 (qubitEulerPhase a) - windingPhase l • gridZ k r‖ ≤
          Real.pi / denominator k / 2 ∧
      ‖relabelGate boolEquivFin2 (qubitEulerRotation a) - windingPhase l • gridY k r‖ ≤
          Real.pi / denominator k := by
  obtain ⟨r, hr, l, hl⟩ := angle_covered k a
  refine ⟨r, hr, l, ?_, ?_⟩
  · have h := phase_lipschitz a (gridAngle k r + 2 * (l : ℝ) * Real.pi)
    rw [phase_winding] at h
    change ‖relabelGate boolEquivFin2 (qubitEulerPhase a) -
      windingPhase l • relabelGate boolEquivFin2 (qubitEulerPhase (gridAngle k r))‖ ≤ _
    rw [← relabel_smul, l2_norm_relabelGate_sub]
    exact h.trans (div_le_div_of_nonneg_right hl (by norm_num))
  · have h := rotation_lipschitz a (gridAngle k r + 2 * (l : ℝ) * Real.pi)
    rw [rotation_winding] at h
    change ‖relabelGate boolEquivFin2 (qubitEulerRotation a) -
      windingPhase l • relabelGate boolEquivFin2 (qubitEulerRotation (gridAngle k r))‖ ≤ _
    rw [← relabel_smul, l2_norm_relabelGate_sub]
    exact h.trans hl

/-- Determinant-one targets have an exact three-angle decomposition with no
additional arbitrary global phase. The angles occur only inside the proof. -/
theorem su2_euler (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    ∃ (a b c : ℝ), U = relabelGate boolEquivFin2
      (qubitEulerPhase a * qubitEulerRotation b * qubitEulerPhase c) := by
  let V := relabelGate boolEquivFin2.symm U
  have hV : V ∈ Matrix.unitaryGroup Bool ℂ := (relabelGate_mem_unitaryGroup _ _).mpr hU
  have hdetV : V.det = 1 := by simpa [V, relabelGate, Matrix.det_reindex_self] using hdet
  let p := knownQubitAnglesOfUnitary V
  have hp : p.delta = 0 := by simp [p, knownQubitAnglesOfUnitary, hdetV]
  have he := (knownQubitEuler_explicit_angles_cover_unitaries V hV).1
  change knownQubitUnitary p = V at he
  simp only [knownQubitUnitary, hp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at he
  refine ⟨p.alpha, p.theta, p.beta, ?_⟩
  rw [he]
  exact (relabelGate_symm boolEquivFin2.symm U).symm

/-- Every SU(2) matrix has a point in the finite q^3 ZYZ mesh at projective
spectral distance at most 2*pi/q. Only a sign is needed as the phase. -/
theorem grid_covers_su2 (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖U - c • gridMesh k r s t‖ ≤ 2 * Real.pi / denominator k := by
  obtain ⟨a, b, d, he⟩ := su2_euler U hU hdet
  obtain ⟨r, hr, lr, hzr, _⟩ := axes_covered k a
  obtain ⟨s, hs, ls, _, hys⟩ := axes_covered k b
  obtain ⟨t, ht, lt, hzt, _⟩ := axes_covered k d
  let c := windingPhase lr * windingPhase ls * windingPhase lt
  refine ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, c, ?_, ?_⟩
  · rcases windingPhase_sign lr with h | h <;>
      rcases windingPhase_sign ls with h' | h' <;>
      rcases windingPhase_sign lt with h'' | h'' <;> simp [c, h, h', h'']
  · have h := triple_product_error
      (relabelGate boolEquivFin2 (qubitEulerPhase a))
      (relabelGate boolEquivFin2 (qubitEulerRotation b))
      (relabelGate boolEquivFin2 (qubitEulerPhase d))
      (windingPhase lr • gridZ k r) (windingPhase ls • gridY k s) (windingPhase lt • gridZ k t)
      ((relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerPhase_unitary _))
      ((relabelGate_mem_unitaryGroup _ _).mpr (qubitEulerRotation_unitary _))
      (smul_mem_unitaryGroup (windingPhase_norm ls) (gridY_unitary k s))
      (smul_mem_unitaryGroup (windingPhase_norm lt) (gridZ_unitary k t))
    rw [triple_smul, ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, ← he] at h
    change ‖U - c • gridMesh k r s t‖ ≤ _ at h
    have hb := add_le_add (add_le_add hzr hys) hzt
    convert h.trans hb using 1
    ring

theorem meshPhase_sign (k r s t : ℕ) : meshPhase k r s t = 1 ∨ meshPhase k r s t = -1 := by
  rcases windingPhase_sign (-meshWinding k r) with h | h <;>
    rcases windingPhase_sign (-meshWinding k s) with h' | h' <;>
    rcases windingPhase_sign (-meshWinding k t) with h'' | h'' <;>
    simp [meshPhase, axisPhase, h, h', h'']

/-- The actual finite opcode candidates cover every SU(2) target. This is an
existence theorem inside a finite family, not yet a certified numerical selector. -/
theorem meshCodes_cover_su2 (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖oneWordMatrix (meshCodes k r s t) - c • U‖ < 6 * Real.pi / denominator k := by
  obtain ⟨r, s, t, c, hc, hcover⟩ := grid_covers_su2 k U hU hdet
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  let m := meshPhase k r s t
  have hmn : ‖m‖ = 1 := meshPhase_norm k r s t
  have hmc : ‖m * c‖ = 1 := by rw [norm_mul, hmn, hcn, one_mul]
  have hscale : (m * c) • (c • gridMesh k r s t) = m • gridMesh k r s t := by
    rw [smul_smul, mul_assoc, hcc, mul_one]
  have htarget : ‖m • gridMesh k r s t - (m * c) • U‖ ≤ 2 * Real.pi / denominator k := by
    rw [← hscale, ← smul_sub, norm_smul, hmc, one_mul, norm_sub_rev]
    exact hcover
  refine ⟨r, s, t, m * c, ?_, ?_⟩
  · rcases meshPhase_sign k r s t with h | h <;>
      rcases hc with h' | h' <;> simp [m, h, h']
  · have h := norm_sub_le_norm_sub_add_norm_sub (oneWordMatrix (meshCodes k r s t))
      (m • gridMesh k r s t) ((m * c) • U)
    have hb := add_lt_add_of_lt_of_le (meshCodes_projective k r s t).2 htarget
    convert h.trans_lt hb using 1
    ring

/-- At the already fixed rational precision, a candidate has the requested
local macro error and the existing explicit primitive-word length bound. -/
theorem precision_covers_su2 (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    let k := precisionIndex ζ
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖oneWordMatrix (meshCodes k r s t) - c • U‖ < (ζ : ℝ) ∧
      ((meshCodes k r s t).length : ℚ) < 288 / ζ := by
  intro k
  obtain ⟨r, s, t, c, hc, he⟩ := meshCodes_cover_su2 k U hU hdet
  refine ⟨r, s, t, c, hc, he.trans ?_, meshCodes_precision_length ζ hζ hζ1 r s t⟩
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
  have hs : (32 : ℝ) ≤ (denominator k : ℝ) * (ζ : ℝ) := by
    exact_mod_cast (precision_scale ζ hζ hζ1).1
  apply (div_lt_iff₀ hq).mpr
  linarith [Real.pi_lt_four]

/-- The same finite family covers a physical local macro on an arbitrary
normalized whole-register input, including entangled spectators. -/
theorem precision_wire_density {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    ∃ (r s t : Fin (denominator k)),
      (outerProduct (Run 1 (fixedCircuit (onWire w (meshCodes k r s t))) ψ) -
        outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) := by
  intro k
  obtain ⟨r, s, t, c, hc, he, _⟩ := precision_covers_su2 ζ hζ hζ1 U hU hdet
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  refine ⟨r, s, t, ?_⟩
  rw [run_onWire]
  have h := UPMDensityError.projective_output_traceNorm
    (MatchingAugmentedSDP.embedOneQubit w (oneWordMatrix (meshCodes k r s t)))
    (MatchingAugmentedSDP.embedOneQubit w U)
    (embedOneQubit_unitary _ _ (oneWordMatrix_unitary _))
    (embedOneQubit_unitary _ _ hU) c hcn ψ hψ
  rw [← embedOneQubit_smul, embedOneQubit_norm_error] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left he (by norm_num))

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoverage
