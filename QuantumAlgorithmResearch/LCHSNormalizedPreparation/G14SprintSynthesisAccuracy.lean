module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesis
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Operator-norm accuracy of the actual exact-test word -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.GateVocabulary.GateVocab (relabelGate_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UnbiasedBases.ThreeBasis (su2Set)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit (conjTranspose_mem_unitaryGroup)

/-- The Pauli-X permutation used by the exact verifier is unitary with determinant minus one. -/
private theorem searchPauliX_props :
    searchPauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ searchPauliX.det = -1 := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [searchPauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · norm_num [searchPauliX, Matrix.det_fin_two]

/-- A product of the paired word and its adjoint has determinant one, including the
two Pauli-X factors, even if the core word itself carries a nontrivial phase. -/
private theorem searchActive_su2 (w : List (Fin 3)) : searchActiveBlock w ∈ su2Set := by
  let V := ctEval w
  have hv : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply (relabelGate_mem_unitaryGroup boolEquivFin2.symm _).1
    rw [← search_word_matrix]
    exact core_matrix_unitary _
  have hvd : Vᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := conjTranspose_mem_unitaryGroup hv
  obtain ⟨hx, hd⟩ := searchPauliX_props
  refine ⟨mul_mem (mul_mem (mul_mem hv hx) hvd) hx, ?_⟩
  change (V * searchPauliX * Vᴴ * searchPauliX).det = 1
  have hprod := congrArg Matrix.det (Unitary.star_mul_self_of_mem hv)
  rw [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_one] at hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hd]
  calc
    V.det * (-1) * Vᴴ.det * (-1) = Vᴴ.det * V.det := by ring
    _ = 1 := hprod

/-- The exact Boolean overlap test is equivalent to the phase-fixed induced Euclidean
operator-norm error bound, with no loss of tolerance. -/
theorem rotationCertificate_iff_operator_approx (c s d ε : ℚ) (hd : 0 < d)
    (hcircle : c ^ 2 + s ^ 2 = d ^ 2) (hε : 0 ≤ ε) (w : List (Fin 3)) :
    rotationCertificate c s d ε w = true ↔
      ‖searchActiveBlock w -
        relabelGate boolEquivFin2 (rotation ((c : ℝ) / (d : ℝ)) ((s : ℝ) / (d : ℝ)))‖ ≤
          (ε : ℝ) := by
  let C : ℝ := (c : ℝ) / (d : ℝ)
  let S : ℝ := (s : ℝ) / (d : ℝ)
  let D : ℝ := d
  let R := relabelGate boolEquivFin2 (rotation C S)
  let A := searchActiveBlock w
  let W := Rᴴ * A
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast hd
  have hc : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 = D ^ 2 := by
    dsimp only [D]
    exact_mod_cast hcircle
  have hcs : C ^ 2 + S ^ 2 = 1 := by
    change ((c : ℝ) / D) ^ 2 + ((s : ℝ) / D) ^ 2 = 1
    field_simp
    exact hc
  have hR : R ∈ su2Set := circle_rotation_su2 C S hcs
  have hA : A ∈ su2Set := searchActive_su2 w
  have hRd : Rᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := conjTranspose_mem_unitaryGroup hR.1
  have hunit : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := mul_mem hRd hA.1
  have hdet : W.det = 1 := by
    dsimp only [W]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hR.2, hA.2]
    simp
  obtain ⟨α, β, γ, κ, hquat, hW⟩ := exists_su2_of_det_one hunit hdet
  have hre : (W 0 0).re = α := by
    rw [hW]
    simp [su2, Complex.mul_re]
  have hp : Rᴴ * (A - R) = W - 1 := by
    rw [mul_sub]
    congr 1
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hR.1
  have hn : ‖A - R‖ = Real.sqrt (2 - 2 * α) := by
    rw [← CStarRing.norm_mem_unitary_mul _ hRd, hp, hW, norm_su2_sub_one hquat]
  have hdot : α = C * (A 0 0).re + S * (A 1 0).re := by
    rw [← hre]
    simp [W, R, relabelGate, rotation, boolEquivFin2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.mul_re]
  have hscale : D * α = (c : ℝ) * (A 0 0).re + (s : ℝ) * (A 1 0).re := by
    rw [hdot]
    change D * ((↑c / D) * (A 0 0).re + (↑s / D) * (A 1 0).re) = _
    field_simp
  have he : 0 ≤ (ε : ℝ) := by exact_mod_cast hε
  rw [rotationCertificate_iff_overlap]
  change D * (2 - (ε : ℝ) ^ 2) ≤ 2 * ((c : ℝ) * (A 0 0).re + (s : ℝ) * (A 1 0).re) ↔
    ‖A - R‖ ≤ (ε : ℝ)
  rw [← hscale, hn, Real.sqrt_le_iff, and_iff_right he,
    show 2 * (D * α) = D * (2 * α) by ring, mul_le_mul_iff_of_pos_left hD]
  constructor <;> intro h <;> linarith only [h]

/-- The actual two-wire output is identity on the inactive branch and achieves the
requested precision against the doubled Cayley target used by its verifier. -/
theorem bounded_rotation_cayley_error (q : ℚ) (hq : q ≠ 0) (bits depth : ℕ)
    (word : List FiniteGateCode) (h : boundedRotation q bits depth 0 1 = some word) :
    ∃ A : Matrix Bool Bool ℂ,
      let x := (bisectHalfTangent q bits).1
      relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 word) =
        select (fun b : Bool => if b then A else 1) ∧
      ‖A - rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
        ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ))‖ ≤ 1 / (2 : ℝ) ^ bits := by
  obtain ⟨v, hv, hmatrix⟩ := bounded_rotation_two_wire q hq bits depth word h
  refine ⟨relabelGate boolEquivFin2.symm (searchActiveBlock v), hmatrix, ?_⟩
  let x := (bisectHalfTangent q bits).1
  let R := rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
    ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ))
  change ‖relabelGate boolEquivFin2.symm (searchActiveBlock v) - R‖ ≤ _
  rw [← relabelGate_relabelGate boolEquivFin2 R, l2_norm_relabelGate_sub]
  have hd : 0 < doubledCayleyDen x := by unfold doubledCayleyDen; positivity
  have hh := (rotationCertificate_iff_operator_approx _ _ _ _ hd
    (doubled_cayley_circle x) (by positivity) v).1 hv
  simpa [R, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hh

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
