module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupCompile
public import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Termination of exact rational G14 rotation search

The Public Solovay–Kitaev existence result provides a witness for termination.
The executable search still enumerates words. Its output length is a separate
quantity from the time taken to find it.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.GateVocab (relabelGate_mem_unitaryGroup)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UnbiasedBases.ThreeBasis (su2Set)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

private noncomputable def halfCos (x : ℚ) : ℝ := (1 - (x : ℝ) ^ 2) / (1 + (x : ℝ) ^ 2)
private noncomputable def halfSin (x : ℚ) : ℝ := (2 * (x : ℝ)) / (1 + (x : ℝ) ^ 2)

/-- The rational Cayley half target lies on the real unit circle. -/
private theorem half_circle (x : ℚ) : halfCos x ^ 2 + halfSin x ^ 2 = 1 := by
  unfold halfCos halfSin
  field_simp
  ring

/-- The real two-dimensional rotation with a unit column is unitary. -/
theorem circle_rotation_unitary (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    rotation a b ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hd : (a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ) = 1 := by simpa [pow_two] using hc
  ext i j
  cases i <;> cases j <;>
    simp [rotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.conj_ofReal, hd, add_comm, mul_comm]

/-- Reindexing a real circle rotation gives a matrix in the Public SU(2) domain. -/
theorem circle_rotation_su2 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    relabelGate boolEquivFin2 (rotation a b) ∈ su2Set := by
  refine ⟨(relabelGate_mem_unitaryGroup boolEquivFin2 _).2
    (circle_rotation_unitary a b h), ?_⟩
  rw [Matrix.det_fin_two]
  change (a : ℂ) * (a : ℂ) - (-(b : ℂ)) * (b : ℂ) = 1
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  linear_combination hc

/-- Inserting a real rotation core into the active commutator doubles its angle. -/
theorem active_rotation_square (a b : ℝ) :
    activeRotation (rotation a b) = rotation (a ^ 2 - b ^ 2) (2 * a * b) := by
  have hflip : PauliX * (rotation a b)ᴴ * PauliX = rotation a b := by
    ext i j
    cases i <;> cases j <;>
      simp [rotation, PauliX, permMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hsq : rotation a b * rotation a b = rotation (a ^ 2 - b ^ 2) (2 * a * b) := by
    ext i j
    cases i <;> cases j <;>
      simp [rotation, Matrix.mul_apply, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_pow] <;> ring
  change rotation a b * PauliX * (rotation a b)ᴴ * PauliX = _
  rw [show rotation a b * PauliX * (rotation a b)ᴴ * PauliX =
    rotation a b * (PauliX * (rotation a b)ᴴ * PauliX) by simp [mul_assoc], hflip, hsq]

/-- The doubled rational target is the exact active commutator of the Cayley half rotation. -/
private theorem half_active (x : ℚ) :
    activeRotation (rotation (halfCos x) (halfSin x)) =
      rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
        ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ)) := by
  rw [active_rotation_square]
  congr 1 <;>
    simp only [halfCos, halfSin, doubledCayleyCos, doubledCayleySin, doubledCayleyDen,
      Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] <;>
    field_simp <;> ring

/-- Projecting the image of a basis vector onto one coordinate bounds an entry by the
induced Euclidean operator norm. -/
private theorem entry_le_opNorm {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ I := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v]
  have he : (A.toEuclideanLin v) i = A i j := by
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  rw [← he, Matrix.l2_opNorm_def]
  exact (PiLp.norm_apply_le _ i).trans
    (by simpa [hv] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm v)

/-- An operator-norm approximation to the Cayley half target proves that the
existing executable rational overlap certificate accepts. -/
private theorem cayley_certificate_of_half_approx (x ε : ℚ) (w : List (Fin 3))
    (h : ‖relabelGate boolEquivFin2 (rotation (halfCos x) (halfSin x)) -
      ctEval w‖ ≤ (ε : ℝ) ^ 2 / 8) :
    rotationCertificate (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) ε w = true := by
  let c : ℝ := doubledCayleyCos x
  let s : ℝ := doubledCayleySin x
  let d : ℝ := doubledCayleyDen x
  let U := rotation (halfCos x) (halfSin x)
  let V := coreMatrix (searchWordCore w)
  let A := searchActiveBlock w
  have hd : 0 < d := by
    dsimp [d, doubledCayleyDen]
    positivity
  have hu : U ∈ Matrix.unitaryGroup Bool ℂ := circle_rotation_unitary _ _ (half_circle x)
  have hv : V ∈ Matrix.unitaryGroup Bool ℂ := core_matrix_unitary _
  have hV : ‖V - U‖ ≤ (ε : ℝ) ^ 2 / 8 := by
    rw [show V = relabelGate boolEquivFin2.symm (ctEval w) from search_word_matrix w,
      ← relabelGate_relabelGate boolEquivFin2 U, l2_norm_relabelGate_sub, norm_sub_rev]
    exact h
  have hb : ‖activeRotation V - rotation (c / d) (s / d)‖ ≤ (ε : ℝ) ^ 2 / 4 := by
    have hact := active_rotation_error U V hu hv
    rw [show activeRotation U = rotation (c / d) (s / d) from half_active x] at hact
    linarith
  have ha0 : (activeRotation V) false false = A 0 0 := by
    rw [show activeRotation V = relabelGate boolEquivFin2.symm A from search_active_matrix w]
    rfl
  have ha1 : (activeRotation V) true false = A 1 0 := by
    rw [show activeRotation V = relabelGate boolEquivFin2.symm A from search_active_matrix w]
    rfl
  have h0 := (RCLike.abs_re_le_norm
    ((activeRotation V - rotation (c / d) (s / d)) false false)).trans
    ((entry_le_opNorm _ false false).trans hb)
  have h1 := (RCLike.abs_re_le_norm
    ((activeRotation V - rotation (c / d) (s / d)) true false)).trans
    ((entry_le_opNorm _ true false).trans hb)
  have h0' : |(A 0 0).re - c / d| ≤ (ε : ℝ) ^ 2 / 4 := by
    simpa [Matrix.sub_apply, ha0, rotation] using h0
  have h1' : |(A 1 0).re - s / d| ≤ (ε : ℝ) ^ 2 / 4 := by
    simpa [Matrix.sub_apply, ha1, rotation] using h1
  have hcircle : c ^ 2 + s ^ 2 = d ^ 2 := by
    dsimp only [c, s, d]
    exact_mod_cast doubled_cayley_circle x
  have hc : |c| ≤ d := (sq_le_sq₀ (abs_nonneg _) hd.le).mp (by
    rw [sq_abs]
    nlinarith [sq_nonneg s])
  have hs : |s| ≤ d := (sq_le_sq₀ (abs_nonneg _) hd.le).mp (by
    rw [sq_abs]
    nlinarith [sq_nonneg c])
  have her (y e : ℝ) (hy : |y| ≤ d) (he : |e| ≤ (ε : ℝ) ^ 2 / 4) :
      -(d * ((ε : ℝ) ^ 2 / 4)) ≤ y * e := by
    have hprod : |y * e| ≤ d * ((ε : ℝ) ^ 2 / 4) := by
      rw [abs_mul]
      gcongr
    exact (abs_le.mp hprod).1
  have hsum : c * (c / d) + s * (s / d) = d := by
    field_simp
    nlinarith
  have he0 := her c ((A 0 0).re - c / d) hc h0'
  have he1 := her s ((A 1 0).re - s / d) hs h1'
  apply (rotationCertificate_iff_overlap _ _ _ _ _).2
  change d * (2 - (ε : ℝ) ^ 2) ≤ 2 * (c * (A 0 0).re + s * (A 1 0).re)
  linarith [he0, he1, hsum]

/-- A uniform quartic depth suffices for the exact native search at every rational Cayley
target and every binary precision. This bounds the shortest certified word length. -/
theorem cayley_certificate_uniform_depth :
    ∃ C : ℕ, ∀ (x : ℚ) (bits : ℕ), ∃ w : List (Fin 3),
      rotationCertificate (doubledCayleyCos x) (doubledCayleySin x)
        (doubledCayleyDen x) (1 / (2 : ℚ) ^ bits) w = true ∧
      w.length ≤ C * (bits + 1) ^ 4 := by
  obtain ⟨K, e, hK, he, hsynth⟩ := exists_word_approx_polylog
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨Nat.ceil K * (p + 5) ^ 4, ?_⟩
  intro x bits
  let z := 2 * bits + 3 + p
  let δ : ℝ := (1 / 2) ^ z
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδe : δ ≤ e := by
    dsimp only [δ, z]
    rw [pow_add]
    exact (mul_le_of_le_one_left (pow_nonneg (by norm_num) _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hp.le
  obtain ⟨w, hw, hlen⟩ := hsynth δ hδ0 hδe _ (circle_rotation_su2 _ _ (half_circle x))
  refine ⟨w, cayley_certificate_of_half_approx x _ w (hw.trans ?_), ?_⟩
  · have hpow : ((1 / 2 : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have htol : δ ≤ (1 / 2 : ℝ) ^ (2 * bits + 3) := by
      dsimp only [δ, z]
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) hpow
    convert htol using 1
    push_cast
    rw [pow_add, mul_comm 2 bits, pow_mul]
    norm_num [div_pow]
    ring
  · have hl : Real.log δ⁻¹ ≤ (z : ℝ) := by
      dsimp only [δ]
      rw [← inv_pow]
      norm_num only [one_div, inv_inv]
      rw [Real.log_pow]
      have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog
    have hl0 : 0 ≤ Real.log δ⁻¹ := by
      apply Real.log_nonneg
      exact (one_le_inv₀ hδ0).mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hz : (z : ℝ) ≤ (((p + 5) * (bits + 1) : ℕ) : ℝ) := by
      dsimp only [z]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) bits)]
    have hb : (1 : ℝ) ≤ (((p + 5) * (bits + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < (p + 5) * (bits + 1))
    have hp1 := Real.rpow_le_rpow hl0 (hl.trans hz) skExponent_pos.le
    have hp2 := Real.rpow_le_rpow_of_exponent_le hb (le_of_lt skExponent_lt_four)
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hp2
    have hh := hlen.trans (mul_le_mul_of_nonneg_left (hp1.trans hp2) hK.le)
    have hc : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil _
    have hbound := hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] using hbound :
      (w.length : ℝ) ≤ ((Nat.ceil K * (p + 5) ^ 4 * (bits + 1) ^ 4 : ℕ) : ℝ))

/-- At every sufficiently large bounded-search depth the actual executable
rotation returns a paired word, for all rational inputs. -/
theorem bounded_rotation_uniform_total :
    ∃ C : ℕ, ∀ (q : ℚ) (bits depth c t : ℕ), C * (bits + 1) ^ 4 ≤ depth →
      (boundedRotation q bits depth c t).isSome = true := by
  obtain ⟨C, hC⟩ := cayley_certificate_uniform_depth
  refine ⟨C, ?_⟩
  intro q bits depth c t hd
  let x := (bisectHalfTangent q bits).1
  let eps : ℚ := 1 / (2 : ℚ) ^ bits
  obtain ⟨w, hw, hlen⟩ := hC x bits
  have hn : findCertifiedRotation (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) eps depth ≠ none := by
    intro he
    have hf := (findCertifiedRotation_none_iff _ _ _ _ _).1 he w (hlen.trans hd)
    rw [hw] at hf
    contradiction
  by_cases hq : q = 0
  · simp [boundedRotation, hq]
  · simpa [boundedRotation, hq, x, eps, Option.isSome_iff_ne_none] using hn

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
