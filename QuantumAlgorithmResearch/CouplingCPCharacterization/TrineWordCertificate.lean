import QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWordCore
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Exact arithmetic certificate for the literal trine word

A four-rational representation of `Q(sqrt 2,i)` evaluates the actual H/T
letters. The final small coefficients are checked by exact computation, then
20-bit rational root enclosures bound the operator norm. No approximation
oracle, arbitrary gate macro, or floating-point assertion is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Exact coefficient data: `(a+b sqrt 2)+i(c+d sqrt 2)`. -/
private structure ExactEntry where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

private def entryAdd (x y : ExactEntry) : ExactEntry :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩

private def entryNeg (x : ExactEntry) : ExactEntry := ⟨-x.a,-x.b,-x.c,-x.d⟩

/-- Multiplication by `sqrt 2 / 2`. -/
private def entryH (x : ExactEntry) : ExactEntry := ⟨x.b,x.a/2,x.d,x.c/2⟩

/-- Multiplication by `exp(i pi/4)`. -/
private def entryT (x : ExactEntry) : ExactEntry :=
  ⟨x.b-x.d,(x.a-x.c)/2,x.b+x.d,(x.a+x.c)/2⟩

private noncomputable def entryValue (x : ExactEntry) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * (Real.sqrt 2 : ℂ) +
    ((x.c : ℂ) + (x.d : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I

private theorem entryAdd_value (x y : ExactEntry) :
    entryValue (entryAdd x y) = entryValue x + entryValue y := by
  simp [entryValue, entryAdd]
  ring

private theorem entryNeg_value (x : ExactEntry) :
    entryValue (entryNeg x) = -entryValue x := by
  simp [entryValue, entryNeg]
  ring

private theorem entryH_value (x : ExactEntry) :
    entryValue (entryH x) = ((Real.sqrt 2 : ℂ) / 2) * entryValue x := by
  simp [entryValue, entryH]
  ring_nf
  norm_num [sqrt2_sq]
  ring

private theorem entryT_value (x : ExactEntry) :
    entryValue (entryT x) =
      (((Real.sqrt 2 : ℂ) / 2) + ((Real.sqrt 2 : ℂ) / 2) * Complex.I) * entryValue x := by
  simp [entryValue, entryT]
  ring_nf
  norm_num [sqrt2_sq, Complex.I_sq]
  ring

/-- A materialized four-entry matrix, so exact evaluation does not duplicate matrix functions. -/
private structure ExactMatrix where
  aa : ExactEntry
  ab : ExactEntry
  ba : ExactEntry
  bb : ExactEntry
  deriving DecidableEq

private def exactOne : ExactMatrix :=
  ⟨⟨1,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩

private def exactStep (A : ExactMatrix) (letter : Bool) : ExactMatrix :=
  if letter then ⟨A.aa,A.ab,entryT A.ba,entryT A.bb⟩
  else ⟨entryH (entryAdd A.aa A.ba),entryH (entryAdd A.ab A.bb),
    entryH (entryAdd A.aa (entryNeg A.ba)),entryH (entryAdd A.ab (entryNeg A.bb))⟩

private noncomputable def exactMatrixValue (A : ExactMatrix) : Matrix Bool Bool ℂ :=
  fun i j => match i,j with
  | false,false => entryValue A.aa
  | false,true => entryValue A.ab
  | true,false => entryValue A.ba
  | true,true => entryValue A.bb

private theorem sqrt_two_inverse : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have hsq := sqrt2_sq
    rw [h] at hsq
    norm_num at hsq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * 2 =
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
        rw [← pow_two, sqrt2_sq]
    _ = (Real.sqrt 2 : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem t_phase_value :
    Complex.exp (((Real.pi : ℂ) / 4) * Complex.I) =
      (Real.sqrt 2 : ℂ) / 2 + ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by
  have h := Complex.exp_ofReal_mul_I (Real.pi / 4)
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  exact h

private theorem exactStep_value (A : ExactMatrix) (letter : Bool) :
    exactMatrixValue (exactStep A letter) = letterMatrix letter * exactMatrixValue A := by
  ext i j
  cases letter <;> cases i <;> cases j <;>
    simp [exactStep, exactMatrixValue, letterMatrix, Hadamard, tGate, Rz,
      Matrix.mul_apply, entryH_value, entryT_value,
      entryAdd_value, entryNeg_value, sqrt_two_inverse, t_phase_value] <;> ring

private theorem exactOne_value : exactMatrixValue exactOne = 1 := by
  ext i j
  cases i <;> cases j <;> norm_num [exactMatrixValue, exactOne, entryValue]

private theorem exactFold_value (word : List Bool) (A : ExactMatrix) :
    exactMatrixValue (word.foldl exactStep A) =
      word.foldl (fun M l => letterMatrix l * M) (exactMatrixValue A) := by
  induction word generalizing A with
  | nil => rfl
  | cons l word ih =>
    simp only [List.foldl_cons, ih, exactStep_value]

/-- Exact output of the finite coefficient computation. -/
private def exactTrine : ExactMatrix :=
  ⟨⟨-59/1024,101/256,-27/1024,19/1024⟩,
   ⟨-567/1024,-113/512,-383/1024,271/1024⟩,
   ⟨567/1024,113/512,-383/1024,271/1024⟩,
   ⟨-59/1024,101/256,27/1024,-19/1024⟩⟩

private theorem exactTrine_checked : trineWord.foldl exactStep exactOne = exactTrine := by
  decide +kernel

/-- The literal word, not an assumed matrix approximation, has these exact coefficients. -/
private theorem trine_matrix_exact : wordMatrix trineWord = exactMatrixValue exactTrine := by
  have h := exactFold_value trineWord exactOne
  rw [exactTrine_checked, exactOne_value] at h
  exact h.symm

private noncomputable def quaternionMatrix (a b c d : ℝ) : Matrix Bool Bool ℂ :=
  fun i j => match i,j with
  | false,false => (a : ℂ) + (b : ℂ)*Complex.I
  | false,true => (c : ℂ) + (d : ℂ)*Complex.I
  | true,false => -(c : ℂ) + (d : ℂ)*Complex.I
  | true,true => (a : ℂ) - (b : ℂ)*Complex.I

private theorem quaternionMatrix_square (a b c d : ℝ) :
    (quaternionMatrix a b c d).conjTranspose * quaternionMatrix a b c d =
      ((a^2+b^2+c^2+d^2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.conj_I] <;> ring_nf <;>
    norm_num [Complex.I_sq] <;> ring

private theorem quaternionMatrix_norm_le (a b c d r : ℝ) (hr : 0 ≤ r)
    (h : a^2+b^2+c^2+d^2 ≤ r^2) : ‖quaternionMatrix a b c d‖ ≤ r := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (quaternionMatrix a b c d)
  rw [quaternionMatrix_square, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hs
  nlinarith [norm_nonneg (quaternionMatrix a b c d)]

private theorem sqrt_two_interval :
    (1482910 / 1048576 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1482911 / 1048576 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem sqrt_three_interval :
    (1816186 / 1048576 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1816187 / 1048576 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private noncomputable def residualA : ℝ := (-571 + 404 * Real.sqrt 2) / 1024
private noncomputable def residualB : ℝ := (-27 + 19 * Real.sqrt 2) / 1024
private noncomputable def residualC : ℝ := (-567 - 226 * Real.sqrt 2 + 512 * Real.sqrt 3) / 1024
private noncomputable def residualD : ℝ := (-383 + 271 * Real.sqrt 2) / 1024

private theorem trine_residual :
    wordMatrix trineWord - trineTarget =
      quaternionMatrix residualA residualB residualC residualD := by
  rw [trine_matrix_exact]
  ext i j
  cases i <;> cases j <;>
    simp [exactMatrixValue, exactTrine, entryValue, trineTarget, quaternionMatrix,
      residualA, residualB, residualC, residualD] <;> ring

private theorem residual_bounds :
    |residualA| ≤ (1 / 2048 : ℝ) ∧ |residualB| ≤ (1 / 2048 : ℝ) ∧
    |residualC| ≤ (1 / 2048 : ℝ) ∧ |residualD| ≤ (1 / 2048 : ℝ) := by
  obtain ⟨h2l,h2u⟩ := sqrt_two_interval
  obtain ⟨h3l,h3u⟩ := sqrt_three_interval
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply abs_le.mpr
  · constructor <;> dsimp [residualA] <;> linarith
  · constructor <;> dsimp [residualB] <;> linarith
  · constructor <;> dsimp [residualC] <;> linarith
  · constructor <;> dsimp [residualD] <;> linarith

/-- Certified L2 operator error of the actual 92-letter H/T word. -/
theorem trine_word_error : ‖wordMatrix trineWord - trineTarget‖ ≤ (1 / 1024 : ℝ) := by
  rw [trine_residual]
  apply quaternionMatrix_norm_le _ _ _ _ _ (by norm_num)
  obtain ⟨ha,hb,hc,hd⟩ := residual_bounds
  have sqbound (x : ℝ) (hx : |x| ≤ (1 / 2048 : ℝ)) :
      x^2 ≤ (1 / 2048 : ℝ)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1/2048)).mpr hx
    simpa only [sq_abs] using h
  have ha' := sqbound residualA ha
  have hb' := sqbound residualB hb
  have hc' := sqbound residualC hc
  have hd' := sqbound residualD hd
  linarith

/-- Full frozen certificate endpoint, without importing the research contract. -/
theorem certificate_endpoint :
    trineWord.length = 92 ∧ ‖wordMatrix trineWord - trineTarget‖ ≤ (1 / 1024 : ℝ) := by
  exact ⟨by decide, trine_word_error⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
