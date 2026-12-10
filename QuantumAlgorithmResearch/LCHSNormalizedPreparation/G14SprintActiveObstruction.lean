module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstructionBridge
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisBisection
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The paired active block is the probability that the certificate controls

The sprint compiler does not test the first-column probability `q(V)` of the core `V = ctEval w`
that `G14SprintObstruction` bounds.  It tests the paired active block `A = V X V* X` against the
rational rotation `(c, s) / d` that the bisection produces.  This module closes the gap between
the Boolean certificate and the dyadic length bound on the quantity that the certificate does
control: the label-one probability `p(A) = |A 1 0|²` of the paired block.

## Main statements

* `active_probability_lower_bound`: `p(A)` of a word of length `ℓ` stays at least `1 / (6 * 256 ^ ℓ)`
  from `1 / 3`; the paired block has twice the denominator exponent of the core.
* `rotationCertificate_active_probability`: an accepted word has `|p(A) - (s / d)²| ≤ 2 ε + ε²`.
* `critical_target_gap`: for the critical root probability `1 / 3`, the sine coordinate of the
  bisection target at `b` bits is within `(38 / 5) * 2 ^ (-b)` of `1 / 3`.
* `critical_findCertifiedRotation_obstruction`: an actual first hit of the critical search at
  precision `b` returns a word of length `ℓ` with `b < 6 + 8 ℓ` and forces at least
  `(3 ^ ℓ + 1) / 2` certificate tests, without any hypothesis on the returned word.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction

open Matrix
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup (doubledCayleyCos doubledCayleySin
  doubledCayleyDen doubled_cayley_circle bisectHalfTangent realDoubledCayleyCos
  realDoubledCayleyCos_rat bisectHalfTangent_bracket)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctEval)

/-! ### Integer coordinates of the paired block -/

/-- The scalar `1 / 2 ^ k`. -/
noncomputable def halfPow (k : ℕ) : ℂ := ((1 / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)

/-- The scalar is real. -/
theorem star_halfPow (k : ℕ) : star (halfPow k) = halfPow k := by
  simp [halfPow, RCLike.star_def, RCLike.conj_ofReal]

/-- Two factors of the scalar give the scalar of the doubled exponent. -/
theorem halfPow_mul_self (k : ℕ) : halfPow k * halfPow k = halfPow (2 * k) := by
  have hpow : (1 / ((2 ^ k : ℕ) : ℝ)) * (1 / ((2 ^ k : ℕ) : ℝ)) = 1 / (((2 ^ (2 * k)) : ℕ) : ℝ) := by
    rw [one_div_mul_one_div, ← Nat.cast_mul, ← pow_add, ← two_mul]
  unfold halfPow
  rw [← Complex.ofReal_mul, hpow]

/-- Pauli X in integer coordinates. -/
def xNF : Matrix (Fin 2) (Fin 2) NF :=
  Matrix.of fun a b => if a = b then (0, 0, 0, 0) else (1, 0, 0, 0)

/-- Evaluate an integer-coordinate matrix at the real number `t`. -/
noncomputable def evalC (t : ℝ) (M : Matrix (Fin 2) (Fin 2) NF) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => toC t (M a b)

/-- Matrix product in integer coordinates. -/
noncomputable def mulM (M N : Matrix (Fin 2) (Fin 2) NF) : Matrix (Fin 2) (Fin 2) NF :=
  Matrix.of fun a b => addNF (mulNF (M a 0) (N 0 b)) (mulNF (M a 1) (N 1 b))

/-- Conjugate transpose in integer coordinates. -/
noncomputable def starM (M : Matrix (Fin 2) (Fin 2) NF) : Matrix (Fin 2) (Fin 2) NF :=
  Matrix.of fun a b => conjNF (M b a)

/-- The paired active block of an integer-coordinate matrix. -/
noncomputable def activeM (M : Matrix (Fin 2) (Fin 2) NF) : Matrix (Fin 2) (Fin 2) NF :=
  mulM (mulM (mulM M xNF) (starM M)) xNF

/-- Evaluation is entrywise. -/
theorem evalC_apply (t : ℝ) (M : Matrix (Fin 2) (Fin 2) NF) (a b : Fin 2) :
    evalC t M a b = toC t (M a b) := rfl

/-- Evaluation turns the integer product into the matrix product. -/
theorem evalC_mul (t : ℝ) (ht : t ^ 2 = 2) (M N : Matrix (Fin 2) (Fin 2) NF) :
    evalC t (mulM M N) = evalC t M * evalC t N := by
  ext a b
  simp only [evalC_apply, mulM, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    toC_add, toC_mul t ht]

/-- Evaluation turns the integer adjoint into the conjugate transpose. -/
theorem evalC_starM (t : ℝ) (M : Matrix (Fin 2) (Fin 2) NF) :
    evalC t (starM M) = (evalC t M)ᴴ := by
  ext a b
  simp only [evalC_apply, starM, Matrix.of_apply, Matrix.conjTranspose_apply, toC_conj]

/-- Evaluation turns the integer Pauli X into the search's X. -/
theorem evalC_xNF (t : ℝ) : evalC t xNF = searchPauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [evalC_apply, xNF, toC, toR, searchPauliX]

/-- Evaluation turns the integer active block into the paired block. -/
theorem evalC_activeM (t : ℝ) (ht : t ^ 2 = 2) (M : Matrix (Fin 2) (Fin 2) NF) :
    evalC t (activeM M) = evalC t M * searchPauliX * (evalC t M)ᴴ * searchPauliX := by
  simp only [activeM, evalC_mul t ht, evalC_starM, evalC_xNF]

/-- The paired active block of a word, with `√2` replaced by `t`. -/
noncomputable def activeBlockE (t : ℝ) (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ctEvalE t w * searchPauliX * (ctEvalE t w)ᴴ * searchPauliX

/-- The Public paired block is the positive-square-root instance. -/
theorem searchActiveBlock_eq (w : List (Fin 3)) :
    searchActiveBlock w = activeBlockE (Real.sqrt 2) w := by
  simp only [searchActiveBlock, activeBlockE, ctEval_eq_ctEvalE]

/-- Scalar multiples pass through the paired block. -/
theorem active_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    (c • A) * searchPauliX * (c • A)ᴴ * searchPauliX =
      (c * star c) • (A * searchPauliX * Aᴴ * searchPauliX) := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm,
    mul_assoc]

/-- Pauli X is unitary. -/
theorem searchPauliX_mem_unitaryGroup : searchPauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [searchPauliX, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The adjoint of a unitary matrix is unitary. -/
theorem star_mem_unitaryGroup (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← Matrix.star_eq_conjTranspose]
  simp only [star_star]
  exact Matrix.mem_unitaryGroup_iff'.1 hU

/-- The paired block of a word is unitary for either sign of `t`. -/
theorem activeBlockE_mem_unitaryGroup (t : ℝ) (ht : t ^ 2 = 2) (w : List (Fin 3)) :
    activeBlockE t w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold activeBlockE
  apply Submonoid.mul_mem
  · apply Submonoid.mul_mem
    · apply Submonoid.mul_mem
      · exact ctEvalE_mem_unitaryGroup t ht w
      · exact searchPauliX_mem_unitaryGroup
    · exact star_mem_unitaryGroup _ (ctEvalE_mem_unitaryGroup t ht w)
  · exact searchPauliX_mem_unitaryGroup

/-- The Public paired block is unitary. -/
theorem searchActiveBlock_mem_unitaryGroup (w : List (Fin 3)) :
    searchActiveBlock w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [searchActiveBlock_eq]
  exact activeBlockE_mem_unitaryGroup (Real.sqrt 2) (Real.sq_sqrt (by norm_num)) w

/-- Every word has an integer-coordinate paired block with twice the denominator exponent of the
core, uniform in the sign of `√2`. -/
theorem activeBlockE_entries (w : List (Fin 3)) :
    ∃ P : Matrix (Fin 2) (Fin 2) NF, ∀ s : ℝ, s ^ 2 = 2 → ∀ a b : Fin 2,
      activeBlockE s w a b = toC s (P a b) / (((2 ^ (2 * w.length) : ℕ) : ℝ)) := by
  obtain ⟨M, hM⟩ := ctEvalE_entries w
  refine ⟨activeM M, fun s hs a b => ?_⟩
  have hscaled : ctEvalE s w = halfPow w.length • evalC s M := by
    ext i j
    simp only [Matrix.smul_apply, evalC_apply, smul_eq_mul, halfPow, one_div, Complex.ofReal_inv,
      ← div_eq_inv_mul, hM s hs i j]
  unfold activeBlockE
  rw [hscaled, active_smul, star_halfPow, halfPow_mul_self, ← evalC_activeM s hs]
  simp only [Matrix.smul_apply, evalC_apply, smul_eq_mul, halfPow, one_div, Complex.ofReal_inv,
    ← div_eq_inv_mul]

/-! ### The dyadic length bound for the paired block -/

/-- The label-one probability of the paired block of a Public word of length `ℓ` stays at least
`1 / (6 * 256 ^ ℓ)` from `1 / 3`. -/
theorem active_probability_lower_bound (w : List (Fin 3)) :
    1 / (6 * (((256 ^ w.length : ℕ) : ℝ)))
      ≤ |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - 1 / 3| := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hneg : (-Real.sqrt 2) ^ 2 = 2 := by
    rw [neg_sq]
    exact hsq
  obtain ⟨P, hP⟩ := activeBlockE_entries w
  have hpos : (Complex.normSq (searchActiveBlock w 1 0) : ℝ)
      = ((normNF (P 1 0)).1 + (normNF (P 1 0)).2 * Real.sqrt 2)
        / (((4 ^ (2 * w.length) : ℕ) : ℝ)) := by
    rw [searchActiveBlock_eq, hP (Real.sqrt 2) hsq 1 0]
    exact normSq_toC_div (Real.sqrt 2) hsq (P 1 0) (2 * w.length)
  have hconj : (Complex.normSq (activeBlockE (-Real.sqrt 2) w 1 0) : ℝ)
      = ((normNF (P 1 0)).1 + (normNF (P 1 0)).2 * (-Real.sqrt 2))
        / (((4 ^ (2 * w.length) : ℕ) : ℝ)) := by
    rw [hP (-Real.sqrt 2) hneg 1 0]
    exact normSq_toC_div (-Real.sqrt 2) hneg (P 1 0) (2 * w.length)
  have hu := unitary_column_norm (activeBlockE (-Real.sqrt 2) w)
    (activeBlockE_mem_unitaryGroup (-Real.sqrt 2) hneg w)
  rw [hconj] at hu
  have hnn : 0 ≤ (Complex.normSq (activeBlockE (-Real.sqrt 2) w 0 0) : ℝ) :=
    Complex.normSq_nonneg _
  have hcs : (((normNF (P 1 0)).1 : ℝ) - (normNF (P 1 0)).2 * Real.sqrt 2)
      / (((4 ^ (2 * w.length) : ℕ) : ℝ))
      = ((normNF (P 1 0)).1 + (normNF (P 1 0)).2 * (-Real.sqrt 2))
        / (((4 ^ (2 * w.length) : ℕ) : ℝ)) := by ring
  have hc0 : 0 ≤ (((normNF (P 1 0)).1 : ℝ) - (normNF (P 1 0)).2 * Real.sqrt 2)
      / (((4 ^ (2 * w.length) : ℕ) : ℝ)) := by
    rw [hcs, ← hconj]
    exact Complex.normSq_nonneg _
  have hc1 : (((normNF (P 1 0)).1 : ℝ) - (normNF (P 1 0)).2 * Real.sqrt 2)
      / (((4 ^ (2 * w.length) : ℕ) : ℝ)) ≤ 1 := by
    rw [hcs]
    have gen1 : ∀ x y : ℝ, x + y = 1 → 0 ≤ y → x ≤ 1 := by
      intro x y hxy hy
      linarith
    exact gen1 _ _ (by linarith) hnn
  have main := dyadic_target_lower_bound (Real.sqrt 2) hsq (normNF (P 1 0)).1 (normNF (P 1 0)).2
    (2 * w.length) hc0 hc1
  have hpowN : ((4 ^ (2 * w.length : ℕ) : ℕ)) ^ 2 = (256 : ℕ) ^ w.length := by
    rw [← pow_mul, show (256 : ℕ) = (4 : ℕ) ^ 4 by norm_num, ← pow_mul,
      show 2 * w.length * 2 = 4 * w.length from by ring]
  have hpow : ((((4 ^ (2 * w.length) : ℕ) : ℝ)) ^ 2) = ((256 ^ w.length : ℕ) : ℝ) := by
    exact_mod_cast hpowN
  rw [hpow] at main
  rw [hpos]
  exact main

/-! ### The Boolean certificate pins the label-one probability -/

/-- The real form of the bridge: a unit vector `(u, v)` and the real parts `(a, e)` of the two
entries of a unit column.  An overlap of at least `1 - ε² / 2` pins `e² + f²` to `v²`. -/
private theorem overlap_pins (a b e f u v ε : ℝ)
    (hcol : a * a + b * b + e * e + f * f = 1) (huv : u ^ 2 + v ^ 2 = 1)
    (hε : 0 ≤ ε) (hov : 2 - ε ^ 2 ≤ 2 * (u * a + v * e)) :
    |e * e + f * f - v ^ 2| ≤ 2 * ε + ε ^ 2 := by
  have hcol' : a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2 = 1 := by nlinarith
  have hsq : (u - a) * (u - a) + (v - e) * (v - e) + (b * b + f * f) ≤ ε ^ 2 := by
    nlinarith
  have h1 : (v - e) ^ 2 ≤ ε ^ 2 := by
    nlinarith [sq_nonneg (u - a), sq_nonneg b]
  have h2 : f ^ 2 ≤ ε ^ 2 := by
    nlinarith [sq_nonneg (u - a), sq_nonneg (v - e), sq_nonneg b]
  have hv : |v - e| ≤ ε := abs_le_of_sq_le_sq h1 hε
  have hf : |f| ≤ ε := abs_le_of_sq_le_sq h2 hε
  have he : |e| ≤ 1 :=
    (sq_le_one_iff_abs_le_one e).mp
      (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg f])
  have hv1 : |v| ≤ 1 := (sq_le_one_iff_abs_le_one v).mp (by linarith [sq_nonneg u])
  have hve : |v + e| ≤ 2 := by
    calc
      |v + e| ≤ |v| + |e| := abs_add_le v e
      _ ≤ 2 := by linarith
  calc
    |e * e + f * f - v ^ 2| = |-((v - e) * (v + e)) + f * f| := by
      rw [show e * e + f * f - v ^ 2 = -((v - e) * (v + e)) + f * f from by ring]
    _ ≤ |(v - e) * (v + e)| + |f * f| := by
      rw [← abs_neg ((v - e) * (v + e))]
      exact abs_add_le _ _
    _ = |v - e| * |v + e| + |f| * |f| := by rw [abs_mul, abs_mul]
    _ ≤ ε * 2 + ε * ε := by
        have h3 : |v - e| * |v + e| ≤ ε * 2 := mul_le_mul hv hve (abs_nonneg (v + e)) hε
        have h4 : |f| * |f| ≤ ε * ε := mul_le_mul hf hf (abs_nonneg f) hε
        exact add_le_add h3 h4
    _ = 2 * ε + ε ^ 2 := by ring

/-- An accepted word has the label-one probability of its paired block within `2 ε + ε²` of the
squared sine coordinate `(s / d)²` of the certified rotation. -/
theorem rotationCertificate_active_probability (c s d ε : ℚ) (w : List (Fin 3))
    (hd : (0 : ℝ) < d) (hcs : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 = (d : ℝ) ^ 2)
    (hε : (0 : ℝ) ≤ ε)
    (h : rotationCertificate c s d ε w = true) :
    |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - ((s : ℝ) / d) ^ 2| ≤ 2 * ε + ε ^ 2 := by
  rw [rotationCertificate_iff_overlap] at h
  have hu := unitary_column_norm (searchActiveBlock w) (searchActiveBlock_mem_unitaryGroup w)
  rw [Complex.normSq_apply, Complex.normSq_apply] at hu
  have hu' : (searchActiveBlock w 0 0).re * (searchActiveBlock w 0 0).re
      + (searchActiveBlock w 0 0).im * (searchActiveBlock w 0 0).im
      + (searchActiveBlock w 1 0).re * (searchActiveBlock w 1 0).re
      + (searchActiveBlock w 1 0).im * (searchActiveBlock w 1 0).im = 1 := by
    nlinarith
  have hid : 2 * (((c : ℝ) / d) * (searchActiveBlock w 0 0).re
      + ((s : ℝ) / d) * (searchActiveBlock w 1 0).re)
      = 2 * ((c : ℝ) * (searchActiveBlock w 0 0).re + (s : ℝ) * (searchActiveBlock w 1 0).re) / d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
  have hid2 : 2 - (ε : ℝ) ^ 2 = (d * (2 - (ε : ℝ) ^ 2)) / d :=
    (mul_div_cancel_left₀ _ hd.ne').symm
  have hov : 2 - (ε : ℝ) ^ 2 ≤
      2 * (((c : ℝ) / d) * (searchActiveBlock w 0 0).re
        + ((s : ℝ) / d) * (searchActiveBlock w 1 0).re) := by
    rw [hid, hid2]
    exact div_le_div_of_nonneg_right h hd.le
  have huv : ((c : ℝ) / d) ^ 2 + ((s : ℝ) / d) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hcs, div_self (pow_ne_zero 2 hd.ne')]
  rw [Complex.normSq_apply]
  exact overlap_pins _ _ _ _ _ _ (ε : ℝ) hu' huv hε hov

/-! ### The critical root probability -/

/-- `(1 / 2) ^ b` as the reciprocal of a natural power. -/
theorem half_pow (b : ℕ) : (1 / 2 : ℝ) ^ b = 1 / ((2 ^ b : ℕ) : ℝ) := by
  rw [_root_.one_div_pow]
  congr 1
  exact (Nat.cast_pow 2 b).symm

/-- The gap of the cosine of the bisection target in closed form. -/
theorem realDoubledCayleyCos_sub (x y : ℝ) :
    realDoubledCayleyCos x - realDoubledCayleyCos y =
      8 * (y - x) * (y + x) * (1 - x ^ 2 * y ^ 2) / ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2) := by
  unfold realDoubledCayleyCos
  field_simp
  ring

/-- On `[0, 1 / 2]` the cosine decreases, and its decrease is at most eight times the step. -/
theorem realDoubledCayleyCos_step (x y : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hxy : x ≤ y) :
    0 ≤ realDoubledCayleyCos x - realDoubledCayleyCos y ∧
      realDoubledCayleyCos x - realDoubledCayleyCos y ≤ 8 * (y - x) := by
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0 : ℝ) ≤ x + 1 / 2 by linarith)]
  have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show (0 : ℝ) ≤ y + 1 / 2 by linarith)]
  have hxy2 : x ^ 2 * y ^ 2 ≤ (1 / 16 : ℝ) :=
    calc
      x ^ 2 * y ^ 2 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) := mul_le_mul hx2 hy2 (sq_nonneg y) (by norm_num)
      _ = 1 / 16 := by ring
  have hsum : y + x ≤ (1 : ℝ) := by linarith
  have hprod0 : (0 : ℝ) ≤ 1 - x ^ 2 * y ^ 2 := by linarith
  have hprod : 1 - x ^ 2 * y ^ 2 ≤ (1 : ℝ) := by nlinarith
  have hx1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ 2 :=
    (one_le_sq_iff₀ (by linarith [sq_nonneg x])).mpr (by linarith [sq_nonneg x])
  have hy1 : (1 : ℝ) ≤ (1 + y ^ 2) ^ 2 :=
    (one_le_sq_iff₀ (by linarith [sq_nonneg y])).mpr (by linarith [sq_nonneg y])
  have hD : (1 : ℝ) ≤ (1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 :=
    hy1.trans (le_mul_of_one_le_left (by positivity) hx1)
  have hkey : (y + x) * (1 - x ^ 2 * y ^ 2) ≤ (1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 := by
    have h1 : (y + x) * (1 - x ^ 2 * y ^ 2) ≤ (1 : ℝ) * (1 : ℝ) :=
      mul_le_mul hsum hprod hprod0 (by norm_num)
    nlinarith
  rw [realDoubledCayleyCos_sub]
  have hyx : (0 : ℝ) ≤ y - x := by linarith
  constructor
  · have h1 : (0 : ℝ) ≤ (y - x) * (y + x) := mul_nonneg hyx (by linarith)
    have h2 : (0 : ℝ) ≤ (y - x) * (y + x) * (1 - x ^ 2 * y ^ 2) := mul_nonneg h1 hprod0
    apply div_nonneg _ (by positivity)
    nlinarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2)]
    have hmul : (8 * (y - x)) * ((y + x) * (1 - x ^ 2 * y ^ 2))
        ≤ (8 * (y - x)) * ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    calc
      8 * (y - x) * (y + x) * (1 - x ^ 2 * y ^ 2)
          = (8 * (y - x)) * ((y + x) * (1 - x ^ 2 * y ^ 2)) := by ring
      _ ≤ (8 * (y - x)) * ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2) := hmul
      _ = 8 * (y - x) * ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2) := by ring

/-- If the cosine of a doubled Cayley target lies at most eight steps above `√(2 / 3)`, its sine
coordinate squared is within `(76 / 5)` steps of `1 / 3`. -/
theorem cayley_target_gap_of_le (x : ℚ) (δ : ℝ) (hδ : 0 ≤ δ) (hx0 : 0 ≤ (x : ℝ))
    (hx : (x : ℝ) ≤ 1 / 2)
    (h : realDoubledCayleyCos (x : ℝ) - Real.sqrt (2 / 3 : ℝ) ≤ 8 * δ)
    (hg : Real.sqrt (2 / 3 : ℝ) ≤ realDoubledCayleyCos (x : ℝ)) :
    abs ((((doubledCayleySin x : ℚ) : ℝ) / ((doubledCayleyDen x : ℚ) : ℝ)) ^ 2 - 1 / 3)
      ≤ (76 / 5 : ℝ) * δ := by
  have hd : (0 : ℝ) < ((doubledCayleyDen x : ℚ) : ℝ) := by
    have : 0 < doubledCayleyDen x := by
      unfold doubledCayleyDen
      positivity
    exact_mod_cast this
  have hc : realDoubledCayleyCos (x : ℝ)
      = ((doubledCayleyCos x : ℚ) : ℝ) / ((doubledCayleyDen x : ℚ) : ℝ) := realDoubledCayleyCos_rat x
  have hcs : ((doubledCayleyCos x : ℚ) : ℝ) ^ 2 + ((doubledCayleySin x : ℚ) : ℝ) ^ 2
      = ((doubledCayleyDen x : ℚ) : ℝ) ^ 2 := by exact_mod_cast doubled_cayley_circle x
  have hst : (((doubledCayleySin x : ℚ) : ℝ) / ((doubledCayleyDen x : ℚ) : ℝ)) ^ 2
      = 1 - (((doubledCayleyCos x : ℚ) : ℝ) / ((doubledCayleyDen x : ℚ) : ℝ)) ^ 2 := by
    rw [div_pow, div_pow,
      show (1 : ℝ) = ((doubledCayleyDen x : ℚ) : ℝ) ^ 2 / ((doubledCayleyDen x : ℚ) : ℝ) ^ 2 from
        (div_self (pow_ne_zero 2 hd.ne')).symm,
      ← sub_div,
      show ((doubledCayleySin x : ℚ) : ℝ) ^ 2
        = ((doubledCayleyDen x : ℚ) : ℝ) ^ 2 - ((doubledCayleyCos x : ℚ) : ℝ) ^ 2 from by
        linarith]
  have hr : Real.sqrt (2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr9 : Real.sqrt (2 / 3 : ℝ) ≤ 9 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcone : realDoubledCayleyCos (x : ℝ) ≤ 1 := by
    have hle := (realDoubledCayleyCos_step 0 (x : ℝ) (le_refl 0) (by norm_num) hx0 hx hx0).1
    rw [show realDoubledCayleyCos 0 = 1 by simp [realDoubledCayleyCos]] at hle
    linarith
  have hnn : (0 : ℝ) ≤ (realDoubledCayleyCos (x : ℝ) - Real.sqrt (2 / 3 : ℝ))
      * (realDoubledCayleyCos (x : ℝ) + Real.sqrt (2 / 3 : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hg) (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)])
  have hle : (((doubledCayleySin x : ℚ) : ℝ) / ((doubledCayleyDen x : ℚ) : ℝ)) ^ 2 - 1 / 3 ≤ 0 := by
    rw [hst, ← hc]
    nlinarith
  rw [abs_of_nonpos hle]
  have hsum : realDoubledCayleyCos (x : ℝ) + Real.sqrt (2 / 3 : ℝ) ≤ 19 / 10 := by linarith
  have hmul : (realDoubledCayleyCos (x : ℝ) - Real.sqrt (2 / 3 : ℝ))
      * (realDoubledCayleyCos (x : ℝ) + Real.sqrt (2 / 3 : ℝ)) ≤ (8 * δ) * (19 / 10) :=
    mul_le_mul h hsum (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)]) (mul_nonneg (by norm_num) hδ)
  rw [hst, ← hc]
  nlinarith

/-- The squared sine coordinate of the bisection target of the critical root probability. -/
noncomputable def criticalSineSq (b : ℕ) : ℝ :=
  (((doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ)
    / ((doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ)) ^ 2

/-- For the critical root probability `1 / 3`, the sine coordinate of the bisection target at
`b` bits is within `(38 / 5) * 2 ^ (-b)` of `1 / 3`. -/
theorem critical_target_gap (b : ℕ) :
    |criticalSineSq b - 1 / 3| ≤ (38 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  obtain ⟨root, hroot, hcos, h0, hlo, hrootlo, hhi, hwidth⟩ :=
    bisectHalfTangent_bracket (1 / 3 : ℚ) (by norm_num) (by norm_num) b
  obtain ⟨hr0, hr1⟩ := hroot
  have hstep := realDoubledCayleyCos_step ((bisectHalfTangent (1 / 3 : ℚ) b).1 : ℝ) root
    h0 (hlo.trans hr1) hr0 hr1 hlo
  have hcos' : realDoubledCayleyCos root = Real.sqrt (2 / 3 : ℝ) := by
    rw [hcos]
    have htwo : (1 : ℝ) - ((1 / 3 : ℚ) : ℝ) = 2 / 3 := by
      push_cast
      norm_num
    rw [htwo]
  rw [hcos'] at hstep
  have hle : root - ((bisectHalfTangent (1 / 3 : ℚ) b).1 : ℝ) ≤ (1 / 2 : ℝ) ^ (b + 1) := by
    rw [← hwidth]
    linarith
  have h : realDoubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1 : ℝ)
      - Real.sqrt (2 / 3 : ℝ) ≤ 8 * ((1 / 2 : ℝ) ^ (b + 1)) :=
    hstep.2.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hgap := cayley_target_gap_of_le ((bisectHalfTangent (1 / 3 : ℚ) b).1)
    ((1 / 2 : ℝ) ^ (b + 1)) (by positivity) h0 (hlo.trans hr1) h (sub_nonneg.mp hstep.1)
  rw [show (1 / 2 : ℝ) ^ (b + 1) = (1 / ((2 ^ b : ℕ) : ℝ)) * (1 / 2 : ℝ) from by
    rw [pow_succ, half_pow]] at hgap
  unfold criticalSineSq
  calc
    abs ((((doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ)
        / ((doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ)) ^ 2 - 1 / 3)
        ≤ (76 / 5 : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ) * (1 / 2 : ℝ)) := hgap
    _ = (38 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by ring

/-- A word accepted by the exact certificate of the critical root probability at `b` bits has the
label-one probability of its paired block within `(53 / 5) * 2 ^ (-b)` of `1 / 3`. -/
theorem critical_certificate_probability (b : ℕ) (w : List (Fin 3))
    (h : rotationCertificate (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) w = true) :
    |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - 1 / 3|
      ≤ (53 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < ((doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ) := by
    have : 0 < doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1) := by
      unfold doubledCayleyDen
      positivity
    exact_mod_cast this
  have hcs : ((doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ) ^ 2
      + ((doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ) ^ 2
      = ((doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1) : ℚ) : ℝ) ^ 2 :=
    by exact_mod_cast doubled_cayley_circle _
  have hbridge := rotationCertificate_active_probability _ _ _ _ w hd hcs (by positivity) h
  have hgap := critical_target_gap b
  unfold criticalSineSq at hgap
  have hεval : (((1 / (2 : ℚ) ^ b : ℚ)) : ℝ) = 1 / ((2 ^ b : ℕ) : ℝ) := by
    simp [Rat.cast_pow, Nat.cast_pow]
  rw [hεval] at hbridge
  have hε0 : (0 : ℝ) ≤ 1 / ((2 ^ b : ℕ) : ℝ) := by positivity
  have hε1 : 1 / ((2 ^ b : ℕ) : ℝ) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr
      (by exact_mod_cast one_le_pow₀ (show (1 : ℕ) ≤ 2 by norm_num))
  have hεsq : (1 / ((2 ^ b : ℕ) : ℝ)) ^ 2 ≤ 1 / ((2 ^ b : ℕ) : ℝ) :=
    by nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hε1)]
  have hsplit := abs_sub_le
    ((Complex.normSq (searchActiveBlock w 1 0) : ℝ))
    (criticalSineSq b) (1 / 3 : ℝ)
  unfold criticalSineSq at hsplit
  have hg : (38 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ) = (38 / 5 : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ)) :=
    div_eq_mul_one_div _ _
  have hg' : (53 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ) = (53 / 5 : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ)) :=
    div_eq_mul_one_div _ _
  rw [hg] at hgap
  rw [hg']
  linarith

/-- A paired-block probability within `(53 / 5) * 2 ^ (-b)` of `1 / 3` forces `b < 6 + 8 ℓ`. -/
theorem active_certified_length_lower_bound (w : List (Fin 3)) (b : ℕ)
    (hb : |(Complex.normSq (searchActiveBlock w 1 0) : ℝ) - 1 / 3|
      ≤ (53 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ)) :
    b < 6 + 8 * w.length := by
  by_contra hcon
  have hlow := active_probability_lower_bound w
  have hcomb := hlow.trans hb
  have hrb : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have hm : ((2 ^ b : ℕ) : ℝ) ≤ (318 / 5 : ℝ) * ((256 ^ w.length : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (show (0 : ℝ) ≤ 6 * ((256 ^ w.length : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) by positivity)
    have hl : (1 / (6 * ((256 ^ w.length : ℕ) : ℝ)))
        * (6 * ((256 ^ w.length : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)) = ((2 ^ b : ℕ) : ℝ) := by
      field_simp [show (6 * ((256 ^ w.length : ℕ) : ℝ)) ≠ 0 by positivity]
    have hrr : ((53 / 5 : ℝ) / ((2 ^ b : ℕ) : ℝ))
        * (6 * ((256 ^ w.length : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ))
        = (318 / 5 : ℝ) * ((256 ^ w.length : ℕ) : ℝ) := by
      field_simp [hrb.ne']
      ring
    rw [hl, hrr] at hmul
    exact hmul
  have hpow : (256 ^ w.length : ℕ) = 2 ^ (8 * w.length) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [hpow] at hm
  have hmono : ((2 : ℕ) ^ (6 + 8 * w.length) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) :=
    by exact_mod_cast Nat.pow_le_pow_right (show (0 : ℕ) < 2 by norm_num) (by omega)
  have hsplit : ((2 : ℕ) ^ (6 + 8 * w.length) : ℝ)
      = 64 * ((2 ^ (8 * w.length : ℕ) : ℕ) : ℝ) := by
    rw [pow_add]
    norm_num
  rw [hsplit] at hmono
  have hpos : (0 : ℝ) < ((2 ^ (8 * w.length : ℕ) : ℕ) : ℝ) := by positivity
  linarith

/-- An actual first hit of the critical search at precision `b` returns a word of length `ℓ` with
`b < 6 + 8 ℓ` and forces at least `(3 ^ ℓ + 1) / 2` certificate tests.  No hypothesis on the
returned word is needed. -/
theorem critical_findCertifiedRotation_obstruction (bound b : ℕ) (w : List (Fin 3))
    (h : findCertifiedRotation (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
      (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) bound = some w) :
    b < 6 + 8 * w.length ∧
      3 ^ w.length + 1 ≤ 2 * nativeRotationCertificateTests
        (doubledCayleyCos ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleySin ((bisectHalfTangent (1 / 3 : ℚ) b).1))
        (doubledCayleyDen ((bisectHalfTangent (1 / 3 : ℚ) b).1)) (1 / (2 : ℚ) ^ b) bound := by
  obtain ⟨hacc, _⟩ := findCertifiedRotation_some _ _ _ _ _ _ h
  exact ⟨active_certified_length_lower_bound w b (critical_certificate_probability b w hacc),
    nativeRotationCertificateTests_of_some _ _ _ _ _ _ h⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintActiveObstruction
