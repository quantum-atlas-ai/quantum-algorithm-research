module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.RCLike.Basic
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
# Dyadic length lower bound for the enumerated Clifford+T core

The G14 sprint compiler searches a word over the Public three-letter Clifford+T alphabet
`{H, T, T†}` and accepts the first word whose certified error fits the requested precision.
This module records why that search cannot be a polynomial-bit-work compiler when the target
probability is not a dyadic-ring element.

Every entry of a word matrix of length `ℓ` is `(X + Y * √2) / 2 ^ ℓ` with integers `X` and `Y`.
Both the word and its `√2 ↦ -√2` conjugate are unitary, so the first-column probability and its
conjugate lie in `[0, 1]`. For the target `1 / 3`, the integer `((3 * X - 4 ^ ℓ)) ^ 2 - 2 * (3 * Y) ^ 2`
is nonzero modulo three, hence has absolute value at least one. This forces the probability to stay
at distance at least `1 / (6 * 16 ^ ℓ)` from `1 / 3`.

## Main statements

* `ctEvalE_entries`: a normal form for the entries of every word, uniform in the square root sign.
* `ctEvalE_mem_unitaryGroup`: every word matrix, with either sign of `√2`, is unitary.
* `probability_lower_bound`: the first-column probability of any word of length `ℓ` is at least
  `1 / (6 * 16 ^ ℓ)` away from `1 / 3`.
* `certified_length_lower_bound`: a word meeting the certified error `6 / 2 ^ b` satisfies
  `2 ^ b ≤ 36 * 2 ^ (4 * ℓ)`, and therefore `b < 6 + 4 * ℓ`.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction

open Matrix

/-- Integer coordinates of `(a + b * t) + i * (c + d * t)`. -/
abbrev NF := ℤ × ℤ × ℤ × ℤ

/-- The real number `a + b * t`. -/
noncomputable def toR (t : ℝ) (a b : ℤ) : ℝ := (a : ℝ) + (b : ℝ) * t

/-- The complex number `(a + b * t) + i * (c + d * t)`. -/
noncomputable def toC (t : ℝ) (p : NF) : ℂ :=
  ((toR t p.1 p.2.1 : ℝ) : ℂ) + ((toR t p.2.2.1 p.2.2.2 : ℝ) : ℂ) * Complex.I

/-- Componentwise addition of coordinates. -/
noncomputable def addNF (p q : NF) : NF :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

/-- Multiplication of coordinates in the ring `t ^ 2 = 2`. -/
noncomputable def mulNF (p q : NF) : NF :=
  (p.1 * q.1 + 2 * p.2.1 * q.2.1 - (p.2.2.1 * q.2.2.1 + 2 * p.2.2.2 * q.2.2.2),
    p.1 * q.2.1 + p.2.1 * q.1 - (p.2.2.1 * q.2.2.2 + p.2.2.2 * q.2.2.1),
    p.1 * q.2.2.1 + 2 * p.2.1 * q.2.2.2 + (p.2.2.1 * q.1 + 2 * p.2.2.2 * q.2.1),
    p.1 * q.2.2.2 + p.2.1 * q.2.2.1 + (p.2.2.1 * q.2.1 + p.2.2.2 * q.1))

/-- Complex conjugation negates both imaginary coordinates. -/
noncomputable def conjNF (p : NF) : NF := (p.1, p.2.1, -p.2.2.1, -p.2.2.2)

/-- The integer pair `(X, Y)` with `‖toC t p‖ ^ 2 = X + Y * t` when `t ^ 2 = 2`. -/
noncomputable def normNF (p : NF) : ℤ × ℤ :=
  (p.1 * p.1 + p.2.2.1 * p.2.2.1 + 2 * (p.2.1 * p.2.1 + p.2.2.2 * p.2.2.2),
    2 * (p.1 * p.2.1 + p.2.2.1 * p.2.2.2))

theorem toR_add (t : ℝ) (a a' b b' : ℤ) :
    toR t (a + a') (b + b') = toR t a b + toR t a' b' := by
  unfold toR
  push_cast
  ring

theorem toR_sub (t : ℝ) (a a' b b' : ℤ) :
    toR t (a - a') (b - b') = toR t a b - toR t a' b' := by
  unfold toR
  push_cast
  ring

theorem toR_mul (t : ℝ) (ht : t ^ 2 = 2) (a b c d : ℤ) :
    toR t a b * toR t c d = toR t (a * c + 2 * b * d) (a * d + b * c) := by
  have ht' : t * t = 2 := by
    rw [pow_two] at ht
    exact ht
  unfold toR
  push_cast
  linear_combination ((b : ℝ) * (d : ℝ)) * ht'

theorem toC_add (t : ℝ) (p q : NF) : toC t (addNF p q) = toC t p + toC t q := by
  simp only [toC, addNF]
  rw [toR_add t, toR_add t]
  push_cast
  ring

theorem toC_mul (t : ℝ) (ht : t ^ 2 = 2) (p q : NF) : toC t p * toC t q = toC t (mulNF p q) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have key : ∀ x y u v : ℝ,
      (((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I) * (((u : ℝ) : ℂ) + ((v : ℝ) : ℂ) * Complex.I)
        = (((x * u - y * v : ℝ)) : ℂ) + (((x * v + y * u : ℝ)) : ℂ) * Complex.I := by
    intro x y u v
    push_cast
    linear_combination ((y : ℝ) : ℂ) * ((v : ℝ) : ℂ) * hI
  simp only [toC, mulNF]
  rw [key]
  rw [toR_mul t ht p.1 p.2.1 q.1 q.2.1, toR_mul t ht p.2.2.1 p.2.2.2 q.2.2.1 q.2.2.2,
    toR_mul t ht p.1 p.2.1 q.2.2.1 q.2.2.2, toR_mul t ht p.2.2.1 p.2.2.2 q.1 q.2.1]
  rw [← toR_sub t, ← toR_add t]

theorem conj_add_eq (x y : ℂ) : star (x + y) = star x + star y :=
  star_add x y

theorem conj_mul_eq (x y : ℂ) : star (x * y) = star x * star y :=
  star_mul' x y

theorem conj_div_eq (x y : ℂ) : star (x / y) = star x / star y :=
  star_div₀ x y

theorem conj_real_eq (c : ℝ) : star ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := Complex.conj_ofReal c

theorem conj_I_eq : star Complex.I = -Complex.I := Complex.conj_I

theorem normSq_star_mul (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = star z * z :=
  Complex.normSq_eq_conj_mul_self

theorem toC_conj (t : ℝ) (p : NF) : star (toC t p) = toC t (conjNF p) := by
  simp only [toC, conjNF, toR, conj_add_eq, conj_mul_eq, conj_real_eq, conj_I_eq]
  push_cast
  ring

theorem conj_div_real (z : ℂ) (c : ℝ) :
    star (z / ((c : ℝ) : ℂ)) = star z / ((c : ℝ) : ℂ) := by
  rw [conj_div_eq, conj_real_eq]

theorem conj_mul_toC (t : ℝ) (ht : t ^ 2 = 2) (p : NF) :
    star (toC t p) * toC t p = (((normNF p).1 + (normNF p).2 * t : ℝ) : ℂ) := by
  rw [toC_conj, toC_mul t ht]
  simp only [toC, toR, mulNF, conjNF, normNF]
  push_cast
  ring

theorem normSq_toC_div (t : ℝ) (ht : t ^ 2 = 2) (p : NF) (ℓ : ℕ) :
    (Complex.normSq (toC t p / ((2 ^ ℓ : ℕ) : ℝ)) : ℝ)
      = ((normNF p).1 + (normNF p).2 * t) / ((4 ^ ℓ : ℕ) : ℝ) := by
  have hpow : ((((2 ^ ℓ : ℕ) : ℝ) : ℂ)) * ((((2 ^ ℓ : ℕ) : ℝ) : ℂ))
      = (((4 ^ ℓ : ℕ) : ℝ) : ℂ) := by
    have hnat : 2 ^ ℓ * 2 ^ ℓ = 4 ^ ℓ := by
      rw [← pow_add, ← Nat.two_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast hnat
  have h : ((Complex.normSq (toC t p / (((2 ^ ℓ : ℕ) : ℝ) : ℂ)) : ℝ) : ℂ)
      = star (toC t p / (((2 ^ ℓ : ℕ) : ℝ) : ℂ))
        * (toC t p / (((2 ^ ℓ : ℕ) : ℝ) : ℂ)) :=
    Complex.normSq_eq_conj_mul_self
  rw [conj_div_real, div_mul_div_comm, conj_mul_toC t ht, hpow, ← Complex.ofReal_div] at h
  exact Complex.ofReal_inj.1 h

/-- The matrix with real part `A` and imaginary part `B`. -/
noncomputable def ofReIm (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => ((A a b : ℝ) : ℂ) + ((B a b : ℝ) : ℂ) * Complex.I

theorem ofReIm_mem_unitaryGroup (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : A 0 0 ^ 2 + B 0 0 ^ 2 + A 1 0 ^ 2 + B 1 0 ^ 2 = 1)
    (h11 : A 0 1 ^ 2 + B 0 1 ^ 2 + A 1 1 ^ 2 + B 1 1 ^ 2 = 1)
    (hre : A 0 0 * A 0 1 + B 0 0 * B 0 1 + A 1 0 * A 1 1 + B 1 0 * B 1 1 = 0)
    (him : A 0 0 * B 0 1 - B 0 0 * A 0 1 + A 1 0 * B 1 1 - B 1 0 * A 1 1 = 0) :
    ofReIm A B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have key : ∀ i j : Fin 2, (star (ofReIm A B) * ofReIm A B) i j
      = ((A 0 i * A 0 j + B 0 i * B 0 j + A 1 i * A 1 j + B 1 i * B 1 j : ℝ) : ℂ)
        + ((A 0 i * B 0 j - B 0 i * A 0 j + A 1 i * B 1 j - B 1 i * A 1 j : ℝ) : ℂ)
          * Complex.I := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ofReIm, Matrix.of_apply,
      conj_add_eq, conj_mul_eq, conj_real_eq, conj_I_eq]
    push_cast
    linear_combination -(((B 0 i : ℝ) : ℂ) * ((B 0 j : ℝ) : ℂ)
      + ((B 1 i : ℝ) : ℂ) * ((B 1 j : ℝ) : ℂ)) * hI
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [key]
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · have e : (((A 0 0 ^ 2 + B 0 0 ^ 2 + A 1 0 ^ 2 + B 1 0 ^ 2 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast h00
    rw [Matrix.one_apply_eq]
    push_cast
    push_cast at e
    linear_combination e
  · have e : (((A 0 0 * A 0 1 + B 0 0 * B 0 1 + A 1 0 * A 1 1 + B 1 0 * B 1 1 : ℝ) : ℂ)) = 0 := by
      exact_mod_cast hre
    have f : (((A 0 0 * B 0 1 - B 0 0 * A 0 1 + A 1 0 * B 1 1 - B 1 0 * A 1 1 : ℝ) : ℂ)) = 0 := by
      exact_mod_cast him
    rw [Matrix.one_apply_ne (by decide)]
    push_cast
    push_cast at e f
    linear_combination e + Complex.I * f
  · have e : (((A 0 0 * A 0 1 + B 0 0 * B 0 1 + A 1 0 * A 1 1 + B 1 0 * B 1 1 : ℝ) : ℂ)) = 0 := by
      exact_mod_cast hre
    have f : (((A 0 0 * B 0 1 - B 0 0 * A 0 1 + A 1 0 * B 1 1 - B 1 0 * A 1 1 : ℝ) : ℂ)) = 0 := by
      exact_mod_cast him
    rw [Matrix.one_apply_ne (by decide)]
    push_cast
    push_cast at e f
    linear_combination e - Complex.I * f
  · have e : (((A 0 1 ^ 2 + B 0 1 ^ 2 + A 1 1 ^ 2 + B 1 1 ^ 2 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast h11
    rw [Matrix.one_apply_eq]
    push_cast
    push_cast at e
    linear_combination e

/-- The three-letter alphabet `{H, T, T†}` in integer coordinates over the denominator two:
`H` has entries `±t/2`, `T` is `diag(1, (1 + i)/√2)` and `T†` its adjoint. -/
noncomputable def genNF (i : Fin 3) : Matrix (Fin 2) (Fin 2) NF :=
  Matrix.of fun a b =>
    if i = 0 then (0, if a = 1 ∧ b = 1 then -1 else 1, 0, 0)
    else if a = 0 then (if b = 0 then (2, 0, 0, 0) else (0, 0, 0, 0))
    else if b = 0 then (0, 0, 0, 0) else (0, 1, 0, if i = 1 then 1 else -1)

noncomputable def genRe (t : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => toR t (genNF i a b).1 (genNF i a b).2.1 / 2

noncomputable def genIm (t : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => toR t (genNF i a b).2.2.1 (genNF i a b).2.2.2 / 2

/-- The alphabet with `√2` replaced by `t`. -/
noncomputable def genM (t : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := ofReIm (genRe t i) (genIm t i)

/-- The word evaluator with `√2` replaced by `t`. -/
noncomputable def ctEvalE (t : ℝ) (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map (genM t)).prod

theorem genM_apply (t : ℝ) (i : Fin 3) (a b : Fin 2) :
    genM t i a b = toC t (genNF i a b) / 2 := by
  simp only [genM, ofReIm, genRe, genIm, Matrix.of_apply, toC, toR]
  push_cast
  ring

theorem genM_mem_unitaryGroup (t : ℝ) (ht : t ^ 2 = 2) (i : Fin 3) :
    genM t i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  show ofReIm (genRe t i) (genIm t i) ∈ Matrix.unitaryGroup (Fin 2) ℂ
  apply ofReIm_mem_unitaryGroup (genRe t i) (genIm t i) <;>
  fin_cases i <;>
    simp [genRe, genIm, genNF, toR] <;>
    nlinarith [ht]

theorem ctEvalE_cons (t : ℝ) (x : Fin 3) (w : List (Fin 3)) :
    ctEvalE t (x :: w) = genM t x * ctEvalE t w := by
  simp [ctEvalE]

theorem ctEvalE_mem_unitaryGroup (t : ℝ) (ht : t ^ 2 = 2) (w : List (Fin 3)) :
    ctEvalE t w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction w with
  | nil => simp [ctEvalE]
  | cons x w ih =>
      rw [ctEvalE_cons]
      apply Submonoid.mul_mem
      · exact genM_mem_unitaryGroup t ht x
      · exact ih

/-- Every word has an integer normal form that does not depend on the sign of `√2`. -/
theorem ctEvalE_entries (w : List (Fin 3)) :
    ∃ M : Matrix (Fin 2) (Fin 2) NF, ∀ s : ℝ, s ^ 2 = 2 → ∀ a b,
      ctEvalE s w a b = toC s (M a b) / ((2 ^ w.length : ℕ) : ℝ) := by
  induction w with
  | nil =>
      refine ⟨Matrix.of fun a b => if a = b then (1, 0, 0, 0) else (0, 0, 0, 0), ?_⟩
      intro s _ a b
      fin_cases a <;> fin_cases b <;> simp [ctEvalE, toC, toR]
  | cons x w ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨Matrix.of fun a b => addNF (mulNF (genNF x a 0) (M 0 b)) (mulNF (genNF x a 1) (M 1 b)), ?_⟩
      intro s hs a b
      rw [ctEvalE_cons]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      rw [genM_apply s x a 0, genM_apply s x a 1, hM s hs 0 b, hM s hs 1 b]
      rw [show (((2 ^ (x :: w).length : ℕ) : ℝ) : ℂ) = (2 : ℂ) * (((2 ^ w.length : ℕ) : ℝ) : ℂ) by
        rw [List.length_cons, pow_succ, Nat.cast_mul]
        push_cast
        ring]
      rw [div_mul_div_comm, div_mul_div_comm, toC_mul s hs, toC_mul s hs, ← add_div, toC_add]

theorem unitary_column_norm (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (Complex.normSq (U 0 0) : ℝ) + (Complex.normSq (U 1 0) : ℝ) = 1 := by
  have h : (star U * U) 0 0 = 1 := by
    simpa using congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
  rw [← normSq_star_mul, ← normSq_star_mul] at h
  exact_mod_cast h

/-- A dyadic-ring probability cannot approach the non-dyadic target faster than `16 ^ (-ℓ)`. -/
theorem dyadic_target_lower_bound (t : ℝ) (ht : t ^ 2 = 2) (X Y : ℤ) (ℓ : ℕ)
    (h0 : 0 ≤ ((X : ℝ) - (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ))
    (h1 : ((X : ℝ) - (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ) ≤ 1) :
    1 / (6 * (((4 ^ ℓ : ℕ) : ℝ)) ^ 2)
      ≤ |((X : ℝ) + (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ) - 1 / 3| := by
  have hm4 : ∀ k : ℕ, (4 ^ k : ℤ) % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ, Int.mul_emod, ih]
        norm_num
  have hr : (0 : ℝ) < ((4 ^ ℓ : ℕ) : ℝ) := by positivity
  have hN : (3 * X - 4 ^ ℓ) ^ 2 - 18 * Y ^ 2 ≠ 0 := by
    intro h
    have hu : (3 * X - 4 ^ ℓ : ℤ) % 3 = 2 := by
      rw [Int.sub_emod, Int.mul_emod_right, hm4]
      norm_num
    have hs : ((3 * X - 4 ^ ℓ) ^ 2 : ℤ) % 3 = 1 := by
      rw [pow_two, Int.mul_emod, hu]
      norm_num
    have h18 : (18 * Y ^ 2 : ℤ) % 3 = 0 := by
      rw [Int.mul_emod]
      norm_num
    have hfin : ((3 * X - 4 ^ ℓ) ^ 2 - 18 * Y ^ 2 : ℤ) % 3 = 1 := by
      rw [Int.sub_emod, hs, h18]
      norm_num
    rw [h] at hfin
    norm_num at hfin
  have habs : |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t|
      * |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t| ≥ 1 := by
    have hid : ((((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t)
        * ((((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t)
        = (((3 * X - 4 ^ ℓ) ^ 2 - 18 * Y ^ 2 : ℤ) : ℝ) := by
      push_cast
      linear_combination -((((3 : ℤ) : ℝ) * ((Y : ℤ) : ℝ)) ^ 2) * ht
    rw [← abs_mul, hid, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hN
  have hbound : |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t| ≤ 2 * ((4 ^ ℓ : ℕ) : ℝ) := by
    have hreq : (((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t
        = ((4 ^ ℓ : ℕ) : ℝ) * (3 * (((X : ℝ) - (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ)) - 1) := by
      field_simp [hr.ne']
      push_cast
      ring
    rw [hreq, abs_mul, abs_of_pos hr]
    have h3 : |3 * (((X : ℝ) - (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ)) - 1| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have h3' := mul_le_mul_of_nonneg_left h3 hr.le
    linarith
  have hpos : 0 < |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t| := by
    by_contra hcon
    have hcon' : |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t| ≤ 0 := by
      linarith [abs_nonneg ((((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t)]
    have hz : |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t| = 0 :=
      le_antisymm hcon' (abs_nonneg _)
    rw [hz, mul_zero] at habs
    norm_num at habs
  have hmain : 1 / (2 * ((4 ^ ℓ : ℕ) : ℝ)) ≤ |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t| := by
    rw [div_le_iff₀]
    · have hmul : |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t|
          * |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) - ((3 * Y : ℤ) : ℝ) * t|
        ≤ |(((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t| * (2 * ((4 ^ ℓ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      linarith
    · positivity
  have hthree : 3 * (((X : ℝ) + (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ)) - 1
      = ((((3 * X - 4 ^ ℓ : ℤ) : ℝ)) + ((3 * Y : ℤ) : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ) := by
    field_simp [hr.ne']
    push_cast
    ring
  have hsplit : (((X : ℝ) + (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ)) - 1 / 3
      = (3 * (((X : ℝ) + (Y : ℝ) * t) / ((4 ^ ℓ : ℕ) : ℝ)) - 1) / 3 := by ring
  have hdiv := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hmain hr.le) (show (0 : ℝ) ≤ 3 by norm_num)
  rw [hsplit, hthree, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)), abs_of_pos hr]
  have heq : (1 : ℝ) / (6 * (((4 ^ ℓ : ℕ) : ℝ)) ^ 2)
      = 1 / (2 * ((4 ^ ℓ : ℕ) : ℝ)) / ((4 ^ ℓ : ℕ) : ℝ) / 3 := by
    rw [div_div, div_div]
    congr 1
    ring
  rw [heq]
  exact hdiv

/-- The first-column probability of any word stays at least `1 / (6 * 16 ^ ℓ)` from `1 / 3`. -/
theorem probability_lower_bound (t : ℝ) (ht : t ^ 2 = 2) (w : List (Fin 3)) :
    1 / (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2)
      ≤ |(Complex.normSq (ctEvalE t w 0 0) : ℝ) - 1 / 3| := by
  obtain ⟨M, hM⟩ := ctEvalE_entries w
  have hneg : (-t) ^ 2 = 2 := by
    rw [neg_sq]
    exact ht
  have hq : (Complex.normSq (ctEvalE t w 0 0) : ℝ)
      = ((normNF (M 0 0)).1 + (normNF (M 0 0)).2 * t) / ((4 ^ w.length : ℕ) : ℝ) := by
    rw [hM t ht 0 0]
    exact normSq_toC_div t ht (M 0 0) w.length
  have hqc : (Complex.normSq (ctEvalE (-t) w 0 0) : ℝ)
      = ((normNF (M 0 0)).1 + (normNF (M 0 0)).2 * (-t)) / ((4 ^ w.length : ℕ) : ℝ) := by
    rw [hM (-t) hneg 0 0]
    exact normSq_toC_div (-t) hneg (M 0 0) w.length
  have hu := unitary_column_norm (ctEvalE (-t) w) (ctEvalE_mem_unitaryGroup (-t) hneg w)
  rw [hqc] at hu
  have hnn : 0 ≤ (Complex.normSq (ctEvalE (-t) w 1 0) : ℝ) := Complex.normSq_nonneg _
  have hcs : (((normNF (M 0 0)).1 : ℝ) - (normNF (M 0 0)).2 * t) / ((4 ^ w.length : ℕ) : ℝ)
      = ((normNF (M 0 0)).1 + (normNF (M 0 0)).2 * (-t)) / ((4 ^ w.length : ℕ) : ℝ) := by ring
  have gen1 : ∀ x y : ℝ, x + y = 1 → 0 ≤ y → x ≤ 1 := by
    intro x y hxy hy
    linarith
  have hc0 : 0 ≤ (((normNF (M 0 0)).1 : ℝ) - (normNF (M 0 0)).2 * t) / ((4 ^ w.length : ℕ) : ℝ) := by
    rw [hcs, ← hqc]
    exact Complex.normSq_nonneg _
  have hc1 : (((normNF (M 0 0)).1 : ℝ) - (normNF (M 0 0)).2 * t) / ((4 ^ w.length : ℕ) : ℝ) ≤ 1 := by
    rw [hcs]
    exact gen1 _ _ hu hnn
  have main := dyadic_target_lower_bound t ht (normNF (M 0 0)).1 (normNF (M 0 0)).2 w.length hc0 hc1
  rw [hq]
  exact main

/-- A word meeting the certified error `6 / 2 ^ b` against the target `1 / 3` has length at least
`(b - 5) / 4`: `2 ^ b ≤ 36 * 2 ^ (4 * ℓ)`. -/
theorem certified_length_lower_bound (t : ℝ) (ht : t ^ 2 = 2) (w : List (Fin 3)) (b : ℕ)
    (hb : |(Complex.normSq (ctEvalE t w 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ b : ℕ) : ℝ)) :
    2 ^ b ≤ 36 * 2 ^ (4 * w.length) := by
  have hlow := probability_lower_bound t ht w
  have hrb : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have h16 : ((16 ^ w.length : ℕ) : ℝ) = ((4 ^ w.length : ℕ) : ℝ) ^ 2 := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have hr : (0 : ℝ) < ((4 ^ w.length : ℕ) : ℝ) := by positivity
  have hstep : ((2 ^ b : ℕ) : ℝ) ≤ 36 * ((16 ^ w.length : ℕ) : ℝ) := by
    rw [h16]
    have hcomb := hlow.trans hb
    have hm : (1 / (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2))
          * (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 * ((2 ^ b : ℕ) : ℝ))
          ≤ (6 / ((2 ^ b : ℕ) : ℝ))
            * (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 * ((2 ^ b : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hcomb (by positivity)
    have hl : (1 / (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2))
        * (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 * ((2 ^ b : ℕ) : ℝ))
        = ((2 ^ b : ℕ) : ℝ) := by
      field_simp [show (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 : ℝ) ≠ 0 by positivity]
    have hrr : (6 / ((2 ^ b : ℕ) : ℝ))
        * (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 * ((2 ^ b : ℕ) : ℝ))
        = 36 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2 := by
      field_simp [hrb.ne']
      ring
    rw [hl, hrr] at hm
    exact hm
  have hpow : (16 ^ w.length : ℕ) = 2 ^ (4 * w.length) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  rw [hpow] at hstep
  exact_mod_cast hstep

/-- In exponent form: a certified word of precision `b` has length at least `(b - 5) / 4`. -/
theorem certified_length_lower_bound' (t : ℝ) (ht : t ^ 2 = 2) (w : List (Fin 3)) (b : ℕ)
    (hb : |(Complex.normSq (ctEvalE t w 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ b : ℕ) : ℝ)) :
    b < 6 + 4 * w.length := by
  by_contra hcon
  have h := certified_length_lower_bound t ht w b hb
  have hle : 6 + 4 * w.length ≤ b := by omega
  have hmono : (2 : ℕ) ^ (6 + 4 * w.length) ≤ 2 ^ b :=
    Nat.pow_le_pow_right (show (0 : ℕ) < 2 by norm_num) hle
  have hsplit : (2 : ℕ) ^ (6 + 4 * w.length) = 64 * 2 ^ (4 * w.length) := by
    rw [pow_add]
    norm_num
  have hpos : 0 < (2 : ℕ) ^ (4 * w.length) := pow_pos (by norm_num) _
  rw [hsplit] at hmono
  linarith

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction
