module

public import QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk
import Mathlib.Algebra.Field.GeomSum

/-!

The endpoint hard family uses an address-dependent truncated history
shift and an identity tail. Its finite inverse state and endpoint mass
come from the same sequence of layer permutations.
-/

@[expose] public section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointHistory

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The original permutation sequence followed by an identity tail. -/
def extend {q : ℕ} (π : Fin q → Equiv.Perm I) (j : ℕ) : Equiv.Perm I :=
  if h : j < q then π ⟨j, h⟩ else Equiv.refl I

/-- Follow the unknown permutations in their time order from the initial address. -/
def trajectory (π : ℕ → Equiv.Perm I) (a : I) : ℕ → I
  | 0 => a
  | j + 1 => π j (trajectory π a j)

omit [Fintype I] [DecidableEq I] in
/-- Beyond the last unknown permutation the endpoint address stays fixed. -/
theorem trajectory_tail {q : ℕ} (π : Fin q → Equiv.Perm I) (a : I) (j : ℕ) :
    trajectory (extend π) a (q + j) = trajectory (extend π) a q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, trajectory, ih]
    have h : ¬q + j < q := by omega
    simp [extend, h]

/-- The unique predecessor of a positive clock-address pair. -/
def predecessor {T : ℕ} (π : ℕ → Equiv.Perm I) (r : Fin T × I) :
    Fin T × I :=
  (⟨r.1.val - 1, by have := r.1.isLt; omega⟩, (π (r.1.val - 1)).symm r.2)

/-- The sparse entry uses only the one backward permutation application
when the row clock is positive. -/
noncomputable def shift (T : ℕ) (π : ℕ → Equiv.Perm I) :
    Matrix (Fin T × I) (Fin T × I) ℂ :=
  Matrix.of fun i j => if 0 < i.1.val ∧ j = predecessor π i then 1 else 0

/-- The shift moves the previous history layer forward, with no wraparound. -/
theorem shift_apply {T : ℕ} (π : ℕ → Equiv.Perm I)
    (x : Fin T × I → ℂ) (i : Fin T × I) :
    (shift T π *ᵥ x) i = if 0 < i.1.val then x (predecessor π i) else 0 := by
  by_cases hi : 0 < i.1.val
  · unfold Matrix.mulVec dotProduct
    simp only [shift, Matrix.of_apply, hi, true_and, ite_true]
    rw [Fintype.sum_eq_single (predecessor π i)]
    · simp
    · intro j hj
      simp [hj]
  · simp [Matrix.mulVec, dotProduct, shift, hi]

/-- Every power vanishes on rows before its step count. -/
theorem power_zero_before {T : ℕ} (π : ℕ → Equiv.Perm I)
    (k : ℕ) (x : Fin T × I → ℂ) (i : Fin T × I) (hi : i.1.val < k) :
    (shift T π ^ k *ᵥ x) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shift_apply]
    split
    · have hc : (predecessor π i).1.val < k := by
        change i.1.val - 1 < k
        omega
      exact ih _ hc
    · rfl

/-- Truncation makes the history shift nilpotent at the actual clock length. -/
theorem shift_nilpotent (T : ℕ) (π : ℕ → Equiv.Perm I) : shift T π ^ T = 0 := by
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Matrix.zero_apply] using
    power_zero_before π T (Pi.single j 1) i i.1.isLt

/-- The finitely supported unnormalized history state retains the correct
address and the geometric amplitude at each clock layer. -/
noncomputable def pathVector {T : ℕ} (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ)
    (i : Fin T × I) : ℂ :=
  if i.2 = trajectory π a i.1.val then (ρ : ℂ) ^ i.1.val else 0

/-- The finite inverse state solves exactly the damped truncated system
with the known basis state at clock zero. -/
theorem damped_inverse_state {T : ℕ} (hT : 0 < T) (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ) :
    (1 - (ρ : ℂ) • shift T π) *ᵥ (pathVector (T := T) π a ρ) =
      Pi.single ((⟨0, hT⟩ : Fin T), a) 1 := by
  funext i
  rcases i with ⟨j, b⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, shift_apply]
  by_cases hj : j.val = 0
  · have he : j = ⟨0, hT⟩ := Fin.ext hj
    subst j
    by_cases hb : b = a <;> simp [pathVector, trajectory, hb]
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
    have hnext : j.val = j.val - 1 + 1 := by omega
    have he : trajectory π a j.val = π (j.val - 1) (trajectory π a (j.val - 1)) := by
      conv_lhs => rw [hnext]
      rfl
    have ht : (π (j.val - 1)).symm b = trajectory π a (j.val - 1) ↔
        b = trajectory π a j.val := by rw [he]; exact Equiv.symm_apply_eq _
    have hs : (j, b) ≠ ((⟨0, hT⟩ : Fin T), a) := by
      intro h
      exact hj (congrArg (fun p : Fin T × I => p.1.val) h)
    simp only [pathVector, Pi.single_eq_of_ne hs, hpos, ite_true, predecessor, ht]
    by_cases hb : b = trajectory π a j.val
    · simp only [hb, ite_true]
      rw [show (ρ : ℂ) ^ j.val = (ρ : ℂ) * (ρ : ℂ) ^ (j.val - 1) by
        conv_lhs => rw [hnext, pow_succ'], sub_self]
    · simp [hb]

/-- The actual hard instance is the Hermitian dilation of the half-scaled
damped truncated system, with the same known upper-sector right-hand side. -/
noncomputable def hardMatrix (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) :
    Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ :=
  let G := (1 / 2 : ℂ) • ((1 : Matrix (Fin T × I) (Fin T × I) ℂ) - (ρ : ℂ) • shift T π)
  Matrix.fromBlocks 0 G Gᴴ 0

/-- The hard matrix acts on the lower-sector geometric state to produce
the original upper-sector basis state. -/
theorem hardMatrix_solution {T : ℕ} (hT : 0 < T) (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ) :
    hardMatrix T π ρ *ᵥ Sum.elim 0 ((2 : ℂ) • pathVector π a ρ) =
      Pi.single (Sum.inl ((⟨0, hT⟩ : Fin T), a)) 1 := by
  rw [hardMatrix, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
    zero_add, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, damped_inverse_state hT]
  have h2 : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [h2, one_smul, smul_zero]
  funext i
  cases i <;> simp [Pi.single_apply]

/-- At a fixed time one basis address carries all the mass. -/
theorem path_clock_mass {T : ℕ} (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (j : Fin T) : (∑ b : I, ‖pathVector π a ρ (j, b)‖ ^ 2) = (ρ ^ 2) ^ j.val := by
  classical
  rw [Fintype.sum_eq_single (trajectory π a j.val)]
  · simp [pathVector, norm_pow, Complex.norm_real, abs_of_nonneg hρ, ← pow_mul, mul_comm j.val 2]
  · intro b hb
    simp [pathVector, hb]

/-- Measuring the normalized history state gives this exact terminal
address probability on the tail of the clock. -/
theorem endpoint_probability {q K : ℕ} (_hT : 0 < q + K)
    (π : Fin q → Equiv.Perm I) (a : I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let endpoint := trajectory (extend π) a q
    let x := pathVector (T := q + K) (extend π) a ρ
    ((∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, endpoint)‖ ^ 2 else 0) /
      (∑ i : Fin (q + K) × I, ‖x i‖ ^ 2)) =
        (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K)) := by
  let endpoint := trajectory (extend π) a q
  let x := pathVector (T := q + K) (extend π) a ρ
  let r := ρ ^ 2
  have hr1 : r < 1 := by dsimp only [r]; nlinarith
  have hmass : (∑ i : Fin (q + K) × I, ‖x i‖ ^ 2) =
      ∑ j ∈ Finset.range (q + K), r ^ j := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ j : Fin (q + K), (∑ b : I, ‖x (j, b)‖ ^ 2) = r ^ j.val
      from fun j => path_clock_mass (extend π) a ρ hρ j]
    exact Fin.sum_univ_eq_sum_range _ _
  have htail (j : Fin K) : ‖x (j.natAdd q, endpoint)‖ ^ 2 = r ^ q * r ^ j.val := by
    simp [x, pathVector, endpoint, trajectory_tail, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ, r, ← pow_mul, pow_add, mul_pow, mul_comm q 2, mul_comm j.val 2]
  have htailSum : (∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, endpoint)‖ ^ 2 else 0) =
      r ^ q * ∑ j ∈ Finset.range K, r ^ j := by
    rw [Fin.sum_univ_add]
    have h0 : (∑ j : Fin q, if q ≤ (j.castAdd K).val then ‖x (j.castAdd K, endpoint)‖ ^ 2 else 0) = 0 := by
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (Nat.not_le_of_lt j.isLt))
    rw [h0, zero_add]
    simp only [Fin.val_natAdd, Nat.le_add_right, ite_true, htail, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range]
  change _ = r ^ q * (1 - r ^ K) / (1 - r ^ (q + K))
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, r ^ j) = (1 - r ^ n) / (1 - r) :=
    (eq_div_iff hsub).2 (geom_sum_mul_neg r n)
  rw [htailSum, hmass, hsum K, hsum (q + K), mul_div_assoc, div_div_div_cancel_right₀ hsub, ← mul_div_assoc]

/-- The inverse of the half-scaled damped history block is a finite sum,
with one term per actual clock step. -/
noncomputable def inverseHistory (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) :
    Matrix (Fin T × I) (Fin T × I) ℂ :=
  (2 : ℂ) • ∑ k ∈ Finset.range T, ((ρ : ℂ) • shift T π) ^ k

/-- The Hermitian hard input is invertible, with a displayed exact
inverse obtained from the nilpotent history shift. -/
theorem hardMatrix_inverse (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) :
    let A := hardMatrix T π ρ
    let B := inverseHistory T π ρ
    let inv := Matrix.fromBlocks 0 Bᴴ B 0
    A * inv = 1 ∧ inv * A = 1 := by
  let Y := (ρ : ℂ) • shift T π
  let G := (1 / 2 : ℂ) • (1 - Y)
  let B := inverseHistory T π ρ
  have hY : Y ^ T = 0 := by
    dsimp only [Y]
    rw [smul_pow, shift_nilpotent, smul_zero]
  have h₂ : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  have hGB : G * B = 1 := by
    unfold G B inverseHistory
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h₂, one_smul]
    change (1 - Y) * (∑ k ∈ Finset.range T, Y ^ k) = 1
    rw [mul_neg_geom_sum, hY, sub_zero]
  have hBG : B * G = 1 := by
    unfold G B inverseHistory
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (2 : ℂ), h₂, one_smul]
    change (∑ k ∈ Finset.range T, Y ^ k) * (1 - Y) = 1
    rw [geom_sum_mul_neg, hY, sub_zero]
  have hGB' : Bᴴ * Gᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg (·ᴴ) hGB
  have hBG' : Gᴴ * Bᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg (·ᴴ) hBG
  change Matrix.fromBlocks 0 G Gᴴ 0 * Matrix.fromBlocks 0 Bᴴ B 0 = 1 ∧
    Matrix.fromBlocks 0 Bᴴ B 0 * Matrix.fromBlocks 0 G Gᴴ 0 = 1
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, hGB, hBG, hGB', hBG']

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointHistory
