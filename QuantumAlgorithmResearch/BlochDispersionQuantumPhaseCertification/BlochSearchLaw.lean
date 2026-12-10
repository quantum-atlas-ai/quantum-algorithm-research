module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochReadout

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Exact Born law of the executed search
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

open Qatlib.Foundations.PureStateMath

/-- Angle of the marked direction in the prepared uniform register. -/
@[expose] public noncomputable def searchAngle (m : ℕ) : ℝ :=
  Real.arcsin (1 / Real.sqrt ((2^m : ℕ) : ℝ))

/-- The marked and unmarked weights obey the uniform-state normalization identities. -/
private theorem searchAngle_facts (m : ℕ) (hM : 16 ≤ 2^m) :
    let n : ℝ := ((2^m : ℕ) : ℝ)
    let s := Real.sin (searchAngle m)
    let c := Real.cos (searchAngle m)
    0 < c ∧ s = 1 / Real.sqrt n ∧ n⁻¹ = s^2 ∧ (n-1)*s^2 = c^2 := by
  intro n s c
  have hn : 16 ≤ n := by unfold n; exact_mod_cast hM
  have hroot : 4 ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hn
    rwa [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hr : 0 < Real.sqrt n := by linarith
  have hx : 0 ≤ 1 / Real.sqrt n := by positivity
  have hx' : 1 / Real.sqrt n < 1 := by
    apply (div_lt_iff₀ hr).mpr
    linarith
  have hs : s = 1 / Real.sqrt n := Real.sin_arcsin (by linarith) hx'.le
  have hc : 0 < c := by
    change 0 < Real.cos (Real.arcsin (1 / Real.sqrt n))
    rw [Real.cos_arcsin]
    have hp : 0 < 1 / Real.sqrt n := by positivity
    have hsq := mul_lt_mul_of_pos_left hx' hp
    exact Real.sqrt_pos.2 (by nlinarith only [hsq, hx'])
  have hsq : n⁻¹ = s^2 := by
    rw [hs, div_pow, Real.sq_sqrt (by linarith), one_pow, one_div]
  have hnz : n ≠ 0 := by linarith
  have hmul : n * s^2 = 1 := by rw [← hsq, mul_inv_cancel₀ hnz]
  refine ⟨hc, hs, hsq, ?_⟩
  nlinarith only [hmul, Real.sin_sq_add_cos_sq (searchAngle m)]

private noncomputable def planeState {m : ℕ} (mark : Reg m) (global : ℝ) (p : ℝ × ℝ) :
    Reg m → ℂ :=
  fun x => (global * if x = mark then p.1 else
    (Real.sin (searchAngle m) / Real.cos (searchAngle m)) * p.2 : ℝ)

/-- A vector with one exceptional coordinate has a two-term sum. -/
private theorem sum_one_exception {I R : Type*} [Fintype I] [DecidableEq I] [Ring R] (i : I)
    (a b : R) :
    (∑ j : I, if j = i then a else b) = a + ((Fintype.card I : R) - 1) * b := by
  have hmem : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← Finset.sum_erase_add _ _ hmem]
  have hsum : ∑ x ∈ (Finset.univ : Finset I).erase i, (if x = i then a else b) =
      ∑ _ ∈ (Finset.univ : Finset I).erase i, b := by
    apply Finset.sum_congr rfl
    intro x hx
    exact ite_eq_right (Finset.mem_erase.mp hx).1
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub hp, Nat.cast_one, ite_eq_left rfl, add_comm]

/-- The uniform register has the stated marked and unmarked coordinates. -/
private theorem plane_prepare {m : ℕ} (hM : 16 ≤ 2^m) (mark : Reg m) :
    Uniform (Reg m) = planeState mark 1 (Real.sin (searchAngle m), Real.cos (searchAngle m)) := by
  obtain ⟨hc, hs, _, _⟩ := searchAngle_facts m hM
  funext x
  have he : Real.sin (searchAngle m) / Real.cos (searchAngle m) * Real.cos (searchAngle m) =
      Real.sin (searchAngle m) := div_mul_cancel₀ _ hc.ne'
  unfold planeState
  change _ = ((1 * (if x = mark then Real.sin (searchAngle m) else
    Real.sin (searchAngle m) / Real.cos (searchAngle m) * Real.cos (searchAngle m)) : ℝ) : ℂ)
  rw [he, ite_self, one_mul, hs, one_div, Complex.ofReal_inv]
  simp only [Uniform, card_reg]

/-- One executed block preserves the marked plane and gives the sign-adjusted Grover step. -/
private theorem plane_execute {m : ℕ} (hM : 16 ≤ 2^m) (i : Fin (2^m)) (global : ℝ) (p : ℝ × ℝ) :
    executedGrover (some i) (planeState ((rawAddress m).symm i) global p) =
      planeState ((rawAddress m).symm i) (-global) (groverPlane (searchAngle m) p) := by
  let n : ℝ := ((2^m : ℕ) : ℝ)
  let s := Real.sin (searchAngle m)
  let c := Real.cos (searchAngle m)
  let mark := (rawAddress m).symm i
  obtain ⟨hc, _, hn, hw⟩ := searchAngle_facts m hM
  change 0 < c at hc
  change n⁻¹ = s^2 at hn
  change (n-1)*s^2 = c^2 at hw
  have horacle (x : Reg m) : some i = some (rawAddress m x) ↔ x = mark := by
    rw [Option.some.injEq, Equiv.eq_symm_apply]
    exact eq_comm
  have hlookup (x : Reg m) :
      wireSign (decide (some i = some (rawAddress m x))) * planeState mark global p x =
      if x = mark then (-(global * p.1) : ℝ) else (global * (s / c * p.2) : ℝ) := by
    by_cases hx : x = mark <;> simp [planeState, wireSign, horacle, hx, s, c]
  have hsum : (∑ x : Reg m,
      wireSign (decide (some i = some (rawAddress m x))) * planeState mark global p x) =
      ((-(global * p.1) + (n-1) * (global * (s / c * p.2)) : ℝ) : ℂ) := by
    simp_rw [hlookup, apply_ite Complex.ofReal]
    rw [sum_one_exception, card_reg]
    unfold n
    push_cast
    rfl
  have hmean : 2 * n⁻¹ * (-(global * p.1) + (n-1) * (global * (s / c * p.2))) =
      2 * global * s * (s * (-p.1) + c * p.2) := by
    rw [hn]
    calc
      _ = 2 * s^2 * (-(global * p.1)) + 2 * global * s * p.2 * ((n-1) * s^2) / c := by ring
      _ = _ := by rw [hw]; field_simp [hc.ne']
  funext x
  simp only [executedGrover]
  rw [hlookup, hsum]
  have hcast : ((2 : ℂ) * ((2^m : ℕ) : ℂ)⁻¹) *
      ((-(global * p.1) + (n-1) * (global * (s / c * p.2)) : ℝ) : ℂ) =
        ((2 * global * s * (s * (-p.1) + c * p.2) : ℝ) : ℂ) := by
    have hcst := congrArg Complex.ofReal hmean
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, n, Complex.ofReal_natCast] using hcst
  rw [hcast]
  by_cases hx : x = mark
  · have hx' : x = (rawAddress m).symm i := hx
    simp only [ite_eq_left hx, planeState, groverPlane, ite_eq_left hx']
    rw [← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    change -(global * p.1) - 2 * global * s * (s * -p.1 + c * p.2) =
      -global * (2 * s * (s * -p.1 + c * p.2) + p.1)
    ring
  · have hx' : x ≠ (rawAddress m).symm i := hx
    simp only [ite_eq_right hx, planeState, groverPlane, ite_eq_right hx']
    rw [← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    change global * (s / c * p.2) - 2 * global * s * (s * -p.1 + c * p.2) =
      -global * (s / c * (2 * c * (s * -p.1 + c * p.2) - p.2))
    field_simp [hc.ne']
    ring

/-- The measured amplitudes of the emitted tape, with its actual global
phase and the exact marked/unmarked Grover coordinates. -/
private theorem measuredAmplitude_marked {m : ℕ} (hM : 16 ≤ 2^m) (i : Fin (2^m)) :
    measuredAmplitude (some i) =
      let r := searchRounds (2^m)
      let θ := searchAngle m
      let α := (2 * (r : ℝ) + 1) * θ
      planeState ((rawAddress m).symm i) ((-1 : ℝ)^r) (Real.sin α, Real.cos α) := by
  rw [measuredAmplitude_iterate]
  let θ := searchAngle m
  let p := (Real.sin θ, Real.cos θ)
  have h (r : ℕ) :
      (executedGrover (some i))^[r] (Uniform (Reg m)) =
        planeState ((rawAddress m).symm i) ((-1 : ℝ)^r) ((groverPlane θ)^[r] p) := by
    induction r with
    | zero => simpa only [Function.iterate_zero, id_eq, pow_zero] using
        plane_prepare hM ((rawAddress m).symm i)
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, plane_execute hM, Function.iterate_succ_apply', pow_succ]
      simp only [mul_neg, mul_one, θ]
  rw [h, groverPlane_iterate]

/-- On a marked material the Born probability of returning that mark is
exactly the square of the amplified marked amplitude. -/
public theorem returnedProbability_mark {m : ℕ} (hM : 16 ≤ 2^m) (i : Fin (2^m)) :
    returnedProbability (some i) (· = some i) =
      Real.sin ((2 * (searchRounds (2^m) : ℝ) + 1) * searchAngle m)^2 := by
  classical
  have hret (x : Reg m) : returnedLabel (some i) x = some i ↔ x = (rawAddress m).symm i := by
    rw [returnedLabel_eq]
    split
    · rename_i h
      have h' := Option.some.inj h
      exact iff_of_true h.symm (by simp only [h', Equiv.symm_apply_apply])
    · rename_i h
      exact iff_of_false (by simp) (fun hx => h (by simp [hx]))
  unfold returnedProbability
  simp_rw [hret]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), measuredAmplitude_marked hM]
  simp only [planeState, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The correct label has probability at least three quarters on a marked
material, including the actual final read and tested word bit. -/
public theorem returnedProbability_mark_lower {m : ℕ} (hM : 16 ≤ 2^m) (i : Fin (2^m)) :
    3 / 4 ≤ returnedProbability (some i) (· = some i) := by
  rw [returnedProbability_mark hM]
  exact searchRounds_success (2^m) hM

/-- A tape run on the empty material leaves a uniform address distribution
and always returns the empty label after reading its measured word. -/
public theorem returnedProbability_empty {m : ℕ} :
    returnedProbability (none : Option (Fin (2^m))) (· = none) = 1 := by
  classical
  have hM : 0 < (2 : ℕ)^m := by positivity
  have hn : (((2^m : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hM.ne'
  have const_step (v : ℂ) :
      executedGrover (none : Option (Fin (2^m))) (fun _ => v) = fun _ => -v := by
    funext x
    simp only [executedGrover, reduceCtorEq, decide_false, wireSign, Bool.false_eq_true,
      ite_false, one_mul, Finset.sum_const, Finset.card_univ, card_reg, nsmul_eq_mul]
    field_simp [hn]
    ring
  let u := (Real.sqrt ((2^m : ℕ) : ℝ) : ℂ)⁻¹
  have hunif : Uniform (Reg m) = fun _ => u := by
    funext a
    simp only [Uniform, card_reg, u]
  have hiter (r : ℕ) :
      (executedGrover (none : Option (Fin (2^m))))^[r] (Uniform (Reg m)) =
        fun _ => (-1 : ℂ)^r * u := by
    induction r with
    | zero => simpa using hunif
    | succ r ih => rw [Function.iterate_succ_apply', ih, const_step, pow_succ]; simp
  have hnorm (a : Reg m) : ‖measuredAmplitude (none : Option (Fin (2^m))) a‖ = ‖Uniform (Reg m) a‖ := by
    rw [measuredAmplitude_iterate, hiter, hunif, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  unfold returnedProbability
  simp_rw [returnedLabel_eq, reduceCtorEq, ite_false, ite_true, hnorm]
  exact normalized_uniform (by rw [card_reg]; positivity)

/-- The measured address amplitudes have total Born mass one. -/
public theorem measuredAmplitude_normalized {m : ℕ} (hM : 16 ≤ 2^m)
    (label : Option (Fin (2^m))) : Normalized (measuredAmplitude label) := by
  classical
  cases label with
  | none =>
    have h := @returnedProbability_empty m
    simpa only [returnedProbability, returnedLabel_eq, reduceCtorEq, ite_false, ite_true, Normalized] using h
  | some i =>
    rw [measuredAmplitude_marked hM]
    let n : ℝ := ((2^m : ℕ) : ℝ)
    let s := Real.sin (searchAngle m)
    let c := Real.cos (searchAngle m)
    let r := searchRounds (2^m)
    let α := (2 * (r : ℝ) + 1) * searchAngle m
    let mark := (rawAddress m).symm i
    obtain ⟨hc, _, _, hu⟩ := searchAngle_facts m hM
    change 0 < c at hc
    change (n-1)*s^2 = c^2 at hu
    have hweights : (n - 1) * (s / c)^2 = 1 := by
      rw [div_pow, ← mul_div_assoc, hu, div_self (pow_ne_zero _ hc.ne')]
    have hsign : ((-1 : ℝ)^r)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hpoint (x : Reg m) :
        ‖planeState mark ((-1 : ℝ)^r) (Real.sin α, Real.cos α) x‖^2 =
        if x = mark then Real.sin α ^ 2 else (s/c)^2 * Real.cos α ^ 2 := by
      unfold planeState
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsign, one_mul]
      by_cases hx : x = mark <;> simp [hx, mul_pow, s, c]
    change (∑ a : Reg m, ‖planeState mark ((-1 : ℝ)^r) (Real.sin α, Real.cos α) a‖^2) = 1
    simp_rw [hpoint]
    rw [sum_one_exception, card_reg]
    change Real.sin α ^ 2 + (n - 1) * ((s / c)^2 * Real.cos α ^ 2) = 1
    rw [← mul_assoc, hweights, one_mul]
    exact Real.sin_sq_add_cos_sq α

open scoped Classical in
/-- Validation has only two outcomes on a marked material. This is the
probability law, evaluated at any event on the returned label. -/
public theorem marked_return_law {m : ℕ} (hM : 16 ≤ 2^m) (i : Fin (2^m))
    (p : Option (Fin (2^m)) → Prop) :
    returnedProbability (some i) p =
      (if p (some i) then returnedProbability (some i) (· = some i) else 0) +
      (if p none then 1 - returnedProbability (some i) (· = some i) else 0) := by
  classical
  let W : Reg m → ℝ := fun a => ‖measuredAmplitude (some i) a‖^2
  have hx (a : Reg m) : returnedLabel (some i) a = some i ∨ returnedLabel (some i) a = none := by
    rw [returnedLabel_eq]
    split
    · rename_i h
      exact Or.inl h.symm
    · exact Or.inr rfl
  have hn : (∑ a : Reg m, W a) = 1 := measuredAmplitude_normalized hM (some i)
  have hmark : (∑ a : Reg m, if returnedLabel (some i) a = some i then W a else 0) =
      returnedProbability (some i) (· = some i) := by
    unfold returnedProbability
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : returnedLabel (some i) a = some i <;> simp [ha, W]
  have hsplit :
      (∑ a : Reg m, if returnedLabel (some i) a = none then W a else 0) =
      1 - returnedProbability (some i) (· = some i) := by
    have hsum :
        (∑ a : Reg m, if returnedLabel (some i) a = none then W a else 0) +
        (∑ a : Reg m, if returnedLabel (some i) a = some i then W a else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hn]
      apply Finset.sum_congr rfl
      intro a _
      rcases hx a with h | h <;> simp [h]
    rw [← hmark]
    exact eq_sub_of_add_eq hsum
  change (∑ a : Reg m, if p (returnedLabel (some i) a) then W a else 0) = _
  have hpoint (a : Reg m) :
      (if p (returnedLabel (some i) a) then W a else 0) =
        (if p (some i) then (if returnedLabel (some i) a = some i then W a else 0) else 0) +
        (if p none then (if returnedLabel (some i) a = none then W a else 0) else 0) := by
    rcases hx a with h | h <;> by_cases h₁ : p (some i) <;> by_cases h₂ : p none <;> simp [h, h₁, h₂]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  by_cases h₁ : p (some i) <;> by_cases h₂ : p none <;>
    simp only [h₁, h₂, ite_true, ite_false, Finset.sum_const_zero, hsplit, hmark]


/-- Born events are monotone in a predicate on the actual measured result. -/
public theorem returnedProbability_mono {m : ℕ} (label : Option (Fin (2^m)))
    {p q : Option (Fin (2^m)) → Prop} (h : ∀ a, p a → q a) :
    returnedProbability label p ≤ returnedProbability label q := by
  classical
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : p (returnedLabel label a)
  · rw [ite_eq_left hp, ite_eq_left (h _ hp)]
  · rw [ite_eq_right hp]
    split
    · positivity
    · exact le_refl _

/-- A uniform classical evaluator consumes the label returned by the quantum
tape. If it is accurate on every corresponding material, the executed phase
certificate is correct with probability at least two thirds. -/
public theorem evaluated_tape_success {m : ℕ} (hM : 16 ≤ 2^m)
    (evaluate : Option (Fin (2^m)) → ℚ)
    (valid : Option (Fin (2^m)) → ℚ → Prop)
    (hvalid : ∀ label, valid label (evaluate label)) :
    ∀ material, 2 / 3 ≤ returnedProbability material (fun observed => valid material (evaluate observed)) := by
  intro material
  have h : 2 / 3 ≤ returnedProbability material (· = material) := by
    cases material with
    | none => rw [returnedProbability_empty]; norm_num
    | some i => exact (by norm_num : (2 : ℝ) / 3 ≤ 3 / 4).trans (returnedProbability_mark_lower hM i)
  exact h.trans (returnedProbability_mono material fun a ha => ha ▸ hvalid material)


end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
