module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGateIR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Single-exchange coherent search

The circuit generator enumerates wires and iterations. Its only material
operation is a raw XOR read, including the inverse and terminal validation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The emitted reflection uses no raw queries and has the specified length. -/
public theorem zeroPhaseIR_counts (m : ℕ) :
    (zeroPhaseIR m).countP SearchInstruction.isRaw = 0 ∧ (zeroPhaseIR m).length = 4 * m + 3 := by
  simp [zeroPhaseIR, List.countP_append, List.countP_reverse, List.countP_map,
    Function.comp_def, SearchInstruction.isRaw]
  omega

/-- Each complete Grover block consists of two actual raw reads and the
explicit elementary diffusion gates. -/
public theorem groverIR_counts (m : ℕ) :
    (groverIR m).countP SearchInstruction.isRaw = 2 ∧ (groverIR m).length = 6 * m + 6 := by
  simp [groverIR, uniformIR, List.countP_append, List.countP_map, Function.comp_def,
    SearchInstruction.isRaw, List.countP_cons, (zeroPhaseIR_counts m).1, (zeroPhaseIR_counts m).2]
  omega

/-- Raw access and gate count come from the very tape emitted for every
promised material, with no traversal of the candidate set. -/
public theorem blochSearchIR_counts (m : ℕ) :
    let r := searchRounds (2^m)
    (blochSearchIR m).countP SearchInstruction.isRaw = 2 * r + 1 ∧
      (blochSearchIR m).length = m + r * (6 * m + 6) + 3 := by
  have reps (r : ℕ) :
      ((List.replicate r (groverIR m)).flatten).countP SearchInstruction.isRaw = 2 * r ∧
        ((List.replicate r (groverIR m)).flatten).length = r * (6 * m + 6) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons]
      constructor
      · simp [List.countP_append, ih.1, (groverIR_counts m).1]
        omega
      · simp only [List.length_append, ih.2, (groverIR_counts m).2, Nat.succ_mul]
        omega
  simp [blochSearchIR, uniformIR, List.countP_append, List.countP_map,
    Function.comp_def, SearchInstruction.isRaw, List.countP_cons, (reps _).1, (reps _).2]
  omega

/-- The two raw reads uncompute the loaded word, and the phase bit is true
exactly at the unique marked address. -/
public theorem readRepresentative_mark {M : ℕ} (label : Option (Fin M)) (i : Fin M) :
    readRepresentative label i (readRepresentative label i 0) = 0 ∧
      (readRepresentative label i 0).testBit 13 = decide (label = some i) := by
  by_cases h : label = some i <;> simp [readRepresentative, representativeWord, h] <;> decide

/-- The two-dimensional search step is the mark phase followed by reflection
in the prepared direction. Coordinates are marked and normalized unmarked. -/
@[expose] public noncomputable def groverPlane (angle : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  let s := Real.sin angle
  let c := Real.cos angle
  let projection := s * (-a.1) + c * a.2
  (2 * s * projection + a.1, 2 * c * projection - a.2)

/-- The exact marked and unmarked coordinates after r executed Grover blocks. -/
public theorem groverPlane_iterate (angle : ℝ) (r : ℕ) :
    (groverPlane angle)^[r] (Real.sin angle, Real.cos angle) =
      (Real.sin ((2 * (r : ℝ) + 1) * angle), Real.cos ((2 * (r : ℝ) + 1) * angle)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : (2 * ((r + 1 : ℕ) : ℝ) + 1) * angle =
        ((2 * (r : ℝ) + 1) * angle) + 2 * angle := by push_cast; ring
    rw [h, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    apply Prod.ext <;> simp only [groverPlane] <;> nlinarith only [
      congrArg (fun x => x * Real.sin ((2 * (r : ℝ) + 1) * angle)) (Real.sin_sq_add_cos_sq angle),
      congrArg (fun x => x * Real.cos ((2 * (r : ℝ) + 1) * angle)) (Real.sin_sq_add_cos_sq angle)]

/-- The exact integer schedule lies between the two real square-root cutoffs. -/
public theorem searchRounds_enclosure (M : ℕ) :
    4 * (searchRounds M : ℝ) ≤ 3 * Real.sqrt (M : ℝ) ∧
    3 * Real.sqrt (M : ℝ) < 4 * ((searchRounds M : ℝ) + 1) := by
  let u := Nat.sqrt (9 * M)
  have h₁ : 4 * searchRounds M ≤ u := by
    change 4 * (u / 4) ≤ u
    omega
  have h₂ : u + 1 ≤ 4 * (searchRounds M + 1) := by
    change u + 1 ≤ 4 * (u / 4 + 1)
    omega
  have hu₁ : (u : ℝ) * u ≤ 9 * (M : ℝ) := by exact_mod_cast Nat.sqrt_le (9 * M)
  have hu₂ : 9 * (M : ℝ) < ((u : ℝ) + 1) * ((u : ℝ) + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt (9 * M)
  have hroot := Real.sq_sqrt (show 0 ≤ (M : ℝ) by positivity)
  have hpos := Real.sqrt_nonneg (M : ℝ)
  have hl : (u : ℝ) ≤ 3 * Real.sqrt (M : ℝ) := by
    by_contra! hn
    have := mul_self_lt_mul_self (by positivity : 0 ≤ 3 * Real.sqrt (M : ℝ)) hn
    nlinarith only [hu₁, hroot, this]
  have hu : 3 * Real.sqrt (M : ℝ) < (u : ℝ) + 1 := by
    by_contra! hn
    have := mul_self_le_mul_self (by positivity : 0 ≤ (u : ℝ) + 1) hn
    nlinarith only [hroot, hu₂, this]
  exact ⟨(by exact_mod_cast h₁ : 4 * (searchRounds M : ℝ) ≤ (u : ℝ)).trans hl,
    hu.trans_le (by exact_mod_cast h₂)⟩

/-- The bounded-error search probability is derived from the same integer
round count used by the circuit emitter. -/
public theorem searchRounds_success (M : ℕ) (hM : 16 ≤ M) :
    3 / 4 ≤ (Real.sin ((2 * (searchRounds M : ℝ) + 1) *
      Real.arcsin (1 / Real.sqrt (M : ℝ))))^2 := by
  let root := Real.sqrt (M : ℝ)
  have hr : 4 ≤ root := by
    have h : (16 : ℝ) ≤ M := by exact_mod_cast hM
    have hs := Real.sqrt_le_sqrt h
    have h16 : (16 : ℝ) = (4 : ℝ)^2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)] at hs
    exact hs
  have hrp : 0 < root := by linarith
  let x := 1 / root
  let a := Real.arcsin x
  have hx : 0 ≤ x := by positivity
  have hx₄ : x ≤ 1 / 4 := by
    dsimp [x]
    apply (div_le_iff₀ hrp).mpr
    linarith
  have hxRange : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha₀ : 0 ≤ a := Real.arcsin_nonneg.mpr hx
  have haL : x ≤ a := by
    have hs := Real.sin_le ha₀
    dsimp [a] at hs
    rwa [Real.sin_arcsin hxRange.1 hxRange.2] at hs
  let upper := (8 / 7 : ℝ) * x
  have hupper : 0 ≤ upper ∧ upper ≤ 2 / 7 := by dsimp [upper]; constructor <;> linarith
  have hua : a ≤ upper := by
    have ht := Real.sin_ge_sub_cube hupper.1
    have hs : upper^2 ≤ (2 / 7 : ℝ)^2 := pow_le_pow_left₀ hupper.1 hupper.2 2
    have hmul := mul_le_mul_of_nonneg_right hs hupper.1
    have hcomp : x ≤ Real.sin upper := by
      dsimp [upper] at ht hmul
      nlinarith only [ht, hmul, hx]
    exact (Real.arcsin_le_iff_le_sin hxRange
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).mpr hcomp
  obtain ⟨hrL, hrU⟩ := searchRounds_enclosure M
  change 4 * (searchRounds M : ℝ) ≤ 3 * root at hrL
  change 3 * root < 4 * ((searchRounds M : ℝ) + 1) at hrU
  let A := (2 * (searchRounds M : ℝ) + 1) * a
  have hA₁ : 5 / 4 ≤ A := by
    have hh : (5 / 4 : ℝ) ≤ (2 * (searchRounds M : ℝ) + 1) * x := by
      dsimp [x]
      rw [mul_one_div, le_div_iff₀ hrp]
      linarith only [hr, hrU]
    exact hh.trans (mul_le_mul_of_nonneg_left haL (by positivity))
  have hA₂ : A ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hua (by positivity)).trans ?_
    dsimp [upper, x]
    rw [← mul_assoc, mul_one_div, div_le_iff₀ hrp]
    linarith only [hr, hrL]
  have hleft : Real.pi / 3 ≤ A := by linarith only [Real.pi_lt_d2, hA₁]
  have hright : A ≤ 2 * Real.pi / 3 := by linarith only [Real.pi_gt_three, hA₂]
  have hs : Real.sin (Real.pi / 3) ≤ Real.sin A := by
    by_cases h : A ≤ Real.pi / 2
    · exact Real.monotoneOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], h⟩ hleft
    · rw [← Real.sin_pi_sub A]
      exact Real.monotoneOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hsq := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hs 2
  rwa [Real.sq_sin_pi_div_three] at hsq

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
