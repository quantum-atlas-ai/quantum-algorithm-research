module

public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterPauliResearch

open Matrix




open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Matching through degree four leaves the actual normalized fifth coefficient.
The remainder starts at degree six; degree-five matching is not assumed. -/
theorem matching_four_sixth_remainder (xs ys : List (Matrix I I ℂ))
    (hc : ∀ n : ℕ, n ≤ 4 → suzukiSeries xs n = suzukiSeries ys n) (t : ℝ) :
    ‖suzukiExponentialWord xs t - suzukiExponentialWord ys t -
        t^5 • (suzukiSeries xs 5 - suzukiSeries ys 5)‖ ≤
      (Real.exp (|t| * suzukiMass xs) * suzukiMass xs ^ 6 +
        Real.exp (|t| * suzukiMass ys) * suzukiMass ys ^ 6) * |t|^6 / 720 := by
  have hlow : (∑ n ∈ Finset.range 5, t^n • suzukiSeries xs n) =
      ∑ n ∈ Finset.range 5, t^n • suzukiSeries ys n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hc n (by have := Finset.mem_range.mp hn; omega)]
  have hpoly :
      (∑ n ∈ Finset.range 6, t^n • suzukiSeries xs n) -
        (∑ n ∈ Finset.range 6, t^n • suzukiSeries ys n) =
          t^5 • (suzukiSeries xs 5 - suzukiSeries ys 5) := by
    rw [Finset.sum_range_succ (n := 5), Finset.sum_range_succ (n := 5), hlow, smul_sub]
    abel
  have he : suzukiExponentialWord xs t - suzukiExponentialWord ys t -
        t^5 • (suzukiSeries xs 5 - suzukiSeries ys 5) =
      (suzukiExponentialWord xs t - ∑ n ∈ Finset.range 6, t^n • suzukiSeries xs n) -
        (suzukiExponentialWord ys t - ∑ n ∈ Finset.range 6, t^n • suzukiSeries ys n) := by
    rw [← hpoly]
    abel
  rw [he]
  calc
    _ ≤ ‖suzukiExponentialWord xs t - ∑ n ∈ Finset.range 6, t^n • suzukiSeries xs n‖ +
        ‖suzukiExponentialWord ys t - ∑ n ∈ Finset.range 6, t^n • suzukiSeries ys n‖ :=
      norm_sub_le _ _
    _ ≤ Real.exp (|t| * suzukiMass xs) * (|t| * suzukiMass xs)^6 / (Nat.factorial 6 : ℝ) +
        Real.exp (|t| * suzukiMass ys) * (|t| * suzukiMass ys)^6 / (Nat.factorial 6 : ℝ) :=
      add_le_add (general_trotter_taylor_tail xs t 6) (general_trotter_taylor_tail ys t 6)
    _ = _ := by norm_num [Nat.factorial, mul_pow]; ring

/-- An explicit small-window inflation bound, including zero. -/
private theorem exp_small_bound (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/1000) :
    Real.exp x ≤ (1000/999 : ℝ) := by
  have h := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith : x < 1)
  calc
    Real.exp x ≤ 1 / (1 - x) := h
    _ ≤ 1000/999 := by
      apply (div_le_iff₀ (by linarith : 0 < 1-x)).2
      linarith

/-- A quantitative sixth remainder for matching words on a signed time window. -/
theorem matching_four_sixth_small (xs ys : List (Matrix I I ℂ))
    (hc : ∀ n : ℕ, n ≤ 4 → suzukiSeries xs n = suzukiSeries ys n)
    (hx : suzukiMass xs ≤ 14/3) (hy : suzukiMass ys ≤ 2)
    (t : ℝ) (ht : |t| ≤ 1/5000) :
    ‖suzukiExponentialWord xs t - suzukiExponentialWord ys t -
      t^5 • (suzukiSeries xs 5 - suzukiSeries ys 5)‖ ≤ 15 * |t|^6 := by
  have hm0 := general_trotter_mass_nonneg xs
  have hn0 := general_trotter_mass_nonneg ys
  have hxsmall : |t| * suzukiMass xs ≤ 1/1000 := by
    calc
      _ ≤ (1/5000 : ℝ) * (14/3) :=
        mul_le_mul ht hx hm0 (by norm_num)
      _ ≤ _ := by norm_num
  have hysmall : |t| * suzukiMass ys ≤ 1/1000 := by
    calc
      _ ≤ (1/5000 : ℝ) * 2 := mul_le_mul ht hy hn0 (by norm_num)
      _ ≤ _ := by norm_num
  have he := exp_small_bound _ (mul_nonneg (abs_nonneg _) hm0) hxsmall
  have hf := exp_small_bound _ (mul_nonneg (abs_nonneg _) hn0) hysmall
  have hp : suzukiMass xs^6 ≤ (14/3 : ℝ)^6 := by gcongr
  have hq : suzukiMass ys^6 ≤ (2 : ℝ)^6 := by gcongr
  have hmp := mul_le_mul he hp (pow_nonneg hm0 _) (by norm_num : 0 ≤ (1000/999 : ℝ))
  have hnq := mul_le_mul hf hq (pow_nonneg hn0 _) (by norm_num : 0 ≤ (1000/999 : ℝ))
  have hconstant :
      (Real.exp (|t| * suzukiMass xs) * suzukiMass xs^6 +
        Real.exp (|t| * suzukiMass ys) * suzukiMass ys^6) / 720 ≤ 15 := by
    norm_num at hmp hnq
    linarith
  have h := matching_four_sixth_remainder xs ys hc t
  calc
    _ ≤ (Real.exp (|t| * suzukiMass xs) * suzukiMass xs^6 +
        Real.exp (|t| * suzukiMass ys) * suzukiMass ys^6) * |t|^6 / 720 := h
    _ = ((Real.exp (|t| * suzukiMass xs) * suzukiMass xs^6 +
        Real.exp (|t| * suzukiMass ys) * suzukiMass ys^6) / 720) * |t|^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (by positivity)

/-- A sixth remainder and quantitative leading norm imply genuine local bounds. -/
theorem sixth_remainder_two_sided (E C : Matrix I I ℂ) (t : ℝ)
    (ht : |t| ≤ 1/5000) (hc : (3/250 : ℝ) < ‖C‖)
    (hrem : ‖E - t^5 • C‖ ≤ 15*|t|^6) :
    (3/4 : ℝ)*‖C‖*|t|^5 ≤ ‖E‖ ∧
      ‖E‖ ≤ (5/4 : ℝ)*‖C‖*|t|^5 := by
  have hn : ‖t^5 • C‖ = |t|^5*‖C‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have hs : 15*|t|^6 ≤ (‖C‖/4)*|t|^5 := by
    calc
      _ = (15*|t|)*|t|^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hl := norm_sub_norm_le (t^5 • C) E
  rw [norm_sub_rev, hn] at hl
  have hu : ‖E‖ ≤ ‖E-t^5 • C‖ + ‖t^5 • C‖ := by
    calc
      _ = ‖(E-t^5 • C)+t^5 • C‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [hn] at hu
  constructor <;> nlinarith only [hl, hu, hrem, hs]

/-- A noncommutative transport remainder about a fixed matrix direction. -/
theorem contraction_power_centered (U V D : Matrix I I ℂ)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (r : ℕ) :
    ‖U^r - V^r - (r : ℝ) • D‖ ≤
      (r : ℝ)*‖U-V-D‖ +
        ((r : ℝ)*((r : ℝ)-1)/2)*‖D‖*(‖U-1‖+‖V-1‖) := by
  have h_one : ‖(1 : Matrix I I ℂ)‖ ≤ 1 :=
    l2_norm_unitary_le_one (one_mem (Matrix.unitaryGroup I ℂ))
  induction r with
  | zero => simp
  | succ r ih =>
    have hVpow : ‖V^r‖ ≤ 1 := l2_norm_pow_le_one V hV r
    have hVdiff : ‖V^r-1‖ ≤ (r : ℝ)*‖V-1‖ := by
      simpa only [one_pow] using! l2_norm_pow_sub_pow_le V 1 hV h_one r
    have hid :
        U^(r+1)-V^(r+1)-((r+1 : ℕ) : ℝ) • D =
          U*(U^r-V^r-(r : ℝ) • D) +
          (U-V-D)*V^r + D*(V^r-1) + (r : ℝ) • ((U-1)*D) := by
      simp only [pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        mul_sub, sub_mul, Matrix.mul_smul, smul_sub,
        mul_one, one_mul]
      abel
    have h1 : ‖U*(U^r-V^r-(r : ℝ) • D)‖ ≤ ‖U^r-V^r-(r : ℝ) • D‖ :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (U^r-V^r-(r : ℝ) • D)])
    have h2 : ‖(U-V-D)*V^r‖ ≤ ‖U-V-D‖ :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (U-V-D)])
    have h3 : ‖D*(V^r-1)‖ ≤ ‖D‖*((r : ℝ)*‖V-1‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hVdiff (norm_nonneg _))
    have h4 : ‖(r : ℝ) • ((U-1)*D)‖ ≤ (r : ℝ)*‖U-1‖*‖D‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg r)).trans_eq
        (by ring)
    rw [hid]
    calc
      _ ≤ ‖U*(U^r-V^r-(r : ℝ) • D)+(U-V-D)*V^r+D*(V^r-1)‖ +
          ‖(r : ℝ) • ((U-1)*D)‖ := norm_add_le _ _
      _ ≤ (‖U*(U^r-V^r-(r : ℝ) • D)+(U-V-D)*V^r‖+‖D*(V^r-1)‖) +
          ‖(r : ℝ) • ((U-1)*D)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖U*(U^r-V^r-(r : ℝ) • D)‖+‖(U-V-D)*V^r‖)+‖D*(V^r-1)‖) +
          ‖(r : ℝ) • ((U-1)*D)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖U^r-V^r-(r : ℝ) • D‖+‖U-V-D‖ +
          ‖D‖*((r : ℝ)*‖V-1‖)+(r : ℝ)*‖U-1‖*‖D‖ :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ ≤ _ := by
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith only [ih]

/-- The centered transport remains a quarter of the leading term in total time. -/
theorem centered_power_small (U V C : Matrix I I ℂ) (h : ℝ) (r : ℕ)
    (hr : 0 < r) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hc : (3/250 : ℝ) < ‖C‖)
    (hrem : ‖U-V-h^5 • C‖ ≤ 15*|h|^6)
    (hinc : ‖U-1‖+‖V-1‖ ≤ 8*|h|)
    (htotal : (r : ℝ)*|h| ≤ 1/5000) :
    ‖U^r-V^r-((r : ℝ)*h^5) • C‖ ≤ (1/4 : ℝ)*(r : ℝ)*‖C‖*|h|^5 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hn : ‖h^5 • C‖ = |h|^5*‖C‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have hp := contraction_power_centered U V (h^5 • C) hU hV r
  rw [smul_smul, hn] at hp
  have hcoef : 0 ≤ (r : ℝ)*((r : ℝ)-1)/2 := by positivity
  have hbudget : 15+4*‖C‖*((r : ℝ)-1) ≤ 1250*‖C‖*(r : ℝ) := by
    have hprod : 0 ≤ ‖C‖*((r : ℝ)-1) := mul_nonneg (norm_nonneg _) (by linarith)
    nlinarith only [hc, hprod]
  have htime : 1250*(r : ℝ)*|h| ≤ (1/4 : ℝ) := by linarith
  calc
    _ ≤ (r : ℝ)*‖U-V-h^5 • C‖+
        ((r : ℝ)*((r : ℝ)-1)/2)*(|h|^5*‖C‖)*(‖U-1‖+‖V-1‖) := hp
    _ ≤ (r : ℝ)*(15*|h|^6)+
        ((r : ℝ)*((r : ℝ)-1)/2)*(|h|^5*‖C‖)*(8*|h|) :=
      add_le_add (mul_le_mul_of_nonneg_left hrem hr0)
        (mul_le_mul_of_nonneg_left hinc (by positivity))
    _ = (r : ℝ)*(15+4*‖C‖*((r : ℝ)-1))*|h|^6 := by ring
    _ ≤ (r : ℝ)*(1250*‖C‖*(r : ℝ))*|h|^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hr0) (by positivity)
    _ = (1250*(r : ℝ)*|h|)*((r : ℝ)*‖C‖*|h|^5) := by ring
    _ ≤ (1/4 : ℝ)*((r : ℝ)*‖C‖*|h|^5) :=
      mul_le_mul_of_nonneg_right htime (by positivity)
    _ = _ := by ring

/-- Two-sided power error follows from the matrix-centered transport estimate. -/
theorem centered_power_two_sided (U V C : Matrix I I ℂ) (h : ℝ) (r : ℕ)
    (hr : 0 < r) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hc : (3/250 : ℝ) < ‖C‖)
    (hrem : ‖U-V-h^5 • C‖ ≤ 15*|h|^6)
    (hinc : ‖U-1‖+‖V-1‖ ≤ 8*|h|)
    (htotal : (r : ℝ)*|h| ≤ 1/5000) :
    (3/4 : ℝ)*((r : ℝ)*‖C‖*|h|^5) ≤ ‖U^r-V^r‖ ∧
      ‖U^r-V^r‖ ≤ (5/4 : ℝ)*((r : ℝ)*‖C‖*|h|^5) := by
  have he := centered_power_small U V C h r hr hU hV hc hrem hinc htotal
  have hn : ‖((r : ℝ)*h^5) • C‖ = (r : ℝ)*‖C‖*|h|^5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_pow]
    ring
  have hl := norm_sub_norm_le (((r : ℝ)*h^5) • C) (U^r-V^r)
  rw [norm_sub_rev (((r : ℝ)*h^5) • C) (U^r-V^r), hn] at hl
  have hu : ‖U^r-V^r‖ ≤ ‖U^r-V^r-((r : ℝ)*h^5) • C‖+
      ‖((r : ℝ)*h^5) • C‖ := by
    calc
      _ = ‖(U^r-V^r-((r : ℝ)*h^5) • C)+((r : ℝ)*h^5) • C‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [hn] at hu
  constructor <;> nlinarith only [he, hl, hu]

private theorem word_increment_small (xs : List (Matrix I I ℂ))
    (hx : suzukiMass xs ≤ 5) (t : ℝ) (ht : |t| ≤ 1/5000) :
    ‖suzukiExponentialWord xs t - 1‖ ≤ (1000/999 : ℝ)*suzukiMass xs*|t| := by
  have hm := general_trotter_mass_nonneg xs
  have hsmall : |t| *suzukiMass xs ≤ 1/1000 := by
    calc
      _ ≤ (1/5000 : ℝ)*5 := mul_le_mul ht hx hm (by norm_num)
      _ = _ := by norm_num
  have hexp : Real.exp (|t| *suzukiMass xs) ≤ (1000/999 : ℝ) := by
    calc
      _ ≤ 1/(1-|t| *suzukiMass xs) :=
        Real.exp_bound_div_one_sub_of_interval (mul_nonneg (abs_nonneg _) hm) (by linarith)
      _ ≤ _ := by
        apply (div_le_iff₀ (by linarith : 0 < 1-|t| *suzukiMass xs)).2
        linarith
  have htail : ‖suzukiExponentialWord xs t-1‖ ≤
      Real.exp (|t| *suzukiMass xs)*(|t| *suzukiMass xs) := by
    simpa using! general_trotter_taylor_tail xs t 1
  calc
    _ ≤ Real.exp (|t| *suzukiMass xs)*(|t| *suzukiMass xs) := htail
    _ ≤ (1000/999 : ℝ)*(|t| *suzukiMass xs) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) hm)
    _ = _ := by ring

theorem word_pair_increment_small (xs ys : List (Matrix I I ℂ))
    (hx : suzukiMass xs ≤ 14/3) (hy : suzukiMass ys ≤ 2)
    (t : ℝ) (ht : |t| ≤ 1/5000) :
    ‖suzukiExponentialWord xs t-1‖+‖suzukiExponentialWord ys t-1‖ ≤ 8*|t| := by
  calc
    _ ≤ (1000/999 : ℝ)*suzukiMass xs*|t|+
        (1000/999 : ℝ)*suzukiMass ys*|t| :=
      add_le_add (word_increment_small xs (by linarith) t ht)
        (word_increment_small ys (by linarith) t ht)
    _ = ((1000/999 : ℝ)*(suzukiMass xs+suzukiMass ys))*|t| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Common real strength commutes with every recursive Suzuki generator layer. -/
theorem recursiveSuzukiGenerators_map_smul {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) (a : ℝ) :
    recursiveSuzukiGenerators (hs.map (fun X => a • X)) k =
      (recursiveSuzukiGenerators hs k).map (fun X => a • X) := by
  induction k with
  | zero =>
    simp [recursiveSuzukiGenerators, List.map_map, Function.comp_def, smul_smul, mul_comm]
  | succ k ih =>
    simp [recursiveSuzukiGenerators, ih, List.map_map, Function.comp_def, smul_smul, mul_comm]

/-- Equality of the actual lists, including zero strength and zero repetitions. -/
theorem recursiveSuzukiWord_map_smul {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k : ℕ) (a t : ℝ) (r : ℕ) :
    recursiveSuzukiWord (hs.map (fun X => a • X)) k t r =
      recursiveSuzukiWord hs k (a*t) r := by
  have hscale : (t/(r : ℝ))*a = (a*t)/(r : ℝ) := by
    simp only [div_eq_mul_inv]
    ring
  simp only [recursiveSuzukiWord, recursiveSuzukiGenerators_map_smul,
    List.map_map, Function.comp_def, smul_smul, hscale]

/-- An involution reversing a generator forces its exponential to have determinant one. -/
theorem det_exp_eq_one_of_sign_conjugation
    (K A : Matrix (Fin 2) (Fin 2) ℂ)
    (hK : K * K = 1) (hA : K * A * K = -A) :
    Matrix.det (NormedSpace.exp A) = 1 := by
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨K, K, hK, hK⟩
  have hk : K.det * K.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using! congrArg Matrix.det hK
  have hsym : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      K * B * K = -B →
      Matrix.det (NormedSpace.exp (-B)) = Matrix.det (NormedSpace.exp B) := by
    intro B hB
    have he := Matrix.exp_units_conj U B
    change NormedSpace.exp (K * B * K) = K * NormedSpace.exp B * K at he
    rw [hB] at he
    rw [he, Matrix.det_mul, Matrix.det_mul]
    calc
      K.det * (NormedSpace.exp B).det * K.det =
          (K.det * K.det) * (NormedSpace.exp B).det := by ring
      _ = _ := by rw [hk, one_mul]
  let B := (1 / 2 : ℝ) • A
  have hb : K * B * K = -B := by
    simp only [B, Matrix.mul_smul, Matrix.smul_mul, hA, smul_neg]
  have hadd : B + B = A := by
    dsimp [B]
    rw [← add_smul]
    norm_num
  have hcancel : NormedSpace.exp B * NormedSpace.exp (-B) = 1 := by
    rw [← Matrix.exp_add_of_commute B (-B) (Commute.refl B).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    Matrix.det (NormedSpace.exp A) =
        Matrix.det (NormedSpace.exp B * NormedSpace.exp B) := by
      rw [← Matrix.exp_add_of_commute B B (Commute.refl B), hadd]
    _ = (NormedSpace.exp B).det * (NormedSpace.exp B).det := Matrix.det_mul _ _
    _ = (NormedSpace.exp B).det * (NormedSpace.exp (-B)).det := by rw [hsym B hb]
    _ = 1 := by rw [← Matrix.det_mul, hcancel, Matrix.det_one]

theorem recursiveSuzukiGenerators_sign_conjugation
    (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : List (Matrix (Fin 2) (Fin 2) ℂ)) (k : ℕ)
    (hhs : ∀ X ∈ hs, K * X * K = -X) :
    ∀ X ∈ recursiveSuzukiGenerators hs k, K * X * K = -X := by
  have scale : ∀ (xs : List (Matrix (Fin 2) (Fin 2) ℂ)) (a : ℝ),
      (∀ X ∈ xs, K * X * K = -X) →
      ∀ Y ∈ xs.map (fun X => a • X), K * Y * K = -Y := by
    intro xs a hxs Y hY
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    simp only [Matrix.mul_smul, Matrix.smul_mul, hxs X hX, smul_neg]
  induction k with
  | zero =>
    intro X hX
    rcases List.mem_append.mp hX with hX | hX
    · exact scale hs (1/2) hhs X hX
    · exact scale hs.reverse (1/2) (by simpa using! hhs) X hX
  | succ k ih =>
    intro X hX
    simp only [recursiveSuzukiGenerators, List.mem_append] at hX
    rcases hX with (((hX | hX) | hX) | hX) | hX
    all_goals first
      | exact scale _ (recursiveSuzukiScale k) ih X hX
      | exact scale _ (1 - 4 * recursiveSuzukiScale k) ih X hX

theorem paired_unit_circle_values (z : Fin 2 → ℂ)
    (hn : ∀ j, ‖z j‖ = 1) (hm : z 0 * z 1 = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧
      ((z 0 = Complex.exp (Complex.I * (θ : ℂ)) ∧
        z 1 = Complex.exp (Complex.I * (-(θ : ℂ)))) ∨
       (z 1 = Complex.exp (Complex.I * (θ : ℂ)) ∧
        z 0 = Complex.exp (Complex.I * (-(θ : ℂ))))) := by
  let φ : ℝ := Complex.arg (z 0)
  have hz0 : z 0 = Complex.exp (Complex.I * (φ : ℂ)) := by
    simpa [φ, hn 0, mul_comm] using!
      (Complex.norm_mul_exp_arg_mul_I (z 0)).symm
  have hz1 : z 1 = Complex.exp (Complex.I * (-(φ : ℂ))) := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (Complex.I * (φ : ℂ)))
    calc
      Complex.exp (Complex.I * (φ : ℂ)) * z 1 = z 0 * z 1 := by rw [hz0]
      _ = 1 := hm
      _ = Complex.exp (Complex.I * (φ : ℂ)) *
          Complex.exp (Complex.I * (-(φ : ℂ))) := by
        rw [← Complex.exp_add]
        simp [mul_neg]
  refine ⟨|φ|, abs_nonneg φ, Complex.abs_arg_le_pi (z 0), ?_⟩
  by_cases hp : 0 ≤ φ
  · left
    simpa only [abs_of_nonneg hp] using! And.intro hz0 hz1
  · right
    have hneg : φ ≤ 0 := le_of_lt (lt_of_not_ge hp)
    simpa only [abs_of_nonpos hneg, Complex.ofReal_neg, neg_neg] using!
      And.intro hz1 hz0

theorem unitary_diagonal_det_product
    (E Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (hQQ : Q * Qᴴ = 1) (hE : E = Q * Matrix.diagonal z * Qᴴ)
    (hdet : E.det = 1) : z 0 * z 1 = 1 := by
  have hq : Q.det * Qᴴ.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using! congrArg Matrix.det hQQ
  have he : E.det = Q.det * (z 0 * z 1) * Qᴴ.det := by
    simpa only [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] using!
      congrArg Matrix.det hE
  calc
    z 0 * z 1 = (z 0 * z 1) * (Q.det * Qᴴ.det) := by rw [hq, mul_one]
    _ = E.det := by rw [he]; ring
    _ = 1 := hdet

theorem suzuki_word_det_of_sign_conjugation
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K * K = 1)
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (hx : ∀ X ∈ xs, K * X * K = -X) (t : ℝ) :
    Matrix.det (suzukiExponentialWord xs t) = 1 := by
  induction xs with
  | nil => simp [suzukiExponentialWord]
  | cons X xs ih =>
    have hd : Matrix.det (NormedSpace.exp (t • X)) = 1 := by
      apply det_exp_eq_one_of_sign_conjugation K _ hK
      simp only [Matrix.mul_smul, Matrix.smul_mul, hx X (List.mem_cons_self), smul_neg]
    have hxs : ∀ Y ∈ xs, K * Y * K = -Y := by
      intro Y hY
      exact hx Y (List.mem_cons_of_mem _ hY)
    simpa [suzukiExponentialWord, Matrix.det_mul, hd] using! ih hxs

theorem unitary_diagonal_distance
    (E Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (hQ : Q * Qᴴ = 1) (hE : E = Q * Matrix.diagonal z * Qᴴ) :
    ‖E - 1‖ = ‖fun j => z j - 1‖ := by
  have hu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using! hQ)
  have hD : Matrix.diagonal (fun j => z j - 1) = Matrix.diagonal z - 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have he : E - 1 = Q * Matrix.diagonal (fun j => z j - 1) * Qᴴ := by
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ, ← hE]
  have hn := CStarRing.norm_mul_mem_unitary
    (Q * Matrix.diagonal (fun j => z j - 1)) (Unitary.star_mem hu)
  change ‖Q * Matrix.diagonal (fun j => z j - 1) * Qᴴ‖ =
    ‖Q * Matrix.diagonal (fun j => z j - 1)‖ at hn
  rw [he, hn, CStarRing.norm_mem_unitary_mul _ hu, Matrix.l2_opNorm_diagonal]

theorem principal_phase_chord (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * Real.sin (θ/2) ∧
    ‖Complex.exp (Complex.I * (-(θ : ℂ))) - 1‖ = 2 * Real.sin (θ/2) := by
  have hs : 0 ≤ Real.sin (θ/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hc (x : ℝ) :
      ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (x/2)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
    norm_num
  constructor
  · rw [hc, abs_of_nonneg hs]
  · rw [← Complex.ofReal_neg, hc, neg_div, Real.sin_neg, abs_neg, abs_of_nonneg hs]

theorem paired_diagonal_distance
    (E Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (θ : ℝ)
    (hQ : Q * Qᴴ = 1) (hE : E = Q * Matrix.diagonal z * Qᴴ)
    (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (hp : (z 0 = Complex.exp (Complex.I * (θ : ℂ)) ∧
            z 1 = Complex.exp (Complex.I * (-(θ : ℂ)))) ∨
          (z 1 = Complex.exp (Complex.I * (θ : ℂ)) ∧
            z 0 = Complex.exp (Complex.I * (-(θ : ℂ))))) :
    ‖E - 1‖ = 2 * Real.sin (θ/2) := by
  have hc := principal_phase_chord θ h0 hπ
  have hz : ∀ j, ‖z j - 1‖ = 2 * Real.sin (θ/2) := by
    intro j
    rcases hp with ⟨hz0, hz1⟩ | ⟨hz1, hz0⟩
    · fin_cases j
      · change ‖z 0 - 1‖ = _
        rw [hz0]
        exact hc.1
      · change ‖z 1 - 1‖ = _
        rw [hz1]
        exact hc.2
    · fin_cases j
      · change ‖z 0 - 1‖ = _
        rw [hz0]
        exact hc.2
      · change ‖z 1 - 1‖ = _
        rw [hz1]
        exact hc.1
  rw [unitary_diagonal_distance E Q z hQ hE]
  apply le_antisymm
  · have hd : 0 ≤ 2 * Real.sin (θ/2) := by rw [← hz 0]; exact norm_nonneg _
    exact (pi_norm_le_iff_of_nonneg hd).mpr (fun j => (hz j).le)
  · simpa only [hz 0] using! norm_le_pi_norm (fun j => z j - 1) (0 : Fin 2)

theorem unitary_column_normalized
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q * Qᴴ = 1) (j : Fin 2) :
    Normalized (fun i => Q i j) := by
  have hu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using! hQ)
  have hcol : ApplyGate Q (Qatlib.Foundations.PureStateMath.Ket j) = (fun i => Q i j) := by
    ext i
    fin_cases i <;> fin_cases j <;>
      simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [← hcol]
  exact normalized_applyGate hu (normalized_ket j)

theorem diagonalization_column_eigen
    (E Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (hQ : Qᴴ * Q = 1) (hE : E = Q * Matrix.diagonal z * Qᴴ) (j : Fin 2) :
    E *ᵥ (fun i => Q i j) = z j • (fun i => Q i j) := by
  have hEQ : E * Q = Q * Matrix.diagonal z := by
    rw [hE, Matrix.mul_assoc, hQ, Matrix.mul_one]
  ext i
  change (∑ k, E i k * Q k j) = z j * Q i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hEQ
  simpa [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_comm] using! hij

end TrotterPauliResearch
