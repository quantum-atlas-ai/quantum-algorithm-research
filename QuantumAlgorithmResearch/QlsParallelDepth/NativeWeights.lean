module

public import QuantumAlgorithmResearch.QlsParallelDepth.SegmentProgram
public import QuantumAlgorithmResearch.QlsParallelDepth.RationalSinc
public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalPiApproximation
public import Mathlib.Data.Rat.Floor

/-!

Compute conservative rational Bell-compensated Fourier weights for
a rational gap. The real filter is used only in the correctness proof.
-/

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PreparedReadout

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativeWeights

/-- The same rational gap produces the sinc arguments exactly, since
the original box width is the gap divided by twice pi. -/
def boxArgument (gap : ℚ) (k : ℕ) : ℚ := gap * k / 2

/-- Each additional triangular window has a rational sinc argument. -/
def windowArgument (u k j : ℕ) : ℚ := 2 * k / ((u : ℚ) * (j + 1 : ℕ))

/-- Two dyadic endpoints enclosing pi by the locked rational Machin
certificate. -/
def piInterval (n : ℕ) : ℚ × ℚ :=
  let r := piRatApprox n
  let e := ((2 : ℚ)⁻¹) ^ (n + 2)
  (r - e, r + e)

theorem piInterval_contains (n : ℕ) :
    ((piInterval n).1 : ℝ) ≤ Real.pi ∧ Real.pi ≤ ((piInterval n).2 : ℝ) := by
  have h := abs_le.mp (rational_machin_pi_computed_precision.2 n).2.2
  unfold piInterval
  push_cast
  constructor <;> linarith

/-- The upper rational endpoint of pi gives a lower box width. -/
def boxLower (gap : ℚ) (piTerms : ℕ) : ℚ :=
  gap / (2 * (piInterval piTerms).2)

/-- The base and all cutoff-window factors are emitted with rational
arithmetic. The recurrence performs exactly one multiplication per
additional factor. -/
def product (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => product f n * f n

/-- Compile one lower weight, including the exact dyadic Bell
compensation exponent of the scheduled branch. -/
def weight (gap : ℚ) (piTerms taylorTerms u m J k : ℕ) : ℚ :=
  boxLower gap piTerms * RationalSinc.lowerMagnitude (boxArgument gap k) taylorTerms ^ 2 *
    product (fun j => RationalSinc.lowerMagnitude (windowArgument u k j) taylorTerms ^ 2) J *
    (2 : ℚ) ^ FilterLcu.bellExponent u m k

/-- The exact polynomial Taylor cutoffs used in the checks below are
computed using the same rational arguments as the weight generator. -/
def EnoughTerms (gap : ℚ) (n u J k : ℕ) : Prop :=
  2 * |boxArgument gap k| ≤ (n : ℚ) + 1 ∧
    ∀ j < J, 2 * |windowArgument u k j| ≤ (n : ℚ) + 1

/-- The numerical width lower endpoint never overestimates the width. -/
theorem boxLower_le (gap : ℚ) (hg : 0 ≤ gap) (piTerms : ℕ) :
    0 ≤ (boxLower gap piTerms : ℝ) ∧
      (boxLower gap piTerms : ℝ) ≤ (gap : ℝ) / (2 * Real.pi) := by
  have hπ := (piInterval_contains piTerms).2
  have hPos := Real.pi_pos.trans_le hπ
  have hg' : 0 ≤ (gap : ℝ) := by exact_mod_cast hg
  unfold boxLower
  push_cast
  exact ⟨div_nonneg hg' (by positivity), div_le_div_of_nonneg_left hg' (by positivity)
    (mul_le_mul_of_nonneg_left hπ (by norm_num))⟩

private theorem product_cast (f : ℕ → ℚ) (n : ℕ) :
    (product f n : ℝ) = ∏ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [product]
  | succ n ih => simp [product, Finset.prod_range_succ, ih]

/-- The actual rational coefficients are always in the positive
simplex whenever the certified Taylor cutoffs hold for the retained
support and the normalized real weights are in that simplex. -/
theorem weight_le (gap : ℚ) (hg : 0 < gap) (piTerms n u m J k : ℕ)
    (hbox : (gap : ℝ) / (2 * Real.pi) ≤ 1) (hterms : EnoughTerms gap n u J k) :
    let h := (gap : ℝ) / (2 * Real.pi)
    0 ≤ (weight gap piTerms n u m J k : ℝ) ∧
      (weight gap piTerms n u m J k : ℝ) ≤ SegmentProgram.branchWeight h u m J (k : ℤ) := by
  let h := (gap : ℝ) / (2 * Real.pi)
  have hg' : 0 < (gap : ℝ) := by exact_mod_cast hg
  have hh : 0 < h := by dsimp [h]; positivity
  have hgπ : Real.pi * (k : ℝ) * h = (boxArgument gap k : ℝ) := by
    unfold h boxArgument
    push_cast
    field_simp [Real.pi_ne_zero]
  have harg (j : ℕ) : (windowArgument u k j : ℝ) =
      2 * (k : ℝ) / ((u : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    unfold windowArgument
    push_cast
    rfl
  obtain ⟨hp, hp'⟩ := boxLower_le gap hg.le piTerms
  have hb := (RationalSinc.square_error (boxArgument gap k) n hterms.1).2.1
  have hWin j (hj : j ∈ Finset.range J) :=
    (RationalSinc.square_error (windowArgument u k j) n (hterms.2 _ (Finset.mem_range.mp hj))).2.1
  dsimp only [weight]
  push_cast
  rw [product_cast, SegmentProgram.branchWeight, FilterLcu.windowedCoeff, Int.natAbs_natCast,
    FourierMass.boxWeight_eq_sinc h hh hbox, Int.cast_natCast, hgπ]
  simp only [Rat.cast_pow]
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hp (sq_nonneg _))
      (Finset.prod_nonneg fun _ _ => sq_nonneg _)) (by positivity), ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul (mul_le_mul hp' hb (sq_nonneg _) hh.le) ?_
      (Finset.prod_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hh.le (sq_nonneg _))
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro j hj
  simpa only [harg j] using hWin j hj

/-- An executable bound on the box width discarded using the upper
endpoint of the pi enclosure. -/
def boxLoss (gap : ℚ) (piTerms : ℕ) : ℚ :=
  gap * ((piInterval piTerms).2 - (piInterval piTerms).1) / 8

theorem boxLoss_bound (gap : ℚ) (hg : 0 ≤ gap) (piTerms : ℕ) :
    (gap : ℝ) / (2 * Real.pi) - (boxLower gap piTerms : ℝ) ≤ (boxLoss gap piTerms : ℝ) := by
  let L : ℝ := (piInterval piTerms).1
  let U : ℝ := (piInterval piTerms).2
  obtain ⟨hL, hU⟩ := piInterval_contains piTerms
  change L ≤ Real.pi at hL
  change Real.pi ≤ U at hU
  have hP := Real.pi_pos
  have hUp := hP.trans_le hU
  have hg' : 0 ≤ (gap : ℝ) := by exact_mod_cast hg
  have hd : (8 : ℝ) ≤ 2 * Real.pi * U := by
    have hπ := Real.two_le_pi
    have h := mul_le_mul hπ (hπ.trans hU) (by norm_num : (0 : ℝ) ≤ 2) hP.le
    linarith
  unfold boxLoss boxLower
  push_cast
  change (gap : ℝ) / (2 * Real.pi) - (gap : ℝ) / (2 * U) ≤ (gap : ℝ) * (U - L) / 8
  calc
    _ = (gap : ℝ) * (U - Real.pi) / (2 * Real.pi * U) := by field_simp
    _ ≤ (gap : ℝ) * (U - L) / (2 * Real.pi * U) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hL _) hg') (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hg' (sub_nonneg.2 (hL.trans hU))) (by norm_num) hd

/-- The rational scalar Taylor-tail loss used for a squared factor. -/
def factorLoss (x : ℚ) (terms : ℕ) : ℚ :=
  if x = 0 then 0 else 4 * RationalSinc.remainder x terms / |x|

/-- Sum public error terms without enumerating any ticket or walk basis
state. -/
def sum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sum f n + f n

private theorem sum_cast (f : ℕ → ℚ) (n : ℕ) : (sum f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, Finset.sum_range_succ, ih]

private theorem sine_sq_le_one (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) 2

private theorem mul_loss {a b c d : ℝ} (hb : a ≤ b) (hb1 : b ≤ 1)
    (hd : c ≤ d) (hd1 : d ≤ 1) :
    b * d - a * c ≤ (b - a) + (d - c) := by
  calc
    _ = (b - a) * d + a * (d - c) := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (sub_nonneg.2 hb) hd1)
      (mul_le_of_le_one_left (sub_nonneg.2 hd) (hb.trans hb1))

private theorem product_loss (n : ℕ) (lo hi δ : ℕ → ℝ)
    (hp : ∀ i < n, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1 ∧ hi i - lo i ≤ δ i) :
    let L := ∏ i ∈ Finset.range n, lo i
    let H := ∏ i ∈ Finset.range n, hi i
    0 ≤ L ∧ L ≤ H ∧ H ≤ 1 ∧ H - L ≤ ∑ i ∈ Finset.range n, δ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun i hi => hp i (by omega)
    obtain ⟨h5, h6, h7, h8⟩ := hp n (by omega)
    dsimp only
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    exact ⟨mul_nonneg h1 h5, mul_le_mul h2 h6 h5 (h1.trans h2),
      (mul_le_of_le_one_right (h1.trans h2) h7).trans h3,
      (mul_loss h2 h3 h6 h7).trans (add_le_add h4 h8)⟩

/-- Rational lost mass certificate for one retained branch. The Bell
preweight is included in the bound, so interval counts can be checked
before emitting the ticket circuit. -/
def weightLoss (gap : ℚ) (piTerms n u m J k : ℕ) : ℚ :=
  (boxLoss gap piTerms + factorLoss (boxArgument gap k) n +
    sum (fun j => factorLoss (windowArgument u k j) n) J) *
      (2 : ℚ) ^ FilterLcu.bellExponent u m k

theorem weightLoss_bound (gap : ℚ) (hg : 0 < gap) (piTerms n u m J k : ℕ)
    (hbox : (gap : ℝ) / (2 * Real.pi) ≤ 1) (hterms : EnoughTerms gap n u J k) :
    let h := (gap : ℝ) / (2 * Real.pi)
    SegmentProgram.branchWeight h u m J (k : ℤ) - (weight gap piTerms n u m J k : ℝ) ≤
      (weightLoss gap piTerms n u m J k : ℝ) := by
  let h := (gap : ℝ) / (2 * Real.pi)
  have hg' : 0 < (gap : ℝ) := by exact_mod_cast hg
  have hh : 0 < h := by dsimp [h]; positivity
  have hgπ : Real.pi * (k : ℝ) * h = (boxArgument gap k : ℝ) := by
    unfold h boxArgument
    push_cast
    field_simp [Real.pi_ne_zero]
  have harg (j : ℕ) : (windowArgument u k j : ℝ) =
      2 * (k : ℝ) / ((u : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    unfold windowArgument
    push_cast
    rfl
  let w := boxArgument gap k
  let a : ℝ := boxLower gap piTerms
  let b := (RationalSinc.lowerMagnitude w n : ℝ) ^ 2
  let B := Real.sinc (w : ℝ) ^ 2
  let lo (j : ℕ) := (RationalSinc.lowerMagnitude (windowArgument u k j) n : ℝ) ^ 2
  let hi (j : ℕ) := Real.sinc (windowArgument u k j : ℝ) ^ 2
  let δ (j : ℕ) : ℝ := factorLoss (windowArgument u k j) n
  obtain ⟨ha0, ha⟩ := boxLower_le gap hg.le piTerms
  obtain ⟨hb0, hb, hb'⟩ := RationalSinc.square_error w n hterms.1
  have hWin j (hj : j < J) : 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ 1 ∧ hi j - lo j ≤ δ j := by
    obtain ⟨h0, hle, he⟩ := RationalSinc.square_error (windowArgument u k j) n (hterms.2 _ hj)
    exact ⟨h0, hle, sine_sq_le_one _, he⟩
  obtain ⟨hP0, hP, hP1, hP'⟩ := product_loss J lo hi δ hWin
  dsimp only [weight, weightLoss]
  push_cast
  rw [product_cast, sum_cast, SegmentProgram.branchWeight, FilterLcu.windowedCoeff, Int.natAbs_natCast,
    FourierMass.boxWeight_eq_sinc h hh hbox, Int.cast_natCast, hgπ, ← sub_mul]
  simp only [Rat.cast_pow]
  simp_rw [← harg]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change h * B * (∏ j ∈ Finset.range J, hi j) - a * b * (∏ j ∈ Finset.range J, lo j) ≤ _
  have hb1 := sine_sq_le_one (w : ℝ)
  have hba : a * b ≤ h * B := mul_le_mul ha hb hb0 hh.le
  have hbh : h * B ≤ 1 := (mul_le_of_le_one_right hh.le hb1).trans hbox
  have hbase : h * B - a * b ≤ (boxLoss gap piTerms : ℝ) + (factorLoss w n : ℝ) :=
    (mul_loss ha hbox hb hb1).trans (add_le_add (boxLoss_bound gap hg.le piTerms) hb')
  exact (mul_loss hba hbh hP hP1).trans (add_le_add hbase hP')

/-- The doubled Taylor length bounds the cutoff and gives a
geometrically small normalized squared-sinc error on a bounded input. -/
theorem factorLoss_decay (x : ℚ) (B s : ℕ) (hB : 1 ≤ B) (hs : 2 * B ^ 2 ≤ s)
    (hx : |(x : ℝ)| ≤ B) :
    2 * |x| ≤ (2 * s : ℕ) + 1 ∧
      (factorLoss x (2 * s) : ℝ) ≤ 8 * ((2 : ℝ) ^ s)⁻¹ := by
  have hBs : B ≤ s := by
    have h := Nat.mul_le_mul_left B hB
    rw [Nat.mul_one, ← pow_two] at h
    omega
  have hBs' : (B : ℝ) ≤ s := by exact_mod_cast hBs
  refine ⟨?_, ?_⟩
  · have h : 2 * |(x : ℝ)| ≤ ((2 * s : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact_mod_cast h
  have hs0 : 0 < s := by omega
  have hn : 0 < 2 * s := by omega
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hf : ((s + 1 : ℕ) : ℝ) ^ s ≤ ((2 * s).factorial : ℝ) := by
    have hfact : (s + 1) ^ s ≤ (2 * s).factorial := by
      calc
        _ ≤ s.factorial * (s + 1) ^ s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ _ := by simpa only [two_mul] using @Nat.factorial_mul_pow_le_factorial s s
    exact_mod_cast hfact
  have hpow : (2 : ℝ) ^ s * (B : ℝ) ^ (2 * s) ≤ ((2 * s).factorial : ℝ) := by
    rw [pow_mul, ← mul_pow]
    have ht : (2 : ℝ) * (B : ℝ) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) := by
      exact_mod_cast hs.trans (Nat.le_succ _)
    exact (pow_le_pow_left₀ (by positivity) ht _).trans hf
  by_cases hz : x = 0
  · simp [factorLoss, hz]
  have hzp : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hE : (4 : ℝ) * ((RationalSinc.remainder x (2 * s) : ℚ) : ℝ) / |(x : ℝ)| =
      8 * |(x : ℝ)| ^ (2 * s - 1) / ((2 * s).factorial : ℝ) := by
    unfold RationalSinc.remainder
    push_cast
    rw [show |(x : ℝ)| ^ (2 * s) = |(x : ℝ)| ^ (2 * s - 1) * |(x : ℝ)| by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
    field_simp
    norm_num
  simp only [factorLoss, hz, ite_false, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
  rw [hE]
  have hmain : |(x : ℝ)| ^ (2 * s - 1) * (2 : ℝ) ^ s ≤ ((2 * s).factorial : ℝ) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
      (pow_le_pow_right₀ hb (Nat.sub_le _ _))) (by positivity)).trans hpow
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * s).factorial : ℝ))).2
  apply (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)).1
  rw [mul_assoc]
  calc
    _ ≤ 8 * ((2 * s).factorial : ℝ) := mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = _ := by field_simp

end QuantumAlgorithmResearch.QlsParallelDepth.NativeWeights
