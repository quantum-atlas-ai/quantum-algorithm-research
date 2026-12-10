import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-!
Private candidate: integer-square-root production of one rational real rotation.
No Lean/Lake invocation has been run by its author. Root must compile this file.
This does not claim a tree compiler, a fixed-gate compiler, a matrix-operator error
bound, or a machine-time theorem. The final point-error theorem is a proposed
consumer of the actual integer roots; it too awaits compilation by root.
In particular output widths are not a time ledger.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation

open Matrix

/-- The actual integer floor square root of a dyadically scaled rational mass.
Natural-number division makes this total even at D=0. -/
def massRoot (A D b : ℕ) : ℕ := Nat.sqrt (A * (2 ^ b) ^ 2 / D)

@[simp] theorem massRoot_zero (D b : ℕ) : massRoot 0 D b = 0 := by
  simp [massRoot]

@[simp] theorem massRoot_zero_total (A b : ℕ) : massRoot A 0 b = 0 := by
  simp [massRoot]

theorem massRoot_self (D b : ℕ) (hD : 0 < D) : massRoot D D b = 2 ^ b := by
  simp only [massRoot, Nat.mul_div_cancel_left _ hD, Nat.sqrt_eq']

/-- An actual division/root output is bounded, not an externally supplied root. -/
theorem massRoot_le_scale (A D b : ℕ) (hAD : A ≤ D) : massRoot A D b ≤ 2 ^ b := by
  by_cases hD : D = 0
  · simp [hD]
  · have hpos : 0 < D := Nat.pos_of_ne_zero hD
    have hquot : A * (2 ^ b) ^ 2 / D ≤ (2 ^ b) ^ 2 := by
      calc
        A * (2 ^ b) ^ 2 / D ≤ D * (2 ^ b) ^ 2 / D :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ hAD)
        _ = (2 ^ b) ^ 2 := Nat.mul_div_cancel_left _ hpos
    simpa only [massRoot, Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hquot

/-- Lower square-root bracket in integer arithmetic, with the actual quotient. -/
theorem massRoot_lower (A D b : ℕ) : (massRoot A D b) ^ 2 * D ≤ A * (2 ^ b) ^ 2 := by
  calc
    (massRoot A D b) ^ 2 * D ≤ (A * (2 ^ b) ^ 2 / D) * D :=
      Nat.mul_le_mul_right D (Nat.sqrt_le' _)
    _ ≤ A * (2 ^ b) ^ 2 := Nat.div_mul_le_self _ _

/-- Upper bracket: a positive denominator is the ordinary rational-mass domain. -/
theorem massRoot_upper (A D b : ℕ) (hD : 0 < D) :
    A * (2 ^ b) ^ 2 < (massRoot A D b + 1) ^ 2 * D := by
  exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_sqrt' _)

/-- Finite emitted integers, before any optional rational reduction. -/
structure RawRotation where
  cNum : ℕ
  sNum : ℕ
  den : ℕ
  deriving DecidableEq, Repr

def RawRotation.data (r : RawRotation) : Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.GaussianRat :=
  ((r.cNum : ℚ) / r.den, (r.sNum : ℚ) / r.den)

/-- Two integer roots and one stereographic normalization; no repeated squaring. -/
def packet (A D b : ℕ) : RawRotation :=
  let u := massRoot (D - A) D b
  let h := 2 ^ b + massRoot A D b
  ⟨h ^ 2 - u ^ 2, 2 * u * h, h ^ 2 + u ^ 2⟩

theorem packet_den_pos (A D b : ℕ) : 0 < (packet A D b).den := by
  dsimp [packet]
  positivity

/-- The emitted numerator/denominator formula is exactly one Cayley map. -/
theorem packet_data_eq_cayley (A D b : ℕ) :
    (packet A D b).data = Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat
      ((massRoot (D - A) D b : ℚ) / (2 ^ b + massRoot A D b : ℕ)) := by
  let u := massRoot (D - A) D b
  let h := 2 ^ b + massRoot A D b
  have hu : u ≤ 2 ^ b := massRoot_le_scale _ _ _ (Nat.sub_le _ _)
  have huh : u ≤ h := by dsimp [h]; omega
  have hh : 0 < h := by dsimp [h]; positivity
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  have hden : (h : ℚ) ^ 2 + (u : ℚ) ^ 2 ≠ 0 := by positivity
  have hcayley : 1 + ((u : ℚ) / (h : ℚ)) ^ 2 ≠ 0 := by positivity
  have hsub : ((h ^ 2 - u ^ 2 : ℕ) : ℚ) = (h : ℚ) ^ 2 - (u : ℚ) ^ 2 := by
    simp only [Nat.cast_sub (Nat.pow_le_pow_left huh 2), Nat.cast_pow]
  change (((h ^ 2 - u ^ 2 : ℕ) : ℚ) / (h ^ 2 + u ^ 2 : ℕ),
      ((2 * u * h : ℕ) : ℚ) / (h ^ 2 + u ^ 2 : ℕ)) =
    Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat ((u : ℚ) / (h : ℚ))
  apply Prod.ext <;>
    simp only [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat, hsub, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;>
    field_simp [hhq, hden, hcayley]

theorem cayley_rat_norm (x : ℚ) :
    (Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat x).1 ^ 2 + (Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat x).2 ^ 2 = 1 := by
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  dsimp [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat]
  field_simp [hd]; ring

/-- Exact orthogonality holds for the actual emitted data, including totalized inputs. -/
theorem packet_norm (A D b : ℕ) :
    (packet A D b).data.1 ^ 2 + (packet A D b).data.2 ^ 2 = 1 := by
  rw [packet_data_eq_cayley]
  exact cayley_rat_norm _

/-- Matrix entries interpret the same finite pair, with a fixed full unitary action. -/
def realRotation (z : Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.GaussianRat) : Matrix Bool Bool ℂ :=
  fun i j => if i then (if j then (z.1 : ℂ) else (z.2 : ℂ))
    else (if j then -(z.2 : ℂ) else (z.1 : ℂ))

theorem realRotation_unitary (z : Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.GaussianRat)
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    realRotation z ∈ Matrix.unitaryGroup Bool ℂ := by
  have hc : (z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hz
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [realRotation, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    ring_nf at hc ⊢ <;> assumption

theorem packet_unitary (A D b : ℕ) :
    realRotation (packet A D b).data ∈ Matrix.unitaryGroup Bool ℂ :=
  realRotation_unitary _ (packet_norm A D b)

/-- Probability zero prepares the right branch exactly at every precision. -/
theorem packet_zero_left (D b : ℕ) (hD : 0 < D) : (packet 0 D b).data = (0, 1) := by
  rw [packet_data_eq_cayley]
  simp only [Nat.sub_zero, massRoot_self D b hD, massRoot_zero, add_zero]
  have hs : (2 ^ b : ℚ) ≠ 0 := by positivity
  norm_num [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat, hs]

/-- Probability one is exactly identity at every precision. -/
theorem packet_all_left (D b : ℕ) : (packet D D b).data = (1, 0) := by
  rw [packet_data_eq_cayley]
  simp [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat]

/-- Zero total mass is totalized to the identity pair. -/
theorem packet_zero_total (A b : ℕ) : (packet A 0 b).data = (1, 0) := by
  rw [packet_data_eq_cayley]
  simp [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.cayleyRat]

/-- All emitted integer coefficient fields have a linear-in-precision binary width. -/
theorem packet_raw_width (A D b : ℕ) (hAD : A ≤ D) :
    (packet A D b).cNum.size ≤ 2 * b + 3 ∧
    (packet A D b).sNum.size ≤ 2 * b + 3 ∧
    (packet A D b).den.size ≤ 2 * b + 3 := by
  let S := 2 ^ b
  let u := massRoot (D - A) D b
  let h := 2 ^ b + massRoot A D b
  have hS : 0 < S := by dsimp [S]; positivity
  have hu : u ≤ S := massRoot_le_scale _ _ _ (Nat.sub_le _ _)
  have hv : massRoot A D b ≤ S := massRoot_le_scale _ _ _ hAD
  have hh : h ≤ 2 * S := by dsimp [h, S] at *; omega
  have hu2 : u ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hu 2
  have hh2 : h ^ 2 ≤ 4 * S ^ 2 := by
    simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_le_pow_left hh 2
  have hup : u * h ≤ S * (2 * S) := Nat.mul_le_mul hu hh
  have hSS : 0 < S ^ 2 := pow_pos hS _
  have hc : h ^ 2 - u ^ 2 < 8 * S ^ 2 := by
    have := Nat.sub_le (h ^ 2) (u ^ 2)
    nlinarith
  have hs : 2 * u * h < 8 * S ^ 2 := by nlinarith
  have hd : h ^ 2 + u ^ 2 < 8 * S ^ 2 := by nlinarith
  have he : 2 ^ (2 * b + 3) = 8 * S ^ 2 := by
    dsimp [S]
    rw [show 2 * b + 3 = b * 2 + 3 by omega, pow_add, pow_mul]
    norm_num; ring
  change (h ^ 2 - u ^ 2).size ≤ _ ∧ (2 * u * h).size ≤ _ ∧ (h ^ 2 + u ^ 2).size ≤ _
  exact ⟨Nat.size_le.mpr (by simpa only [he] using hc),
    Nat.size_le.mpr (by simpa only [he] using hs),
    Nat.size_le.mpr (by simpa only [he] using hd)⟩

/-- Rational reduction cannot enlarge numerator or denominator of positive-denominator data. -/
theorem nat_div_rat_fields_le (n d : ℕ) (hd : 0 < d) :
    ((n : ℚ) / d).num.natAbs ≤ n ∧ ((n : ℚ) / d).den ≤ d := by
  constructor
  · rw [Rat.natCast_div_eq_divInt, Rat.num_divInt,
      Int.sign_natCast_of_ne_zero (Nat.ne_of_gt hd), one_mul,
      Int.natAbs_ediv_of_nonneg (by positivity)]
    simp only [Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  · rw [Rat.natCast_div_eq_divInt, Rat.den_divInt,
      if_neg (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd))]
    simp only [Int.natAbs_natCast]
    exact Nat.div_le_self _ _

/-- The canonical Rat output fields inherit the same actual packet width bound. -/
theorem packet_rational_width (A D b : ℕ) (hAD : A ≤ D) :
    (packet A D b).data.1.num.natAbs.size ≤ 2 * b + 3 ∧
    (packet A D b).data.1.den.size ≤ 2 * b + 3 ∧
    (packet A D b).data.2.num.natAbs.size ≤ 2 * b + 3 ∧
    (packet A D b).data.2.den.size ≤ 2 * b + 3 := by
  have hw := packet_raw_width A D b hAD
  have hc := nat_div_rat_fields_le (packet A D b).cNum (packet A D b).den
    (packet_den_pos A D b)
  have hs := nat_div_rat_fields_le (packet A D b).sNum (packet A D b).den
    (packet_den_pos A D b)
  exact ⟨(Nat.size_le_size hc.1).trans hw.1,
    (Nat.size_le_size hc.2).trans hw.2.2,
    (Nat.size_le_size hs.1).trans hw.2.1,
    (Nat.size_le_size hs.2).trans hw.2.2⟩

/-- Approximation comes from the actual integer division/root brackets. -/
theorem massRoot_error (A D b : ℕ) (hD : 0 < D) :
    |(massRoot A D b : ℝ) / (2 : ℝ) ^ b - Real.sqrt ((A : ℝ) / D)| ≤
      1 / (2 : ℝ) ^ b := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hp : (0 : ℝ) ≤ (A : ℝ) / D := by positivity
  have hlo : ((massRoot A D b : ℝ) / (2 : ℝ) ^ b) ^ 2 ≤ (A : ℝ) / D := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos ht) hd).mpr
    exact_mod_cast massRoot_lower A D b
  have hhi : (A : ℝ) / D < (((massRoot A D b : ℝ) + 1) / (2 : ℝ) ^ b) ^ 2 := by
    rw [div_pow]
    apply (div_lt_div_iff₀ hd (sq_pos_of_pos ht)).mpr
    exact_mod_cast massRoot_upper A D b hD
  have hleft : (massRoot A D b : ℝ) / (2 : ℝ) ^ b ≤ Real.sqrt ((A : ℝ) / D) :=
    Real.le_sqrt_of_sq_le hlo
  have hright : Real.sqrt ((A : ℝ) / D) <
      ((massRoot A D b : ℝ) + 1) / (2 : ℝ) ^ b :=
    (Real.sqrt_lt hp (by positivity)).mpr hhi
  rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
  have hsplit : ((massRoot A D b : ℝ) + 1) / (2 : ℝ) ^ b =
      (massRoot A D b : ℝ) / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b := by ring
  linarith

/-- A real comparison point, used only in the proof of the finite producer. -/
noncomputable def realCayley (x : ℝ) : ℂ :=
  (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)

theorem realCayley_den_ne_zero (x : ℝ) : (1 : ℂ) - (x : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  norm_num at hRe

theorem realCayley_den_norm (x : ℝ) : 1 ≤ ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ := by
  simpa using RCLike.abs_re_le_norm ((1 : ℂ) - (x : ℂ) * Complex.I)

/-- The circle map is globally 2-Lipschitz, without a small-parameter premise. -/
theorem realCayley_lipschitz (x y : ℝ) :
    ‖realCayley x - realCayley y‖ ≤ 2 * |x - y| := by
  have he : realCayley x - realCayley y =
      (((2 * (x - y) : ℝ) : ℂ) * Complex.I) /
        ((1 - (x : ℂ) * Complex.I) * (1 - (y : ℂ) * Complex.I)) := by
    unfold realCayley
    rw [div_sub_div _ _ (realCayley_den_ne_zero x) (realCayley_den_ne_zero y)]
    congr 1
    push_cast
    ring
  have hx := realCayley_den_norm x
  have hy := realCayley_den_norm y
  have hp : 1 ≤ ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ *
      ‖(1 : ℂ) - (y : ℂ) * Complex.I‖ := by
    calc
      1 = (1 : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul hx hy (by norm_num) (norm_nonneg _)
  rw [he, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_self (by positivity) hp

/-- In the nonnegative-cosine chart, the exact first-quadrant point is Cayley(s/(1+c)). -/
theorem realCayley_circle (c s : ℝ) (hc : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    realCayley (s / (1 + c)) = (c : ℂ) + (s : ℂ) * Complex.I := by
  let t : ℝ := s / (1 + c)
  have hd : 1 + c ≠ 0 := by positivity
  have hre : c + s * t = 1 := by
    dsimp [t]
    field_simp [hd]
    nlinarith
  have him : s - c * t = t := by
    dsimp [t]
    field_simp [hd]; ring
  change realCayley t = (c : ℂ) + (s : ℂ) * Complex.I
  unfold realCayley
  symm
  apply (eq_div_iff (realCayley_den_ne_zero t)).mpr
  have hmul : ((c : ℂ) + (s : ℂ) * Complex.I) * (1 - (t : ℂ) * Complex.I) =
      ((c + s * t : ℝ) : ℂ) + ((s - c * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simpa [hre, him] using hmul

/-- Stable stereographic division: its denominators stay at least one. -/
theorem stereographic_parameter_error (a v c s eta : ℝ)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (_heta : 0 ≤ eta) (ha : |a - s| ≤ eta) (hb : |v - c| ≤ eta) :
    |a / (1 + v) - s / (1 + c)| ≤ 2 * eta := by
  have hvp : 0 < 1 + v := by linarith
  have hcp : 0 < 1 + c := by linarith
  have hprod : 1 ≤ (1 + v) * (1 + c) := by nlinarith [mul_nonneg hv hc]
  have he : a / (1 + v) - s / (1 + c) =
      (a - s) / (1 + v) + s * (c - v) / ((1 + v) * (1 + c)) := by
    field_simp [hvp.ne', hcp.ne']; ring
  have hfirst : |(a - s) / (1 + v)| ≤ eta := by
    rw [abs_div, abs_of_pos hvp]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans ha
  have hnum : |s * (c - v)| ≤ eta := by
    rw [abs_mul, abs_of_nonneg hs, abs_sub_comm]
    calc
      s * |v - c| ≤ 1 * |v - c| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
      _ = |v - c| := one_mul _
      _ ≤ eta := hb
  have hsecond : |s * (c - v) / ((1 + v) * (1 + c))| ≤ eta := by
    rw [abs_div, abs_of_pos (mul_pos hvp hcp)]
    exact (div_le_self (abs_nonneg _) hprod).trans hnum
  rw [he]
  calc
    _ ≤ |(a - s) / (1 + v)| + |s * (c - v) / ((1 + v) * (1 + c))| := abs_add_le _ _
    _ ≤ eta + eta := add_le_add hfirst hsecond
    _ = 2 * eta := by ring

theorem packet_point_eq_realCayley (A D b : ℕ) :
    Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex (packet A D b).data =
      realCayley ((massRoot (D - A) D b : ℝ) /
        (2 ^ b + massRoot A D b : ℕ)) := by
  rw [packet_data_eq_cayley, Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex_cayleyRat]
  unfold realCayley
  push_cast; ring

/-- Actual finite producer to the intended square-root first column, with no supplied
square-root approximation premise. The bound is 4 * 2^(-b). The exact matrix
L2-operator consumer is proved below using this complex-point distance. -/
theorem packet_point_error (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex (packet A D b).data -
      ((Real.sqrt ((A : ℝ) / D) : ℂ) +
        (Real.sqrt (1 - (A : ℝ) / D) : ℂ) * Complex.I)‖ ≤ 4 / (2 : ℝ) ^ b := by
  let p : ℝ := (A : ℝ) / D
  let c := Real.sqrt p
  let s := Real.sqrt (1 - p)
  let a : ℝ := (massRoot (D - A) D b : ℝ) / (2 : ℝ) ^ b
  let v : ℝ := (massRoot A D b : ℝ) / (2 : ℝ) ^ b
  let eta : ℝ := 1 / (2 : ℝ) ^ b
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    exact (div_le_one hd).mpr (by exact_mod_cast hAD)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    dsimp [s]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [Real.sq_sqrt hp0, Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
    ring
  have hcomp : ((D - A : ℕ) : ℝ) / D = 1 - p := by
    rw [Nat.cast_sub hAD]
    dsimp [p]
    field_simp [hd.ne']
  have ha : |a - s| ≤ eta := by
    have h := massRoot_error (D - A) D b hD
    rw [hcomp] at h
    exact h
  have hb : |v - c| ≤ eta := massRoot_error A D b hD
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have hparam : |a / (1 + v) - s / (1 + c)| ≤ 2 * eta :=
    stereographic_parameter_error a v c s eta hv hc hs hs1 heta ha hb
  have hq : (massRoot (D - A) D b : ℝ) /
      (2 ^ b + massRoot A D b : ℕ) = a / (1 + v) := by
    have hvp : 1 + v ≠ 0 := by positivity
    have hsum : ((2 : ℝ) ^ b + (massRoot A D b : ℝ)) ≠ 0 := by positivity
    dsimp [a, v]
    push_cast
    field_simp [ht.ne', hsum, hvp]
  rw [packet_point_eq_realCayley, hq]
  change ‖realCayley (a / (1 + v)) - ((c : ℂ) + (s : ℂ) * Complex.I)‖ ≤ _
  rw [← realCayley_circle c s hc hcs]
  calc
    _ ≤ 2 * |a / (1 + v) - s / (1 + c)| := realCayley_lipschitz _ _
    _ ≤ 2 * (2 * eta) := mul_le_mul_of_nonneg_left hparam (by norm_num)
    _ = 4 / (2 : ℝ) ^ b := by dsimp [eta]; ring

end QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation

namespace QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Real plane rotation form, including differences which need not be unitary. -/
noncomputable def planeRotation (a b : ℝ) : Matrix Bool Bool ℂ :=
  fun i j => if i then (if j then (a : ℂ) else (b : ℂ))
    else (if j then -(b : ℂ) else (a : ℂ))

theorem planeRotation_gram (a b : ℝ) :
    (planeRotation a b)ᴴ * planeRotation a b =
      (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [planeRotation, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> ring

/-- Exact L2-operator norm, not a Frobenius-norm relaxation. -/
theorem planeRotation_norm (a b : ℝ) :
    ‖planeRotation a b‖ = ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have hm : ‖planeRotation a b‖ * ‖planeRotation a b‖ = a ^ 2 + b ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, planeRotation_gram,
      norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hp : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [norm_nonneg (planeRotation a b), norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]

theorem planeRotation_sub (a b c d : ℝ) :
    planeRotation a b - planeRotation c d = planeRotation (a - c) (b - d) := by
  ext i j
  cases i <;> cases j <;> simp [planeRotation]
  ring

theorem planeRotation_difference_norm (a b c d : ℝ) :
    ‖planeRotation a b - planeRotation c d‖ =
      ‖((a : ℂ) + (b : ℂ) * Complex.I) - ((c : ℂ) + (d : ℂ) * Complex.I)‖ := by
  rw [planeRotation_sub, planeRotation_norm]
  congr 1
  push_cast
  ring

/-- The original finite packet matrix is the same real plane form. -/
theorem realRotation_eq_plane (z : Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.GaussianRat) :
    realRotation z = planeRotation (z.1 : ℝ) (z.2 : ℝ) := by
  ext i j
  cases i <;> cases j <;> simp [realRotation, planeRotation]

/-- Matrix consumer of the actual packet's proved point-error endpoint, using
exactly the same finite producer and premises. -/
theorem packet_rotation_error (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖realRotation (packet A D b).data -
      planeRotation (Real.sqrt ((A : ℝ) / D)) (Real.sqrt (1 - (A : ℝ) / D))‖ ≤
      4 / (2 : ℝ) ^ b := by
  rw [realRotation_eq_plane, planeRotation_difference_norm]
  simpa only [Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase.gaussianRatComplex,
    Complex.ofReal_ratCast] using
    packet_point_error A D b hD hAD

end QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation
