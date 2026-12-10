module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational coefficient setup shared by the three scalar regimes

Shrink the signed rational argument, evaluate the two Taylor polynomials
there, and double it using rounded multiplication. The execution never
divides by the difference of frequencies.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix

/-- One letter of a Pauli string in wire order. -/
inductive PauliAxis
  | one | x | y | z
  deriving DecidableEq, Repr

/-- An explicit frequency and a signed pair of Pauli strings. -/
structure RawG14Block where
  frequency : ℚ
  p : List PauliAxis
  q : List PauliAxis
  pNegative : Bool
  qNegative : Bool
  deriving DecidableEq, Repr

/-- The finite known setup data, with the physical attenuation shared by all blocks. -/
structure RawG14Input where
  attenuation : ℚ
  time : ℚ
  accuracy : ℚ
  failure : ℚ
  dataWires : ℕ
  labelWires : ℕ
  blocks : List RawG14Block
  deriving DecidableEq, Repr

/-- Count the wire locations with two distinct nonidentity Pauli letters. -/
def RawG14Block.anticommutingSites (b : RawG14Block) : ℕ :=
  (b.p.zip b.q).countP (fun p => p.1 != .one && p.2 != .one && p.1 != p.2)

/-- Test block lengths, frequency sign, and the odd parity of anticommuting sites. -/
def RawG14Block.legal (b : RawG14Block) (n : ℕ) : Bool :=
  decide (0 ≤ b.frequency ∧ b.p.length = n ∧ b.q.length = n ∧
    b.anticommutingSites % 2 = 1)

/-- Validate the explicit block list and the rational accuracy and failure ranges. -/
def RawG14Input.legal (r : RawG14Input) : Bool :=
  let count := r.blocks.length
  decide (0 ≤ r.attenuation ∧ 0 < r.accuracy ∧ r.accuracy ≤ 1 ∧
    0 < r.failure ∧ r.failure < 1 ∧ 0 < r.dataWires ∧ count.log2 = r.labelWires) &&
    (2 ^ r.labelWires == count) && r.blocks.all (fun block => block.legal r.dataWires)

/-- The signed entire-function argument obtained exactly from the three rationals. -/
def scalarArgument (a ω t : ℚ) : ℚ := (a ^ 2 - ω ^ 2) * t ^ 2

/-- The coefficient envelope before the growth of the even and odd series. -/
def inputEnvelope (a ω t : ℚ) : ℚ := 1 + (|a| + |ω|) * |t|

/-- Round down to a dyadic mesh with a specified width. -/
def dyadicFloor (p : ℕ) (x : ℚ) : ℚ :=
  (⌊(2 : ℚ) ^ p * x⌋ : ℤ) / (2 : ℚ) ^ p

/-- Dyadic rounding introduces at most one mesh unit of error even on negative input. -/
theorem dyadic_floor_error (p : ℕ) (x : ℚ) :
    |dyadicFloor p x - x| ≤ 1 / (2 : ℚ) ^ p := by
  let k := (2 : ℚ) ^ p
  have hk : 0 < k := pow_pos (by norm_num) _
  have hlo : (⌊k * x⌋ : ℚ) ≤ k * x := Int.floor_le _
  have hhi : k * x < (⌊k * x⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hle : (⌊k * x⌋ : ℚ) / k ≤ x :=
    (div_le_iff₀ hk).2 (by simpa only [mul_comm] using hlo)
  have hlt : x < ((⌊k * x⌋ : ℚ) + 1) / k :=
    (lt_div_iff₀ hk).2 (by simpa only [mul_comm] using hhi)
  rw [add_div] at hlt
  change |(⌊k * x⌋ : ℚ) / k - x| ≤ 1 / k
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- Rounding preserves the value one on every dyadic mesh. -/
@[simp] theorem dyadic_floor_one (p : ℕ) : dyadicFloor p 1 = 1 := by
  have he : (2 : ℚ) ^ p = (((2 : ℤ) ^ p : ℤ) : ℚ) := by norm_cast
  unfold dyadicFloor
  rw [mul_one, he, Int.floor_intCast]
  exact div_self (by positivity)

/-- Evaluate the even or odd entire series through the given degree. -/
def scalarTaylor (offset : ℕ) (u : ℚ) : ℕ → ℚ
  | 0 => 1 / (offset.factorial : ℚ)
  | n + 1 => scalarTaylor offset u n + u ^ (n + 1) / ((2 * (n + 1) + offset).factorial : ℚ)

/-- At the exact critical argument, the Taylor computation returns its constant term. -/
theorem scalar_taylor_zero (offset n : ℕ) :
    scalarTaylor offset 0 n = 1 / (offset.factorial : ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scalarTaylor, ih]

/-- One rounded update for the even and odd values at four times the argument. -/
def doubleRounded (p : ℕ) (xy : ℚ × ℚ) : ℚ × ℚ :=
  (dyadicFloor p (2 * xy.1 ^ 2 - 1), dyadicFloor p (xy.1 * xy.2))

/-- Evaluate the Taylor seed at the shrunk argument and perform the requested doublings. -/
def doubledTaylor (u : ℚ) (s p : ℕ) : ℚ × ℚ :=
  let v := u / (4 : ℚ) ^ s
  (doubleRounded p)^[s] (dyadicFloor p (scalarTaylor 0 v p), dyadicFloor p (scalarTaylor 1 v p))

/-- The whole executable scalar path evaluates the critical argument exactly. -/
theorem doubled_taylor_zero (s p : ℕ) : doubledTaylor 0 s p = (1, 1) := by
  unfold doubledTaylor
  simp only [zero_div, scalar_taylor_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    div_one, dyadic_floor_one]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    norm_num [doubleRounded]

/-- One doubling amplifies the existing coordinate error by at most six times the exact
coordinate envelope, then adds at most one mesh unit. -/
theorem doubling_error (p : ℕ) (x y X Y A e : ℚ) (hA : 1 ≤ A) (he : e ≤ 1)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hX : |X - x| ≤ e) (hY : |Y - y| ≤ e) :
    |(doubleRounded p (X, Y)).1 - (2 * x ^ 2 - 1)| ≤ 6 * A * e + 1 / (2 : ℚ) ^ p ∧
    |(doubleRounded p (X, Y)).2 - x * y| ≤ 6 * A * e + 1 / (2 : ℚ) ^ p := by
  have he₀ : 0 ≤ e := (abs_nonneg _).trans hX
  have hbound (v V : ℚ) (hv : |v| ≤ A) (hV : |V - v| ≤ e) : |V| ≤ A + 1 := by
    calc
      |V| = |(V - v) + v| := by rw [sub_add_cancel]
      _ ≤ |V - v| + |v| := abs_add_le _ _
      _ ≤ A + 1 := by linarith
  have hdiffC : |(2 * X ^ 2 - 1) - (2 * x ^ 2 - 1)| ≤ 6 * A * e := by
    have hplus : |X + x| ≤ 2 * A + 1 :=
      (abs_add_le X x).trans (by linarith [hbound x X hx hX])
    calc
      _ = 2 * |X - x| * |X + x| := by
        rw [show (2 * X ^ 2 - 1) - (2 * x ^ 2 - 1) = 2 * (X - x) * (X + x) by ring,
          abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
      _ ≤ 2 * e * (2 * A + 1) := by gcongr
      _ ≤ 6 * A * e := by nlinarith [mul_nonneg he₀ (sub_nonneg.mpr hA)]
  have hdiffS : |X * Y - x * y| ≤ 6 * A * e := by
    calc
      _ = |(X - x) * Y + x * (Y - y)| := by congr 1; ring
      _ ≤ |(X - x) * Y| + |x * (Y - y)| := abs_add_le _ _
      _ = |X - x| * |Y| + |x| * |Y - y| := by rw [abs_mul, abs_mul]
      _ ≤ e * (A + 1) + A * e := by
        gcongr
        exact hbound y Y hy hY
      _ ≤ 6 * A * e := by nlinarith [mul_nonneg he₀ (sub_nonneg.mpr hA)]
  have hround (z v : ℚ) (h : |z - v| ≤ 6 * A * e) :
      |dyadicFloor p z - v| ≤ 6 * A * e + 1 / (2 : ℚ) ^ p := by
    calc
      _ = |(dyadicFloor p z - z) + (z - v)| := by congr 1; ring
      _ ≤ |dyadicFloor p z - z| + |z - v| := abs_add_le _ _
      _ ≤ _ := by linarith [dyadic_floor_error p z]
  exact ⟨hround _ _ hdiffC, hround _ _ hdiffS⟩

/-- A bit-length bound on the number of shifts needed to enter the small Taylor interval. -/
def shrinkSteps (u : ℚ) : ℕ :=
  if u = 0 then 0 else u.num.natAbs.log2 / 2 + 2

/-- A strict integer upper bound on the positive square-root growth parameter. -/
def growthSteps (u : ℚ) : ℕ :=
  if 0 < u then Nat.sqrt (u.num.natAbs / u.den) + 1 else 0

/-- An executable bound on the norm of the rescaled propagator and its inverse. -/
def radiusCap (a ω t : ℚ) : ℚ :=
  2 * inputEnvelope a ω t * (4 : ℚ) ^ growthSteps (scalarArgument a ω t)

/-- A conservative precision found from integer bit length and the component envelope. -/
def coefficientPrecision (u H sharedRadius ε : ℚ) : ℕ :=
  3 * shrinkSteps u + 2 * growthSteps u +
    (32 * H * sharedRadius / ε).num.natAbs.log2 + 1

/-- The same raw rational coefficient routine is used in all three regimes. -/
def rawCoefficients (a ω t sharedRadius ε : ℚ) : Coefficients :=
  let u := scalarArgument a ω t
  let p := coefficientPrecision u (inputEnvelope a ω t) sharedRadius ε
  let pair := doubledTaylor u (shrinkSteps u) p
  ⟨pair.1, ω * t * pair.2, a * t * pair.2⟩

/-- At the critical point the coefficient routine produces the three exact signed rationals. -/
theorem raw_coefficients_critical (a t sharedRadius ε : ℚ) :
    rawCoefficients a a t sharedRadius ε = ⟨1, a * t, a * t⟩ := by
  simp [rawCoefficients, scalarArgument, doubled_taylor_zero]

/-- At zero time the coefficient routine produces the identity in every regime. -/
theorem raw_coefficients_zero_time (a ω sharedRadius ε : ℚ) :
    rawCoefficients a ω 0 sharedRadius ε = ⟨1, 0, 0⟩ := by
  simp [rawCoefficients, scalarArgument, doubled_taylor_zero]

open scoped Matrix.Norms.L2Operator in
/-- At criticality the exact returned coefficients give the matrix exponential of the
shifted physical generator, for either sign of the rational time. -/
theorem raw_critical_exponential {I : Type*} [Fintype I] [DecidableEq I]
    (a t radius ε : ℚ) (P Q : Matrix I I ℂ) (hP : P * P = 1) (hQ : Q * Q = 1)
    (hPQ : P * Q = -(Q * P)) :
    NormedSpace.exp ((t : ℂ) • ((Complex.I * (a : ℂ)) • P + (a : ℂ) • Q)) =
      coefficientMatrix (rawCoefficients a a t radius ε) P Q := by
  let G := (Complex.I * (a : ℂ)) • P + (a : ℂ) • Q
  let X := (t : ℂ) • G
  have hG : G * G = 0 := by
    simpa [G, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator]
      using Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator_square
        P Q (a : ℝ) (a : ℝ) hP hQ hPQ
  have hX : X ^ 2 = 0 := by
    simp [X, pow_two, hG]
  change NormedSpace.exp X = _
  have he : NormedSpace.exp X = 1 + X := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n) = 1 + X
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
      have hn' : 2 ≤ n := Nat.le_of_not_gt (fun hn' => hn (Finset.mem_range.mpr hn'))
      rw [pow_eq_zero_of_le hn' hX, smul_zero])]
    simp [Finset.sum_range_succ]
  have h₁ : (t : ℂ) * (Complex.I * (a : ℂ)) = ((a : ℂ) * (t : ℂ)) * Complex.I := by ring
  have h₂ : (t : ℂ) * (a : ℂ) = (a : ℂ) * (t : ℂ) := mul_comm _ _
  rw [he, raw_coefficients_critical]
  simp only [X, G, coefficientMatrix, Rat.cast_one, Rat.cast_mul, one_smul, smul_add,
    smul_smul, h₁, h₂, add_assoc]

/-- The public scale has a floor of one and takes the maximum of all branch masses. -/
def publicScale (cs : List Coefficients) : ℚ :=
  cs.foldr (fun c out => max (mass c) out) 1

/-- The scale is positive even when the input family has only zero coefficient rows. -/
theorem public_scale_pos (cs : List Coefficients) : 0 < publicScale cs := by
  induction cs with
  | nil => norm_num [publicScale]
  | cons c cs ih => exact ih.trans_le (le_max_right (mass c) (publicScale cs))

/-- Every generated row fits in the common public scale. -/
theorem mass_le_public_scale (cs : List Coefficients) (c : Coefficients) (h : c ∈ cs) :
    mass c ≤ publicScale cs := by
  induction cs with
  | nil => simp at h
  | cons first rest ih =>
    rcases List.mem_cons.mp h with he | hr
    · subst first
      exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

/-- The stored coefficient rows and their one normalization. -/
structure RawSetup where
  scale : ℚ
  coefficients : List Coefficients
  deriving DecidableEq, Repr

/-- A common numerical envelope used for selecting coefficient and rotation precision. -/
def sharedRadius (r : RawG14Input) : ℚ :=
  r.blocks.foldr (fun b out => max (radiusCap r.attenuation b.frequency r.time) out) 1

/-- Compute every coefficient row from the legal input, using one common accuracy envelope. -/
def computeRawSetup (r : RawG14Input) : Option RawSetup :=
  if r.legal then
    let R := sharedRadius r
    let cs := r.blocks.map (fun b => rawCoefficients r.attenuation b.frequency r.time R r.accuracy)
    some ⟨publicScale cs, cs⟩
  else none

/-- For any emitted row the same successful corner is available at the stored public scale. -/
theorem raw_setup_row {I : Type*} [Fintype I] [DecidableEq I] (r : RawG14Input)
    (out : RawSetup) (hrun : computeRawSetup r = some out) (c : Coefficients)
    (hc : c ∈ out.coefficients) (P Q : Matrix I I ℂ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress
      (Qatlib.Concepts.BlockEncoding.LCU.prepareLift (amplitudes out.scale c))
      (Qatlib.Concepts.BlockEncoding.LCU.select (selectBranches c P Q))
      (Qatlib.Concepts.BlockEncoding.LCU.prepareLift (amplitudes out.scale c)) =
      (out.scale : ℂ)⁻¹ • coefficientMatrix c P Q := by
  unfold computeRawSetup at hrun
  split at hrun
  · cases hrun
    exact padded_corner _ c P Q (public_scale_pos _) (mass_le_public_scale _ c hc)
  · cases hrun

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
