import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalDataSize
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-!
# Actual Machin/Cayley/grid rational field sizes

The bounds concern the numerator and denominator of the exact normalized
rational values computed by the pinned programs. Repeated squaring has
exponential bit growth in its iteration count; the actual table precision
converts that growth into a polynomial bound in the grid denominator.
These data bounds do not pay TM0 arithmetic or intermediate execution costs.
-/

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize PellGridTable PellGateParameters

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridDataSize

/-- Both actual normalized coordinates obey the same size bound. -/
def PairBound (b : ℕ) (z : GaussianRat) : Prop := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b z.1 ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b z.2

theorem pair_mono {b c : ℕ} {z : GaussianRat} (h : PairBound b z) (hbc : b ≤ c) : PairBound c z :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono h.1 hbc, Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono h.2 hbc⟩

/-- Quadratic bit budget for the actual recursive rational arctan sum. -/
theorem atan_bound {b : ℕ} {x : ℚ} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b x) (L : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound ((b + 1) * L ^ 2 + L) (atanRatSeries x L) := by
  induction L with
  | zero => simpa only [atanRatSeries, pow_two, mul_zero, add_zero] using Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.zero
  | succ L ih =>
    have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 0 ((-1 : ℚ) ^ L) := by
      simpa only [Nat.mul_zero] using Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.pow (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.neg Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.one) L
    have ht := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.div (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul hs (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.pow hx (2 * L + 1)))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.natCast (2 * L + 1))
    have hsum := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.add ih ht
    have he : ((b + 1) * L ^ 2 + L) + (0 + (2 * L + 1) * b + (2 * L + 1)) + 1 =
        (b + 1) * (L + 1) ^ 2 + (L + 1) := by ring
    rw [he] at hsum
    simpa only [atanRatSeries, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hsum

def piBudget (d : ℕ) : ℕ := 18 * (d + 3) ^ 2 + 2 * (d + 3) + 7

/-- Actual piRatApprox fields, not only its real accuracy or operation count. -/
theorem pi_bound (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound (piBudget d) (piRatApprox d) := by
  have h5 : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 8 (1 / 5 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have h239 : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 8 (1 / 239 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have h16 : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 4 (16 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have h4 : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 2 (4 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h16 (atan_bound h5 (d + 3)))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h4 (atan_bound h239 (d + 3)))
  have he : (4 + ((8 + 1) * (d + 3) ^ 2 + (d + 3))) +
      (2 + ((8 + 1) * (d + 3) ^ 2 + (d + 3))) + 1 = piBudget d := by unfold piBudget; ring
  rw [he] at h
  exact h

theorem square_bound {b : ℕ} {z : GaussianRat} (h : PairBound b z) :
    PairBound (4 * b + 1) (squareGaussianRat z) := by
  constructor
  · exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h.1 h.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h.2 h.2)) (by omega)
  · exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.add (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h.1 h.2) (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h.1 h.2)) (by omega)

/-- A coarse closed bound for the exact data after each repeated-squaring loop. -/
theorem loop_bound {b : ℕ} {z : GaussianRat} (h : PairBound b z) (r : ℕ) :
    PairBound ((b + 1) * 8 ^ r) (squareLoop z r).1 := by
  induction r with
  | zero => simpa only [squareLoop, pow_zero, mul_one] using pair_mono h (Nat.le_succ b)
  | succ r ih =>
    have hs := square_bound ih
    apply pair_mono hs
    rw [pow_succ]
    have hp : 0 < (b + 1) * 8 ^ r := by positivity
    nlinarith

theorem cayley_bound {b : ℕ} {x : ℚ} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b x) : PairBound (4 * b + 2) (cayleyRat x) := by
  have hsq := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.pow hx 2
  have hd := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.add Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.one hsq
  have hn := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.sub Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.one hsq
  have htwo : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 1 (2 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  constructor
  · exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.div hn hd) (by omega)
  · exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.div (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul htwo hx) hd) (by omega)

/-- The pinned initializer and its same subsequent squaring loop are bounded. -/
theorem counted_phase_bound {b : ℕ} {x : ℚ} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b x) (d : ℕ) :
    PairBound ((4 * (b + d + 1) + 3) * 8 ^ d) (countedCayleyPhase x d).1 := by
  have htwo : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 1 (2 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have ht : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound (b + d + 1) (x / (2 * (2 : ℚ) ^ d)) := by
    exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.div hx (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul htwo (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.pow htwo d))) (by omega)
  have hi := cayley_bound ht
  have h := loop_bound hi d
  simpa only [countedCayleyPhase, countedCayleyInit_value_and_cost, Nat.add_assoc] using h

def angleBudget (q d : ℕ) : ℕ := piBudget d + 3 * q + 3

theorem angle_bound (q : ℕ) (j : ℤ) (d : ℕ) (hj : j.natAbs ≤ 2 * q) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound (angleBudget q d) (smallAngle q j d) := by
  have h8 : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound 3 (8 : ℚ) := by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound; decide +kernel
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.div (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.neg (pi_bound d)) (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.intCast j))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul h8 (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.natCast q))
  exact Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono h (by unfold angleBudget; omega)

def phaseBudget (q d : ℕ) : ℕ := ((4 * (angleBudget q d + d + 1) + 3) * 8 ^ d + 1) * 512

/-- Actual phaseData includes the extra three squarings after countedCayleyPhase. -/
theorem phase_bound (q : ℕ) (j : ℤ) (d : ℕ) (hj : j.natAbs ≤ 2 * q) :
    PairBound (phaseBudget q d) (phaseData q j d) := by
  have h := loop_bound (counted_phase_bound (angle_bound q j d hj) d) 3
  simpa only [phaseData, phaseBudget, show (8 : ℕ) ^ 3 = 512 from rfl] using h

theorem scale_bound {b : ℕ} {a : ℚ} {z : GaussianRat} (ha : Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b a) (hz : PairBound b z) :
    PairBound (2 * b) (scalePair a z) := by
  exact ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul ha hz.1) (by omega), Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.mul ha hz.2) (by omega)⟩

theorem conj_bound {b : ℕ} {z : GaussianRat} (hz : PairBound b z) : PairBound b (conjPair z) :=
  ⟨hz.1, Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.neg hz.2⟩

theorem neg_bound {b : ℕ} {z : GaussianRat} (hz : PairBound b z) : PairBound b (-z) :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.neg hz.1, Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.neg hz.2⟩

/-- Every coordinate of every actual finite grid entry has its field bound. -/
theorem table_bound (k d : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    PairBound (2 * phaseBudget (denominator k) d) (table k d i u v) := by
  have hq := (positive_and_range k).1
  have hj : (i.2.1 : ℤ).natAbs ≤ 2 * denominator k := by
    simp only [Int.natAbs_natCast]
    have hi := i.2.1.isLt
    omega
  have hp : ((i.1 : ℤ) + i.2.2).natAbs ≤ 2 * denominator k := by
    have h := Int.natAbs_add_le (i.1 : ℤ) (i.2.2 : ℤ)
    simp only [Int.natAbs_natCast] at h
    have h1 := i.1.isLt
    have h2 := i.2.2.isLt
    omega
  have hm : ((i.1 : ℤ) - i.2.2).natAbs ≤ 2 * denominator k := by
    have h := Int.natAbs_add_le (i.1 : ℤ) (-(i.2.2 : ℤ))
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at h
    have h1 := i.1.isLt
    have h2 := i.2.2.isLt
    simpa only [sub_eq_add_neg] using (show ((i.1 : ℤ) + -(i.2.2 : ℤ)).natAbs ≤ 2 * denominator k by omega)
  have hz := phase_bound (denominator k) (i.2.1 : ℤ) d hj
  have ha := scale_bound hz.1 (phase_bound (denominator k) _ d hp)
  have hb := scale_bound hz.2 (phase_bound (denominator k) _ d hm)
  dsimp only [table]
  split_ifs
  · exact ha
  · exact hb
  · exact neg_bound (conj_bound hb)
  · exact conj_bound ha

/-- Explicit polynomial in q and d after eliminating the dyadic growth. -/
def gridBudget (q d : ℕ) : ℕ :=
  1024 * ((4 * (angleBudget q d + d + 1) + 3) * (36000 * q ^ 2) ^ 3 + 1)

def gridPolynomial (q : ℕ) : ℕ := gridBudget q (36000 * q ^ 2)

theorem piBudget_mono {d e : ℕ} (h : d ≤ e) : piBudget d ≤ piBudget e := by
  have hs := Nat.mul_le_mul (Nat.add_le_add_right h 3) (Nat.add_le_add_right h 3)
  dsimp [piBudget]
  nlinarith

theorem gridBudget_mono (q : ℕ) {d e : ℕ} (h : d ≤ e) : gridBudget q d ≤ gridBudget q e := by
  have hp := piBudget_mono h
  have hc : 4 * (angleBudget q d + d + 1) + 3 ≤ 4 * (angleBudget q e + e + 1) + 3 := by
    unfold angleBudget
    omega
  have hm := Nat.mul_le_mul_right ((36000 * q ^ 2) ^ 3) hc
  unfold gridBudget
  nlinarith only [hm]

/-- A q-only polynomial bound on both normalized fields of the certified table. -/
theorem certified_bound (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    PairBound (gridPolynomial (denominator k)) (certifiedTable k i u v) := by
  let q := denominator k
  let d := tablePrecision k
  have hdy := (tablePrecision_scale k).2
  have h8 : 8 ^ d ≤ (36000 * q ^ 2) ^ 3 := by
    have he : (8 : ℕ) ^ d = (2 ^ d) ^ 3 := by
      change (2 ^ 3) ^ d = (2 ^ d) ^ 3
      rw [← pow_mul, Nat.mul_comm 3 d, pow_mul]
    rw [he]
    exact Nat.pow_le_pow_left hdy.le 3
  have hp := Nat.mul_le_mul_left (4 * (angleBudget q d + d + 1) + 3) h8
  have hb : 2 * phaseBudget q d ≤ gridBudget q d := by
    unfold phaseBudget gridBudget
    nlinarith only [hp]
  have hd : d ≤ 36000 * q ^ 2 := (Nat.lt_two_pow_self (n := d)).le.trans hdy.le
  apply pair_mono (table_bound k d i u v)
  exact hb.trans (gridBudget_mono q hd)

/-- The literal numerator/denominator binary-span measure of the same grid output. -/
theorem certified_span (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.binarySpan (certifiedTable k i u v).1 ≤ 2 * gridPolynomial (denominator k) + 3 ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.binarySpan (certifiedTable k i u v).2 ≤ 2 * gridPolynomial (denominator k) + 3 :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.span_le (certified_bound k i u v).1, Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.span_le (certified_bound k i u v).2⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridDataSize
