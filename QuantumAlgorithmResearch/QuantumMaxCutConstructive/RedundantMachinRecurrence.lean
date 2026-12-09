import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantCayley
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! Exact stored-field recurrence for the reciprocal Machin series.

The odd denominator and reciprocal power are updated as natural data, while
the original redundant fraction addition is retained for the accumulator.
These are data identities, not paid-machine execution claims.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantMachinRecurrence
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def signPair (negative : Bool) : Pair := if negative then (0, 1) else (1, 0)
def parity : ℕ → Bool
  | 0 => false
  | n + 1 => !(parity n)
def unitOver (negative : Bool) (denominator : ℕ) (hden : 0 < denominator) : Frac :=
  ⟨signPair negative, (denominator, 0), Nat.ne_of_gt hden⟩
def termData (negative : Bool) (power odd : ℕ) (hp : 0 < power) (ho : 0 < odd) : Frac :=
  unitOver negative (power * odd) (Nat.mul_pos hp ho)
def term (v L : ℕ) (hv : 0 < v) : Frac :=
  termData (parity L) (v ^ (2 * L + 1)) (2 * L + 1)
    (pow_pos hv _) (by omega)
def originalTerm (v L : ℕ) : Frac :=
  div (mul (pow (neg (ofNat 1)) L)
    (pow (div (ofNat 1) (ofNat v)) (2 * L + 1))) (ofNat (2 * L + 1))

private theorem frac_ext {x y : Frac} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x
  cases y
  cases hn
  cases hd
  rfl

theorem parity_eq_mod (L : ℕ) : parity L = decide (L % 2 = 1) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [parity, ih]
    by_cases h : L % 2 = 1
    · have hs : (L + 1) % 2 = 0 := by omega
      simp [h, hs]
    · have hs : (L + 1) % 2 = 1 := by omega
      simp [h, hs]

theorem termData_num (negative : Bool) (power odd : ℕ) (hp : 0 < power) (ho : 0 < odd) :
    (termData negative power odd hp ho).num = signPair negative := rfl
theorem termData_den (negative : Bool) (power odd : ℕ) (hp : 0 < power) (ho : 0 < odd) :
    (termData negative power odd hp ho).den = (power * odd, 0) := rfl
theorem term_num (v L : ℕ) (hv : 0 < v) : (term v L hv).num = signPair (parity L) := rfl
theorem term_den (v L : ℕ) (hv : 0 < v) :
    (term v L hv).den = (v ^ (2 * L + 1) * (2 * L + 1), 0) := rfl

theorem reciprocal_eq (v : ℕ) (hv : 0 < v) :
    div (ofNat 1) (ofNat v) = unitOver false v hv := by
  apply frac_ext <;>
    simp [div, inv, ofNat, Nat.ne_of_gt hv, unitOver, signPair, mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul]

theorem pow_reciprocal (v : ℕ) (hv : 0 < v) (n : ℕ) :
    pow (unitOver false v hv) n = unitOver false (v ^ n) (pow_pos hv n) := by
  induction n with
  | zero =>
    apply frac_ext <;> simp [pow, ofNat, unitOver, signPair]
  | succ n ih =>
    rw [pow, ih]
    apply frac_ext <;> simp [mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, unitOver, signPair, Nat.pow_succ]

theorem pow_neg_one (L : ℕ) :
    pow (neg (ofNat 1)) L = unitOver (parity L) 1 (by decide) := by
  induction L with
  | zero =>
    apply frac_ext <;> simp [pow, ofNat, unitOver, signPair, parity]
  | succ L ih =>
    rw [pow, ih]
    cases h : parity L <;> apply frac_ext <;>
      simp [parity, h, neg, ofNat, mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, unitOver, signPair]

theorem term_eq (v L : ℕ) (hv : 0 < v) : term v L hv = originalTerm v L := by
  unfold originalTerm
  rw [reciprocal_eq v hv, pow_reciprocal v hv, pow_neg_one]
  apply frac_ext <;> cases h : parity L <;>
    simp [term, termData, unitOver, signPair, h, div, inv, ofNat, mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul]

structure State where
  odd : ℕ
  power : ℕ
  negative : Bool
  acc : Frac
  odd_pos : 0 < odd
  power_pos : 0 < power

def initial (v : ℕ) (hv : 0 < v) : State :=
  ⟨1, v, false, ofNat 0, by decide, hv⟩
def advance (v : ℕ) (hv : 0 < v) (s : State) : State :=
  ⟨s.odd + 2, s.power * (v * v), !s.negative,
    add s.acc (termData s.negative s.power s.odd s.power_pos s.odd_pos),
    by have h := s.odd_pos; omega, Nat.mul_pos s.power_pos (Nat.mul_pos hv hv)⟩
def run (v : ℕ) (hv : 0 < v) (L : ℕ) : State := (advance v hv)^[L] (initial v hv)
def expected (v L : ℕ) (hv : 0 < v) : State :=
  ⟨2 * L + 1, v ^ (2 * L + 1), parity L,
    RedundantCayley.atan (div (ofNat 1) (ofNat v)) L,
    by omega, pow_pos hv _⟩

private theorem state_ext {s t : State} (ho : s.odd = t.odd) (hp : s.power = t.power)
    (hn : s.negative = t.negative) (ha : s.acc = t.acc) : s = t := by
  cases s
  cases t
  cases ho
  cases hp
  cases hn
  cases ha
  rfl

theorem advance_expected (v L : ℕ) (hv : 0 < v) :
    advance v hv (expected v L hv) = expected v (L + 1) hv := by
  apply state_ext
  · simp only [advance, expected]
    omega
  · change v ^ (2 * L + 1) * (v * v) = v ^ (2 * (L + 1) + 1)
    calc
      v ^ (2 * L + 1) * (v * v) = v ^ (2 * L + 1) * v ^ 2 := by rw [pow_two]
      _ = v ^ ((2 * L + 1) + 2) := (pow_add v (2 * L + 1) 2).symm
      _ = v ^ (2 * (L + 1) + 1) := by congr 1
  · rfl
  · change add (RedundantCayley.atan (div (ofNat 1) (ofNat v)) L) (term v L hv) = _
    rw [term_eq]
    rfl

theorem run_eq_expected (v L : ℕ) (hv : 0 < v) : run v hv L = expected v L hv := by
  induction L with
  | zero =>
    apply state_ext <;> simp [run, initial, expected, parity, RedundantCayley.atan]
  | succ L ih =>
    rw [run, Function.iterate_succ_apply', ← run, ih, advance_expected]

theorem run_acc (v L : ℕ) (hv : 0 < v) :
    (run v hv L).acc = RedundantCayley.atan (div (ofNat 1) (ofNat v)) L := by
  rw [run_eq_expected]
  rfl

theorem run_odd (v L : ℕ) (hv : 0 < v) : (run v hv L).odd = 2 * L + 1 := by
  rw [run_eq_expected]
  rfl
theorem run_power (v L : ℕ) (hv : 0 < v) : (run v hv L).power = v ^ (2 * L + 1) := by
  rw [run_eq_expected]
  rfl
theorem run_negative (v L : ℕ) (hv : 0 < v) : (run v hv L).negative = parity L := by
  rw [run_eq_expected]
  rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantMachinRecurrence
