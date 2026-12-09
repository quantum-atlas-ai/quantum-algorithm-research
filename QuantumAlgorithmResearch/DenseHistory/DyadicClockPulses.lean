import QuantumAlgorithmResearch.DenseHistory.ClockComputedWeight
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.GeomSum
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Finite dyadic pulse descriptors for the actual midpoint clocks. The raw
physical bits use precisely Clock.clockLabel/booleanWordLSBValue, so bit i
has weight 2^i. Static time uses q+1 descriptors. Primitive time is the
Cartesian product of two q+1 atom lists, hence (q+1)^2 descriptors, with
constant, first-clock, second-clock and two-clock controls.

Every descriptor is retained, including zero time. Thus q=0 still has one
zero static descriptor and one zero primitive descriptor; shifted time has
one additional descriptor even at T=0. There is no zero-time execution or
Native-count optimization assertion. No quantum signal, controlled-evolution
implementation, AND success law, common workspace or precision composition
is constructed here. The absolute-time sums count the complete fixed table,
not merely the net time of active descriptors on a particular label.

All constructors use finite rational arithmetic and q-sized atom lists.
No list of 2^q labels is produced.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.DyadicClockPulses

open scoped BigOperators

open FilteredEvolution

inductive Control (q : ℕ) where
  | constant
  | first (i : Fin q)
  | second (k : Fin q)
  | both (i k : Fin q)
  deriving DecidableEq, Repr

structure Pulse (q : ℕ) where
  control : Control q
  time : ℚ
  deriving DecidableEq, Repr

def Control.ofAxes {q : ℕ} : Option (Fin q) → Option (Fin q) → Control q
  | none, none => .constant
  | some i, none => .first i
  | none, some k => .second k
  | some i, some k => .both i k

def Control.enabled {q : ℕ} : Control q → Reg q → Reg q → Bool
  | .constant, _, _ => true
  | .first i, x, _ => x i
  | .second k, _, y => y k
  | .both i k, x, y => x i && y k

def axisEnabled {q : ℕ} : Option (Fin q) → Reg q → Bool
  | none, _ => true
  | some i, x => x i

theorem enabled_ofAxes {q : ℕ} (a b : Option (Fin q)) (x y : Reg q) :
    (Control.ofAxes a b).enabled x y = (axisEnabled a x && axisEnabled b y) := by
  cases a <;> cases b <;> simp [Control.ofAxes, Control.enabled, axisEnabled]

/-- One constant atom and q individual physical bit atoms. -/
def axes (q : ℕ) : List (Option (Fin q)) := none :: List.ofFn (fun i : Fin q => some i)

theorem axes_length (q : ℕ) : (axes q).length = q + 1 := by simp [axes]

theorem axes_sum (q : ℕ) (f : Option (Fin q) → ℚ) :
    ((axes q).map f).sum = f none + ∑ i : Fin q, f (some i) := by
  simp [axes, List.map_ofFn, List.sum_ofFn, Function.comp_def]

def denominator (q : ℕ) : ℚ := (2 : ℚ) ^ q

theorem denominator_pos (q : ℕ) : 0 < denominator q := by unfold denominator; positivity
theorem denominator_one_le (q : ℕ) : 1 ≤ denominator q :=
  one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)

def staticCoefficient (q : ℕ) (S : ℚ) : Option (Fin q) → ℚ
  | none => S * (1 / denominator q - 1)
  | some i => S * (2 * (2 : ℚ) ^ i.val / denominator q)

def midpointCoefficient (q : ℕ) : Option (Fin q) → ℚ
  | none => 1 / (2 * denominator q)
  | some k => (2 : ℚ) ^ k.val / denominator q

def staticTerm (q : ℕ) (S : ℚ) (a : Option (Fin q)) : Pulse q :=
  ⟨Control.ofAxes a none, staticCoefficient q S a⟩

def primitiveTerm (q : ℕ) (S : ℚ) (a b : Option (Fin q)) : Pulse q :=
  ⟨Control.ofAxes a b, staticCoefficient q S a * midpointCoefficient q b⟩

def staticPulses (q : ℕ) (S : ℚ) : List (Pulse q) := (axes q).map (staticTerm q S)

def primitivePulses (q : ℕ) (S : ℚ) : List (Pulse q) :=
  (axes q).flatMap (fun a => (axes q).map (primitiveTerm q S a))

def shiftedPulses (q : ℕ) (S T : ℚ) : List (Pulse q) :=
  ⟨.constant, T⟩ :: primitivePulses q S

def contribution {q : ℕ} (p : Pulse q) (x y : Reg q) : ℚ :=
  if p.control.enabled x y then p.time else 0

def activeTime {q : ℕ} (ps : List (Pulse q)) (x y : Reg q) : ℚ :=
  (ps.map (fun p => contribution p x y)).sum

def absoluteTime {q : ℕ} (ps : List (Pulse q)) : ℚ := (ps.map (fun p => |p.time|)).sum

private theorem sum_product_map {A B : Type*} (as : List A) (bs : List B)
    (f : A → ℚ) (g : B → ℚ) :
    (as.flatMap (fun a => bs.map (fun b => f a * g b))).sum =
      (as.map f).sum * (bs.map g).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
      List.sum_map_mul_left, ih, add_mul]

theorem staticPulses_length (q : ℕ) (S : ℚ) : (staticPulses q S).length = q + 1 := by
  simp [staticPulses, axes_length]

theorem primitivePulses_length (q : ℕ) (S : ℚ) : (primitivePulses q S).length = (q + 1) ^ 2 := by
  have hlen (as : List (Option (Fin q))) :
      (as.flatMap (fun a => (axes q).map (primitiveTerm q S a))).length =
        as.length * (axes q).length := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        ih, Nat.add_mul, Nat.one_mul]
      omega
  simpa only [primitivePulses, axes_length, pow_two] using hlen (axes q)

theorem shiftedPulses_length (q : ℕ) (S T : ℚ) :
    (shiftedPulses q S T).length = (q + 1) ^ 2 + 1 := by
  simp only [shiftedPulses, List.length_cons, primitivePulses_length]

/-- Closed forms make the signs and each independent clock index explicit. -/
theorem primitive_constant_time (q : ℕ) (S : ℚ) :
    (primitiveTerm q S none none).time = -S * (denominator q - 1) / (2 * denominator q ^ 2) := by
  dsimp [primitiveTerm, staticCoefficient, midpointCoefficient]
  field_simp [(denominator_pos q).ne']
  ring

theorem primitive_first_time (q : ℕ) (S : ℚ) (i : Fin q) :
    (primitiveTerm q S (some i) none).time = S * (2 : ℚ) ^ i.val / denominator q ^ 2 := by
  dsimp [primitiveTerm, staticCoefficient, midpointCoefficient]
  field_simp [(denominator_pos q).ne']

theorem primitive_second_time (q : ℕ) (S : ℚ) (k : Fin q) :
    (primitiveTerm q S none (some k)).time =
      -S * (denominator q - 1) * (2 : ℚ) ^ k.val / denominator q ^ 2 := by
  dsimp [primitiveTerm, staticCoefficient, midpointCoefficient]
  field_simp [(denominator_pos q).ne']
  ring

theorem primitive_both_time (q : ℕ) (S : ℚ) (i k : Fin q) :
    (primitiveTerm q S (some i) (some k)).time =
      2 * S * (2 : ℚ) ^ (i.val + k.val) / denominator q ^ 2 := by
  dsimp [primitiveTerm, staticCoefficient, midpointCoefficient]
  rw [pow_add]
  field_simp [(denominator_pos q).ne']

theorem raw_label_sum (q : ℕ) (x : Reg q) :
    ((Clock.clockLabel q x).val : ℚ) =
      ∑ i : Fin q, if x i then (2 : ℚ) ^ i.val else 0 := by
  rw [Clock.clockLabel_val, boolean_word_lsb_value, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [Nat.cast_pow]

private theorem staticTerm_contribution (q : ℕ) (S : ℚ) (a : Option (Fin q)) (x y : Reg q) :
    contribution (staticTerm q S a) x y = if axisEnabled a x then staticCoefficient q S a else 0 := by
  cases a <;> rfl

private theorem primitiveTerm_contribution (q : ℕ) (S : ℚ)
    (a b : Option (Fin q)) (x y : Reg q) :
    contribution (primitiveTerm q S a b) x y =
      (if axisEnabled a x then staticCoefficient q S a else 0) *
        (if axisEnabled b y then midpointCoefficient q b else 0) := by
  simp only [contribution, primitiveTerm, enabled_ofAxes]
  cases ha : axisEnabled a x <;> cases hb : axisEnabled b y <;> simp

private theorem static_active_axis (q : ℕ) (S : ℚ) (x y : Reg q) :
    activeTime (staticPulses q S) x y =
      ((axes q).map (fun a => if axisEnabled a x then staticCoefficient q S a else 0)).sum := by
  simp only [activeTime, staticPulses, List.map_map, Function.comp_def, staticTerm_contribution]

private theorem primitive_active_factor (q : ℕ) (S : ℚ) (x y : Reg q) :
    activeTime (primitivePulses q S) x y =
      ((axes q).map (fun a => if axisEnabled a x then staticCoefficient q S a else 0)).sum *
        ((axes q).map (fun b => if axisEnabled b y then midpointCoefficient q b else 0)).sum := by
  simp only [activeTime, primitivePulses, List.map_flatMap, List.map_map,
    Function.comp_def, primitiveTerm_contribution]
  exact sum_product_map _ _ _ _

theorem static_active_rational (q : ℕ) (S : ℚ) (x y : Reg q) :
    activeTime (staticPulses q S) x y =
      S * Clock.rationalSymmetricMidpoint (2 ^ q) (Clock.clockLabel q x) / 2 := by
  rw [static_active_axis, axes_sum]
  simp only [axisEnabled, staticCoefficient, if_true]
  have ht (i : Fin q) : (if x i then S * (2 * (2 : ℚ) ^ i.val / denominator q) else 0) =
      (2 * S / denominator q) * (if x i then (2 : ℚ) ^ i.val else 0) := by
    cases hx : x i
    · norm_num
    · simp only [if_true]
      ring
  simp_rw [ht]
  rw [← Finset.mul_sum, ← raw_label_sum]
  simp only [Clock.rationalSymmetricMidpoint, Clock.rationalMidpoint, Nat.cast_pow, Nat.cast_ofNat]
  change S * (1 / denominator q - 1) +
      (2 * S / denominator q) * ((Clock.clockLabel q x).val : ℚ) =
    S * (4 * ((((Clock.clockLabel q x).val : ℚ) + 1 / 2) / denominator q) - 2) / 2
  field_simp [(denominator_pos q).ne']
  ring

private theorem midpoint_active_rational (q : ℕ) (y : Reg q) :
    ((axes q).map (fun b => if axisEnabled b y then midpointCoefficient q b else 0)).sum =
      Clock.rationalMidpoint (2 ^ q) (Clock.clockLabel q y) := by
  rw [axes_sum]
  simp only [axisEnabled, midpointCoefficient, if_true]
  have ht (k : Fin q) : (if y k then (2 : ℚ) ^ k.val / denominator q else 0) =
      (1 / denominator q) * (if y k then (2 : ℚ) ^ k.val else 0) := by
    cases hy : y k
    · norm_num
    · simp only [if_true]
      ring
  simp_rw [ht]
  rw [← Finset.mul_sum, ← raw_label_sum]
  simp only [Clock.rationalMidpoint, Nat.cast_pow, Nat.cast_ofNat]
  change 1 / (2 * denominator q) + (1 / denominator q) * ((Clock.clockLabel q y).val : ℚ) =
    (((Clock.clockLabel q y).val : ℚ) + 1 / 2) / denominator q
  field_simp [(denominator_pos q).ne']
  ring

theorem primitive_active_rational (q : ℕ) (S : ℚ) (x y : Reg q) :
    activeTime (primitivePulses q S) x y =
      Clock.rationalMidpoint (2 ^ q) (Clock.clockLabel q y) *
        (S * Clock.rationalSymmetricMidpoint (2 ^ q) (Clock.clockLabel q x) / 2) := by
  rw [primitive_active_factor, midpoint_active_rational,
    ← static_active_axis q S x y, static_active_rational]
  ring

private theorem midpoint_cast (N : ℕ) (j : Fin N) :
    (Clock.rationalMidpoint N j : ℝ) = Clock.midpoint N j := by
  simp only [Clock.rationalMidpoint, Clock.midpoint, Rat.cast_div, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]

/-- Exact connection to the actual static clock on raw physical LSB bits. -/
theorem static_activeTime (q : ℕ) (S : ℚ) (x y : Reg q) :
    (activeTime (staticPulses q S) x y : ℝ) =
      Clock.staticTime (2 ^ q) (S : ℝ) (Clock.clockLabel q x) := by
  rw [static_active_rational]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
    Clock.rationalSymmetricMidpoint_cast, Clock.staticTime]

/-- Exact connection to the actual two-clock midpoint primitive. -/
theorem primitive_activeTime (q : ℕ) (S : ℚ) (x y : Reg q) :
    (activeTime (primitivePulses q S) x y : ℝ) =
      Clock.primitiveTime (2 ^ q) (S : ℝ) (Clock.clockLabel q x, Clock.clockLabel q y) := by
  rw [primitive_active_rational]
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, midpoint_cast,
    Clock.rationalSymmetricMidpoint_cast, Clock.primitiveTime, Clock.staticTime]

theorem shifted_activeTime (q : ℕ) (S T : ℚ) (x y : Reg q) :
    (activeTime (shiftedPulses q S T) x y : ℝ) = (T : ℝ) +
      Clock.primitiveTime (2 ^ q) (S : ℝ) (Clock.clockLabel q x, Clock.clockLabel q y) := by
  change ((T + activeTime (primitivePulses q S) x y : ℚ) : ℝ) = _
  rw [Rat.cast_add, primitive_activeTime]

private theorem sum_pow_two (q : ℕ) :
    (∑ i : Fin q, (2 : ℚ) ^ i.val) = denominator q - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [denominator, show (2 : ℚ) - 1 = 1 by norm_num, mul_one] using
    geom_sum_mul (2 : ℚ) q

private def staticMagnitude (q : ℕ) : Option (Fin q) → ℚ
  | none => 1 - 1 / denominator q
  | some i => 2 * (2 : ℚ) ^ i.val / denominator q

private theorem abs_staticCoefficient (q : ℕ) (S : ℚ) (a : Option (Fin q)) :
    |staticCoefficient q S a| = |S| * staticMagnitude q a := by
  cases a with
  | none =>
    have hi : 1 / denominator q ≤ (1 : ℚ) := (div_le_one (denominator_pos q)).mpr (denominator_one_le q)
    rw [staticCoefficient, staticMagnitude, abs_mul, abs_of_nonpos (sub_nonpos.mpr hi)]
    ring
  | some i =>
    have hd := denominator_pos q
    have hc : 0 ≤ 2 * (2 : ℚ) ^ i.val / denominator q := by positivity
    rw [staticCoefficient, staticMagnitude, abs_mul, abs_of_nonneg hc]

private theorem staticMagnitude_sum (q : ℕ) :
    ((axes q).map (staticMagnitude q)).sum = 3 * (1 - 1 / denominator q) := by
  rw [axes_sum]
  simp only [staticMagnitude]
  have ht (i : Fin q) : 2 * (2 : ℚ) ^ i.val / denominator q =
      (2 / denominator q) * (2 : ℚ) ^ i.val := by ring
  simp_rw [ht]
  rw [← Finset.mul_sum, sum_pow_two]
  field_simp [(denominator_pos q).ne']
  ring

theorem static_absoluteTime (q : ℕ) (S : ℚ) :
    absoluteTime (staticPulses q S) = 3 * |S| * (1 - 1 / denominator q) := by
  simp only [absoluteTime, staticPulses, List.map_map, Function.comp_def, staticTerm]
  simp_rw [abs_staticCoefficient]
  rw [List.sum_map_mul_left, staticMagnitude_sum]
  ring

private theorem midpointCoefficient_nonneg (q : ℕ) (a : Option (Fin q)) :
    0 ≤ midpointCoefficient q a := by
  cases a <;> dsimp [midpointCoefficient, denominator] <;> positivity

private theorem abs_midpointCoefficient (q : ℕ) (a : Option (Fin q)) :
    |midpointCoefficient q a| = midpointCoefficient q a := abs_of_nonneg (midpointCoefficient_nonneg q a)

private theorem midpointCoefficient_sum (q : ℕ) :
    ((axes q).map (midpointCoefficient q)).sum = 1 - 1 / (2 * denominator q) := by
  rw [axes_sum]
  simp only [midpointCoefficient]
  have ht (i : Fin q) : (2 : ℚ) ^ i.val / denominator q =
      (1 / denominator q) * (2 : ℚ) ^ i.val := by ring
  simp_rw [ht]
  rw [← Finset.mul_sum, sum_pow_two]
  field_simp [(denominator_pos q).ne']
  ring

theorem primitive_absoluteTime (q : ℕ) (S : ℚ) :
    absoluteTime (primitivePulses q S) =
      3 * |S| * (1 - 1 / denominator q) * (1 - 1 / (2 * denominator q)) := by
  have hf : absoluteTime (primitivePulses q S) =
      ((axes q).map (fun a => |staticCoefficient q S a|)).sum *
        ((axes q).map (fun b => |midpointCoefficient q b|)).sum := by
    simp only [absoluteTime, primitivePulses, List.map_flatMap, List.map_map,
      Function.comp_def, primitiveTerm, abs_mul]
    exact sum_product_map _ _ _ _
  rw [hf]
  have hs : ((axes q).map (fun a => |staticCoefficient q S a|)).sum =
      3 * |S| * (1 - 1 / denominator q) := by
    simpa only [absoluteTime, staticPulses, List.map_map, Function.comp_def, staticTerm] using
      static_absoluteTime q S
  rw [hs]
  simp_rw [abs_midpointCoefficient]
  rw [midpointCoefficient_sum]

theorem absoluteTime_nonneg {q : ℕ} (ps : List (Pulse q)) : 0 ≤ absoluteTime ps := by
  unfold absoluteTime
  exact List.sum_nonneg (fun z hz => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _)

theorem static_absoluteTime_le (q : ℕ) (S : ℚ) : absoluteTime (staticPulses q S) ≤ 3 * |S| := by
  rw [static_absoluteTime]
  have hd := denominator_pos q
  have hi : 0 ≤ 1 / denominator q := by positivity
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ 3 * |S| by positivity) hi]

theorem primitive_absoluteTime_le (q : ℕ) (S : ℚ) :
    absoluteTime (primitivePulses q S) ≤ 3 * |S| := by
  rw [primitive_absoluteTime, ← static_absoluteTime]
  have hi : 0 ≤ 1 / (2 * denominator q) := by
    have hd := denominator_pos q
    positivity
  exact (mul_le_of_le_one_right (absoluteTime_nonneg _)
    (show 1 - 1 / (2 * denominator q) ≤ (1 : ℚ) by linarith)).trans (static_absoluteTime_le q S)

theorem shifted_absoluteTime_le (q : ℕ) (S T : ℚ) :
    absoluteTime (shiftedPulses q S T) ≤ |T| + 3 * |S| := by
  change |T| + absoluteTime (primitivePulses q S) ≤ _
  exact add_le_add le_rfl (primitive_absoluteTime_le q S)

/-- Zero-width descriptors remain present, and their exact times are zero. -/
theorem staticPulses_zero_width (S : ℚ) : staticPulses 0 S = [⟨.constant, 0⟩] := by
  simp [staticPulses, axes, staticTerm, staticCoefficient, denominator, Control.ofAxes]

theorem primitivePulses_zero_width (S : ℚ) : primitivePulses 0 S = [⟨.constant, 0⟩] := by
  simp [primitivePulses, axes, primitiveTerm, staticCoefficient, midpointCoefficient,
    denominator, Control.ofAxes]

theorem staticCoefficient_zero_scale (q : ℕ) (a : Option (Fin q)) :
    staticCoefficient q 0 a = 0 := by cases a <;> simp [staticCoefficient]

theorem static_zero_scale_time (q : ℕ) (p : Pulse q) (hp : p ∈ staticPulses q 0) : p.time = 0 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  exact staticCoefficient_zero_scale q a

theorem primitive_zero_scale_time (q : ℕ) (p : Pulse q) (hp : p ∈ primitivePulses q 0) : p.time = 0 := by
  obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  change staticCoefficient q 0 a * midpointCoefficient q b = 0
  rw [staticCoefficient_zero_scale, zero_mul]

end QuantumAlgorithmResearch.DenseHistory.DyadicClockPulses
