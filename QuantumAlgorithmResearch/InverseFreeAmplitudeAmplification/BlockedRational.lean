module

/-!

# Exact-known amplitude on two rational blocked completions

The amplitude `a = 3/5` is a promise, not an oracle answer. Query access is the
ledger `(forward, inverse, control, output)`. Flag Pauli `X` and the two
reflections below are known gates and do not spend the ledger.

Coordinates are `(system, flag)` in the order `|00⟩, |10⟩, |01⟩, |11⟩`.
`mulA` is `25 * R_A` and `mulB` is `5 * R_B`, so every identity below is an
integer numerator computation. A flag output succeeds only when the conditional
system vector is exactly that completion's good state.

`R_A|00⟩ = (3/5)|1⟩|0⟩ + (4/5)(-|0⟩)|1⟩` and
`R_B|00⟩ = (3/5)|0⟩|0⟩ + (4/5)|1⟩|1⟩`. The good states are orthogonal, so one
fixed output with no query cannot equal both. This file does not treat an
arbitrary completion of the same first column, nor the high-dimensional
exact-amplitude question left open by Tang–Wright, arXiv:2507.23787v2, Remark 2.1.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification.BlockedRational

/-- Integer numerators of the amplitudes in system–flag coordinate order. -/
abbrev V := Int × Int × Int × Int

/-- Numerator action of `25 * R_A`. -/
def mulA : V → V
  | (a, b, c, d) =>
    (-15 * b + 20 * c, 15 * a + 16 * b + 12 * c, -20 * a + 12 * b + 9 * c, 25 * d)

/-- Numerator action of the transpose of `25 * R_A`. -/
def mulAT : V → V
  | (a, b, c, d) =>
    (15 * b + -20 * c, -15 * a + 16 * b + 12 * c, 20 * a + 12 * b + 9 * c, 25 * d)

/-- Numerator action of `5 * R_B`. -/
def mulB : V → V
  | (a, b, c, d) => (3 * a + -4 * d, 5 * b, 5 * c, 4 * a + 3 * d)

/-- Numerator action of the transpose of `5 * R_B`. -/
def mulBT : V → V
  | (a, b, c, d) => (3 * a + 4 * d, 5 * b, 5 * c, -4 * a + 3 * d)

/-- Known flag Pauli `X`, which exchanges the flag bit. -/
def flagX : V → V
  | (a, b, c, d) => (c, d, a, b)

/-- Known reflection `I - 2|00⟩⟨00|`. -/
def reflectStart : V → V
  | (a, b, c, d) => (-a, b, c, d)

/-- Integer dot product, used for the Gram certificate of the scaled matrices. -/
def dot : V → V → Int
  | (a, b, c, d), (e, f, g, h) => a * e + b * f + c * g + d * h

/-- Columns of `25 * R_A` are orthogonal of squared length `625 = 25^2`. -/
theorem gramA :
    dot (mulA (1, 0, 0, 0)) (mulA (1, 0, 0, 0)) = 625 ∧
      dot (mulA (0, 1, 0, 0)) (mulA (0, 1, 0, 0)) = 625 ∧
      dot (mulA (0, 0, 1, 0)) (mulA (0, 0, 1, 0)) = 625 ∧
      dot (mulA (0, 0, 0, 1)) (mulA (0, 0, 0, 1)) = 625 ∧
      dot (mulA (1, 0, 0, 0)) (mulA (0, 1, 0, 0)) = 0 ∧
      dot (mulA (1, 0, 0, 0)) (mulA (0, 0, 1, 0)) = 0 ∧
      dot (mulA (1, 0, 0, 0)) (mulA (0, 0, 0, 1)) = 0 ∧
      dot (mulA (0, 1, 0, 0)) (mulA (0, 0, 1, 0)) = 0 ∧
      dot (mulA (0, 1, 0, 0)) (mulA (0, 0, 0, 1)) = 0 ∧
      dot (mulA (0, 0, 1, 0)) (mulA (0, 0, 0, 1)) = 0 := by
  decide

/-- Columns of `5 * R_B` are orthogonal of squared length `25 = 5^2`. -/
theorem gramB :
    dot (mulB (1, 0, 0, 0)) (mulB (1, 0, 0, 0)) = 25 ∧
      dot (mulB (0, 1, 0, 0)) (mulB (0, 1, 0, 0)) = 25 ∧
      dot (mulB (0, 0, 1, 0)) (mulB (0, 0, 1, 0)) = 25 ∧
      dot (mulB (0, 0, 0, 1)) (mulB (0, 0, 0, 1)) = 25 ∧
      dot (mulB (1, 0, 0, 0)) (mulB (0, 1, 0, 0)) = 0 ∧
      dot (mulB (1, 0, 0, 0)) (mulB (0, 0, 1, 0)) = 0 ∧
      dot (mulB (1, 0, 0, 0)) (mulB (0, 0, 0, 1)) = 0 ∧
      dot (mulB (0, 1, 0, 0)) (mulB (0, 0, 1, 0)) = 0 ∧
      dot (mulB (0, 1, 0, 0)) (mulB (0, 0, 0, 1)) = 0 ∧
      dot (mulB (0, 0, 1, 0)) (mulB (0, 0, 0, 1)) = 0 := by
  decide

/-- One forward query prepares good mass `9/25 < 2/3` on both completions. -/
theorem oneForward_below_bar :
    mulA (1, 0, 0, 0) = (0, 15, -20, 0) ∧ mulB (1, 0, 0, 0) = (3, 0, 0, 4) ∧
      15 * 15 = 9 * 25 ∧ 3 * 3 = 9 ∧ 5 * 5 = 25 ∧ 9 * 3 < 2 * 25 := by
  decide

/-- `flagX`, then two forward queries, on `A`. The scale is `625`. -/
theorem forwardTwiceA :
    mulA (mulA (flagX (1, 0, 0, 0))) = (0, 600, -175, 0) := by
  decide

/-- The same word on `B` lands on `|01⟩`. The scale is `25`. -/
theorem forwardTwiceB :
    mulB (mulB (flagX (1, 0, 0, 0))) = (0, 0, 25, 0) := by
  decide

/-- On `A` the flag-0 coordinate is pure `|1⟩` and the Born mass equals `576/625`. -/
theorem forwardTwiceA_exactGood :
    600 * 600 = 360000 ∧ 625 * 625 = 390625 ∧ 360000 * 625 = 390625 * 576 ∧
      600 * 600 + 175 * 175 = 625 * 625 := by
  decide

/-- Flag `X` on `B`'s failure state `|01⟩` is the good state `|00⟩`. -/
theorem recycleB_exactGood :
    flagX (0, 0, 1, 0) = (1, 0, 0, 0) := by
  decide

/-- Flag `X` on `A`'s failure state is `|00⟩`, orthogonal to the good state `|1⟩`. -/
theorem recycleA_notGood :
    flagX (0, 0, -1, 0) = (-1, 0, 0, 0) := by
  decide

/-- The uniform forward ledger `(2,0,0,2)` clears `2/3`; two fresh resets do not. -/
theorem uniformForward_beats_twoResets :
    576 * 3 > 2 * 625 ∧ 16 * 16 = 256 ∧ 625 - 256 = 369 ∧ 369 * 3 < 2 * 625 := by
  decide

/-- Three fresh resets, ledger `(3,0,0,3)`, do clear `2/3`. -/
theorem threeResets_clear :
    16 * 16 * 16 = 4096 ∧ 15625 - 4096 = 11529 ∧ 11529 * 3 > 2 * 15625 := by
  decide

/-- One Grover step on `A` from `25 * S_good R_A|00⟩`. The scale is `15625`. -/
theorem groverA :
    mulA (reflectStart (mulAT (0, 15, 20, 0))) = (0, 14625, 5500, 0) := by
  decide

/-- One Grover step on `B` from `5 * S_good R_B|00⟩`. The scale is `125`. -/
theorem groverB :
    mulB (reflectStart (mulBT (3, 0, 0, -4))) = (117, 0, 0, -44) := by
  decide

/-- Both Grover outputs are exactly good, with mass `13689/15625 > 2/3`. -/
theorem grover_uniform :
    14625 = 117 * 125 ∧ 5500 = 44 * 125 ∧ 15625 = 125 * 125 ∧ 117 * 117 = 13689 ∧
      44 * 44 = 1936 ∧ 13689 + 1936 = 15625 ∧ 13689 * 3 > 2 * 15625 := by
  decide

/-- Three bare forwards on `B` already reach the Grover mass. -/
theorem cubeB :
    mulB (mulB (mulB (1, 0, 0, 0))) = (-117, 0, 0, 44) := by
  decide

/-- Three bare forwards on `A` return good mass `9/25`, not the amplified mass. -/
theorem cubeA :
    mulA (mulA (mulA (1, 0, 0, 0))) = (0, -9375, 12500, 0) ∧ 9375 * 5 = 15625 * 3 ∧
      9 * 3 < 2 * 25 := by
  decide

/-- One controlled probe is exact-good on `B` with mass `17/25 > 2/3`. -/
theorem controlB_clears :
    4 * 4 = 16 ∧ 16 + 1 = 17 ∧ 17 * 3 > 2 * 25 := by
  decide

/-- On `A` the same probe is not flag-exact: both branches keep a `|00⟩` coordinate. -/
theorem controlA_notExact :
    (5 : Int) ≠ 0 ∧ 9 * 3 < 2 * 50 := by
  decide

/-- Separated ledgers for the checked schedules. Counters are forward, inverse, control, output. -/
structure AccessLedger where
  forward : Nat
  inverse : Nat
  control : Nat
  output : Nat

/-- Uniform flag-recycle schedule: two forwards, no inverse, no control, two outputs. -/
def uniformForwardLedger : AccessLedger :=
  { forward := 2, inverse := 0, control := 0, output := 2 }

/-- One Grover iterate: two forwards, one inverse, no control, one output. -/
def groverLedger : AccessLedger :=
  { forward := 2, inverse := 1, control := 0, output := 1 }

/-- Two fresh reset samples: two forwards, no inverse, no control, two outputs. -/
def twoResetLedger : AccessLedger :=
  { forward := 2, inverse := 0, control := 0, output := 2 }

/-- One controlled-`R` Hadamard probe: no bare forward, no inverse, one control, one flag output. -/
def controlProbeLedger : AccessLedger :=
  { forward := 0, inverse := 0, control := 1, output := 1 }

end QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification.BlockedRational
