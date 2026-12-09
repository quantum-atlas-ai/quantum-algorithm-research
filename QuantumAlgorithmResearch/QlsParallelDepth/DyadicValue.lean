module

public import QuantumAlgorithmResearch.QlsParallelDepth.VariableThreshold
public import QuantumAlgorithmResearch.QlsParallelDepth.PointRouting

/-!

A literal binary value interface for complex dyadic sparse input. Each
component has a sign bit and a magnitude, including the endpoint one.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.DyadicValue

open SparsePointWalk

/-- Each component has one sign bit and β+1 magnitude bits. -/
def width (β : ℕ) : ℕ := 2 * (β + 2)

def offset (β : ℕ) (imag : Bool) : ℕ := if imag then β + 2 else 0

def magnitude {β : ℕ} (v : BitVec (width β)) (imag : Bool) : BitVec (β + 1) :=
  BitVec.extractLsb' (offset β imag) (β + 1) v

def sign {β : ℕ} (v : BitVec (width β)) (imag : Bool) : Bool :=
  v.getLsbD (offset β imag + (β + 1))

/-- The two low channel bits select sign and component respectively. -/
def imagChannel (c : Fin 4) : Bool := decide (2 ≤ c.val)

def negativeChannel (c : Fin 4) : Bool := decide (c.val % 2 = 1)

/-- Project out the positive magnitude in the selected signed
channel. Larger unused encodings saturate at the endpoint. -/
def threshold {β : ℕ} (v : BitVec (width β)) (c : Fin 4) : Fin (2 ^ β + 1) :=
  let imag := imagChannel c
  if sign v imag = negativeChannel c then
    ⟨min (2 ^ β) (magnitude v imag).toNat, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  else 0

theorem threshold_zero (β : ℕ) (c : Fin 4) : threshold (0 : BitVec (width β)) c = 0 := by
  apply Fin.ext
  simp [threshold, magnitude]

/-- The exact complex entry represented by the returned bits. -/
def component {β : ℕ} (v : BitVec (width β)) (imag : Bool) : ℂ :=
  let a : ℂ := (min (2 ^ β) (magnitude v imag).toNat : ℕ)
  if sign v imag then -a else a

noncomputable def entry {β : ℕ} (v : BitVec (width β)) : ℂ :=
  (component v false + Complex.I * component v true) / ((2 ^ β : ℕ) : ℂ)

theorem entry_eq_channels {β : ℕ} (v : BitVec (width β)) :
    entry v =
      (∑ c : Fin 4, ((threshold v c).val : ℂ) * channelPhase c) / ((2 ^ β : ℕ) : ℂ) := by
  unfold entry
  congr 1
  rw [Fin.sum_univ_four]
  cases hre : sign v false <;> cases him : sign v true <;>
    simp [component, threshold, imagChannel, negativeChannel, channelPhase, hre, him] <;> ring

/-- Wire-level acceptance uses the raw untruncated comparison. The
tick range makes the saturation in the mathematical decoder unnecessary. -/
def accepts {β : ℕ} (v : BitVec (width β)) (c : Fin 4) (tick : Fin (2 ^ β)) : Bool :=
  (sign v (imagChannel c) == negativeChannel c) &&
    decide (tick.val < (magnitude v (imagChannel c)).toNat)

theorem accepts_eq {β : ℕ} (v : BitVec (width β)) (c : Fin 4) (tick : Fin (2 ^ β)) :
    accepts v c tick = decide (tick.val < (threshold v c).val) := by
  by_cases h : sign v (imagChannel c) = negativeChannel c
  · simp [accepts, threshold, h, lt_min_iff, tick.isLt]
  · simp [accepts, threshold, h]

/-- The comparison of the actual magnitude bits computes the data
part of acceptance. The sign predicate is a separate Boolean wire. -/
theorem compare_on_value {β : ℕ} (v : BitVec (width β)) (c : Fin 4) (tick : Fin (2 ^ β))
    (out : Bool) :
    let x := BitVec.ofNat (β + 1) tick.val
    let y := magnitude v (imagChannel c)
    FixedGates.run (VariableThreshold.word (β + 1)) (Ket (VariableThreshold.basis x y 0 out)) =
      Ket (VariableThreshold.basis x y 0
        (out ^^ decide (tick.val < (magnitude v (imagChannel c)).toNat))) := by
  have h : tick.val < 2 ^ (β + 1) := by
    rw [pow_succ]
    have hp := Nat.two_pow_pos β
    omega
  dsimp only
  rw [VariableThreshold.word_correct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The original three tables, with no user-supplied decoding function. -/
structure Tables (aw slots β : ℕ) where
  row : BitVec aw × Fin (2 ^ slots) → BitVec aw
  col : BitVec aw × Fin (2 ^ slots) → BitVec aw
  value : BitVec aw × BitVec aw → BitVec (width β)

def Tables.access {aw slots β : ℕ} (D : Tables aw slots β) :
    PointRouting.Access aw (2 ^ slots) (2 ^ β) (width β) :=
  ⟨id, D.row, D.col, D.value, threshold⟩

/-- The sparse spectral analysis sees precisely the complex number
encoded by each original point reply. -/
theorem decoded_eq {aw slots β : ℕ} (D : Tables aw slots β) (i j : BitVec aw) :
    decodedMatrix D.access i j = entry (D.value (i, j)) := by
  have h : pointXor D.value (i, j) 0 = D.value (i, j) := BitVec.zero_xor
  simp only [decodedMatrix, Matrix.of_apply, PointAccess.thresholdRead, Tables.access, h,
    entry_eq_channels]

end QuantumAlgorithmResearch.QlsParallelDepth.DyadicValue
