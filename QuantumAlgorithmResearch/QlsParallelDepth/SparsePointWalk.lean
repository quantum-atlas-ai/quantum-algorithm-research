module

public import QuantumAlgorithmResearch.QlsParallelDepth.ScheduledFilter
import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp

/-!

The shared keys of row and column preparations for dyadic sparse point access.
A threshold is implemented by counting the ticks that pass it. The addressed
XOR operations admit a clean compute/uncompute word for the scans.
-/

@[expose] public section

open Matrix

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SparsePointWalk

/-- Bitwise XOR into the addressed answer register, including its inverse. -/
def pointXor {Address : Type} {w : ℕ} (table : Address → BitVec w)
    (address : Address) (answer : BitVec w) : BitVec w :=
  answer ^^^ table address

/-- A point query clears a previously computed answer on the same address. -/
theorem pointXor_involutive {Address : Type} {w : ℕ} (table : Address → BitVec w)
    (address : Address) (answer : BitVec w) :
    pointXor table address (pointXor table address answer) = answer := by
  simp [pointXor, BitVec.xor_assoc]

/-- A single oracle instruction names its actual source address and answer register. -/
structure Request (Address : Type) (Register : Type) where
  address : Address
  target : Register

/-- The word evaluates one point XOR per instruction. -/
def runRequests {Address Register : Type} [DecidableEq Register] {w : ℕ}
    (table : Address → BitVec w) (word : List (Request Address Register))
    (scratch : Register → BitVec w) : Register → BitVec w :=
  word.foldl (fun state q => Function.update state q.target
    (pointXor table q.address (state q.target))) scratch

/-- Reversing a query word uncomputes every addressed answer, even for reused registers. -/
theorem runRequests_reverse {Address Register : Type} [DecidableEq Register] {w : ℕ}
    (table : Address → BitVec w) (word : List (Request Address Register))
    (scratch : Register → BitVec w) :
    runRequests table word.reverse (runRequests table word scratch) = scratch := by
  induction word generalizing scratch with
  | nil => rfl
  | cons q qs ih =>
    rw [List.reverse_cons]
    simp only [runRequests, List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [show (List.foldl (fun state (r : Request Address Register) =>
      Function.update state r.target (pointXor table r.address (state r.target)))
      (List.foldl (fun state r => Function.update state r.target
        (pointXor table r.address (state r.target)))
        (Function.update scratch q.target (pointXor table q.address (scratch q.target))) qs)
      qs.reverse) = _ from ih _]
    simp [pointXor_involutive]

/-- One lookup into a distinct answer register for each finite location. -/
def scan {Address : Type} {s : ℕ} (address : Fin s → Address) :
    List (Request Address (Fin s)) :=
  List.ofFn (fun j => ⟨address j, j⟩)

/-- The query cost of computing and uncomputing a scan comes from the executed word. -/
theorem scan_roundtrip_count {Address : Type} {s : ℕ} (address : Fin s → Address) :
    (scan address ++ (scan address).reverse).length = 2 * s := by
  simp [scan, Nat.two_mul]

variable {I : Type}

/-- A location table with row and column access, and the exact dyadic channel
code obtained by querying the value table. Decoders specify the digital format. -/
structure PointAccess (I : Type) (s T aw vw : ℕ) where
  encode : I → BitVec aw
  row : I × Fin s → BitVec aw
  col : I × Fin s → BitVec aw
  value : I × I → BitVec vw
  threshold : BitVec vw → Fin 4 → Fin (T + 1)

/-- Read all slots and check whether the address occurs. -/
def listed {s aw : ℕ} (table : I × Fin s → BitVec aw) (encode : I → BitVec aw)
    (a b : I) : Bool :=
  (List.ofFn (fun slot => pointXor table (a, slot) 0)).contains (encode b)

/-- A matched row/column address uses the common key exactly once, including
when a table repeats a padding location. -/
def PointAccess.matched {s T aw vw : ℕ} (D : PointAccess I s T aw vw) (i j : I) : Bool :=
  listed D.row D.encode i j && listed D.col D.encode j i

/-- The threshold register is read from the actual value oracle. -/
def PointAccess.thresholdRead {s T aw vw : ℕ} (D : PointAccess I s T aw vw) (i j : I) (c : Fin 4) :
    Fin (T + 1) :=
  D.threshold (pointXor D.value (i, j) 0) c

/-- Phases used for the positive and negative real and imaginary channels. -/
def channelPhase (c : Fin 4) : ℂ :=
  if c.val = 0 then 1 else if c.val = 1 then -1 else if c.val = 2 then Complex.I else -Complex.I

/-- The common-key overlap after normalization. Private row and column keys
are disjoint. Each passed comparison contributes the phase of its channel. -/
noncomputable def sharedOverlap {s T aw vw : ℕ} (D : PointAccess I s T aw vw) :
    Matrix I I ℂ :=
  Matrix.of fun i j =>
    (∑ c : Fin 4, ∑ t : Fin T,
      if D.matched i j = true ∧ t.val < (D.thresholdRead i j c).val
      then channelPhase c else 0) / ((4 : ℂ) * s * T)

/-- Digital reconstruction in the common compression. Every nonzero entry
is promised to occur in both the row and the column location tables. -/
noncomputable def decodedMatrix {s T aw vw : ℕ} (D : PointAccess I s T aw vw) :
    Matrix I I ℂ :=
  Matrix.of fun i j => (∑ c : Fin 4, ((D.thresholdRead i j c).val : ℂ) * channelPhase c) / T

/-- Exactly the threshold number of ticks contributes its channel phase. -/
private theorem sumTicks {T : ℕ} (threshold : Fin (T + 1)) (z : ℂ) :
    (∑ t : Fin T, if t.val < threshold.val then z else 0) = (threshold.val : ℂ) * z := by
  let e : Fin threshold.val ↪ Fin T :=
    ⟨fun t => t.castLE (by omega : threshold.val ≤ T),
      fun _ _ h => Fin.ext (congrArg (fun t : Fin T => t.val) h)⟩
  have he : (Finset.univ : Finset (Fin threshold.val)).map e =
      Finset.univ.filter (fun t : Fin T => t.val < threshold.val) := by
    ext t
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.isLt
    · intro ht
      exact ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
  rw [← Finset.sum_filter, ← he, Finset.sum_map]
  simp

/-- Running the threshold comparisons on shared keys implements the normalized
sparse point table, with the same constant for all legal matrices. -/
theorem sharedOverlap_eq {s T aw vw : ℕ} (D : PointAccess I s T aw vw)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) :
    sharedOverlap D = ((4 : ℂ) * s)⁻¹ • decodedMatrix D := by
  ext i j
  simp only [sharedOverlap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : D.matched i j = true
  · simp only [h, true_and, sumTicks, decodedMatrix, Matrix.of_apply, div_eq_mul_inv, mul_inv]
    ring
  · have hz : decodedMatrix D i j = 0 := by by_contra hn; exact h (hcover i j hn)
    simp [h, hz]



/-- The common part of a row state before the uniform-slot factor.
Repeated padded addresses have a single shared key. -/
noncomputable def leftShared [DecidableEq I] {s T aw vw : ℕ} (D : PointAccess I s T aw vw) :
    Matrix (I × I × Fin 4 × Fin T) I ℂ :=
  Matrix.of fun key i =>
    if key.1 = i ∧ listed D.row D.encode i key.2.1 = true then 1 else 0

/-- The common part of a column state before the uniform-slot factor.
An accepted tick is assigned its exact quadrature phase. -/
noncomputable def rightShared [DecidableEq I] {s T aw vw : ℕ} (D : PointAccess I s T aw vw) :
    Matrix (I × I × Fin 4 × Fin T) I ℂ :=
  Matrix.of fun key j =>
    if key.2.1 = j ∧ listed D.col D.encode j key.1 = true ∧
      key.2.2.2.val < (D.thresholdRead key.1 j key.2.2.1).val
    then channelPhase key.2.2.1 else 0

/-- The matrix product of the common preparation amplitudes is the exact
shared-key overlap. Failure keys can be kept in different sectors. -/
theorem commonFrames_overlap [Fintype I] [DecidableEq I] {s T aw vw : ℕ}
    (D : PointAccess I s T aw vw) :
    (((4 : ℂ) * s * T)⁻¹) • ((leftShared D)ᴴ * rightShared D) = sharedOverlap D := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, leftShared, rightShared, Matrix.of_apply, sharedOverlap, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · simp only [true_and, PointAccess.matched, Bool.and_eq_true]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases hr : listed D.row D.encode i j = true <;>
        by_cases hc : listed D.col D.encode j i = true <;>
        simp [hr, hc]
    · intro b hb
      simp [hb]
  · intro a ha
    simp [ha]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Controlled relative preparation with a flip of the control bit. -/
noncomputable def hermitianDilation (F : Matrix W W ℂ) : Matrix (W ⊕ W) (W ⊕ W) ℂ :=
  Matrix.fromBlocks 0 F Fᴴ 0

/-- The relative preparation becomes a Hermitian involution. -/
theorem dilation_involution (F : Matrix W W ℂ)
    (hf : Fᴴ * F = 1) (hf' : F * Fᴴ = 1) :
    (hermitianDilation F)ᴴ = hermitianDilation F ∧
      hermitianDilation F * hermitianDilation F = 1 := by
  constructor
  · simp [hermitianDilation, Matrix.fromBlocks_conjTranspose]
  · simp [hermitianDilation, Matrix.fromBlocks_multiply, hf, hf', Matrix.fromBlocks_one]

/-- The signal embedding uses the plus state of the control. -/
noncomputable def plusSignal (S : Matrix W I ℂ) : Matrix (W ⊕ W) I ℂ :=
  Complex.ofReal (Real.sqrt 2)⁻¹ • Matrix.fromRows S S

omit [DecidableEq W] in
/-- The plus signal compression is the Hermitian part of the original compression. -/
theorem plus_compression (F : Matrix W W ℂ) (S : Matrix W I ℂ) :
    (plusSignal S)ᴴ * hermitianDilation F * plusSignal S =
      (1 / 2 : ℂ) • ((Sᴴ * F * S) + (Sᴴ * F * S)ᴴ) := by
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    have hs' : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← pow_two, hs2, one_div]
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal hs'
  unfold plusSignal hermitianDilation
  have hreal : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [Matrix.conjTranspose_smul, hreal, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hs]
  congr 1
  simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_zero, zero_add, add_zero, Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc Sᴴ Fᴴ S, add_comm]


/-- The shifted walk built from the plus signal projector and the controlled
relative preparation. The minus sign moves the kernel phase to one. -/
noncomputable def shiftedPointWalk [Fintype I] (F : Matrix W W ℂ) (S : Matrix W I ℂ) :
    Matrix (W ⊕ W) (W ⊕ W) ℂ :=
  -(((2 : ℂ) • (plusSignal S * (plusSignal S)ᴴ) - 1) * hermitianDilation F) ^ 2

omit [DecidableEq W] in
/-- A relative PREP implementation whose prepared columns realize the digital
overlap compresses the controlled involution to the normalized Hermitian input. -/
theorem pointDilation_compression {s T aw vw : ℕ} (D : PointAccess I s T aw vw)
    (F : Matrix W W ℂ) (S : Matrix W I ℂ)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hF : Sᴴ * F * S = sharedOverlap D) (hH : (decodedMatrix D)ᴴ = decodedMatrix D) :
    (plusSignal S)ᴴ * hermitianDilation F * plusSignal S =
      ((4 : ℂ) * s)⁻¹ • decodedMatrix D := by
  rw [plus_compression, hF, sharedOverlap_eq D hcover, Matrix.conjTranspose_smul, hH]
  have hreal : star (((4 : ℂ) * s)⁻¹) = (((4 : ℂ) * s)⁻¹) := by simp
  rw [hreal, ← add_smul, smul_smul]
  congr 1
  ring

end QuantumAlgorithmResearch.QlsParallelDepth.SparsePointWalk
