module

public import QuantumAlgorithmResearch.QlsParallelDepth.ChargedOracle
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointSparse
public import QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

/-!

The sparse hard matrix's two position slots and signed value replies use
one planned forward or inverse permutation address and a compute-copy-
uncompute word. The address plan is independent of the permutations.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointOracle

open EndpointHistory EndpointSparse

/-- An original matrix basis label retains the sector, clock, and address. -/
abbrev Index (T aw : ℕ) := (Fin T × BitVec aw) ⊕ (Fin T × BitVec aw)

/-- Zero-based form of the signed index of the bidirectional permutation
oracle. The direction bit is true for a forward call. -/
abbrev Key (q aw : ℕ) := Fin q × Bool × BitVec aw

/-- The three possible exact point values of the sparse hard matrix. -/
inductive Entry
  | vacant
  | paired
  | history
  deriving DecidableEq

/-- The exact real matrix value represented by each entry kind. -/
noncomputable def entryValue (ρ : ℝ) : Entry → ℂ
  | .vacant => 0
  | .paired => 1 / 2
  | .history => -(ρ : ℂ) / 2

/-- The value numerator uses the same known dyadic denominator for
diagonal and history replies. -/
def entryNumerator (bits : ℕ) : Entry → ℤ
  | .vacant => 0
  | .paired => 2 ^ bits
  | .history => -(2 ^ bits - 1)

/-- Two's-complement numerator with enough bits for every exact entry. -/
def entryCode (bits : ℕ) (kind : Entry) : BitVec (bits + 2) :=
  BitVec.ofInt (bits + 2) (entryNumerator bits kind)

/-- The numeric point reply is exact at the promised damping
(ρ=1-2^{-bits}), with no rounding or index-dependent codebook. -/
theorem entryCode_correct (bits : ℕ) (kind : Entry) :
    Complex.ofReal (((entryCode bits kind).toInt : ℝ) / 2 ^ (bits + 1)) =
      entryValue (1 - ((2 : ℝ) ^ bits)⁻¹) kind := by
  have hbit : (0 : ℤ) < 2 ^ bits := by positivity
  have h : (entryCode bits kind).toInt = entryNumerator bits kind := by
    unfold entryCode
    apply BitVec.toInt_ofInt_eq_self (by omega)
    all_goals
      rw [show bits + 2 - 1 = bits + 1 by omega, pow_succ]
      cases kind <;> dsimp only [entryNumerator] <;> omega
  rw [h]
  cases kind <;> simp only [entryNumerator, entryValue, Int.cast_zero, zero_div, Complex.ofReal_zero,
    Int.cast_neg, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_inv, pow_succ] <;> push_cast <;> field_simp

/-- The actual oracle table depends only on the signed layer and address
already loaded in the query registers. -/
def permutations {q aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) : Key q aw → BitVec aw
  | (k, forward, x) => if forward then π k x else (π k).symm x

/-- The paired coordinate is known without asking a permutation. -/
def paired {T aw : ℕ} : Index T aw → Index T aw
  | .inl i => .inr i
  | .inr i => .inl i

/-- A slot either has a known answer or completes its clock/sector
coordinates with the reply to one bidirectional query. -/
inductive PositionPlan (q T aw : ℕ)
  | known : Index T aw → PositionPlan q T aw
  | fetch : Bool → Fin T → Key q aw → PositionPlan q T aw

/-- The two-slot position plan mentions only the clock, input address
and branch indices. The identity tail never depends on an unknown reply. -/
def positionPlan {q T aw : ℕ} : Index T aw → Fin 2 → PositionPlan q T aw
  | .inl (k, x), slot =>
    if h : slot = 1 ∧ 0 < k.val then
      let j : Fin T := ⟨k.val - 1, by have := k.isLt; omega⟩
      if hq : j.val < q then .fetch false j (⟨j.val, hq⟩, false, x)
      else .known (.inr (j, x))
    else .known (.inr (k, x))
  | .inr (k, x), slot =>
    if h : slot = 1 ∧ k.val + 1 < T then
      let j : Fin T := ⟨k.val + 1, h.2⟩
      if hq : k.val < q then .fetch true j (⟨k.val, hq⟩, true, x)
      else .known (.inl (j, x))
    else .known (.inl (k, x))

/-- A known slot routes its charged reads to a public dummy key. -/
def key {q T aw : ℕ} (dummy : Key q aw) : PositionPlan q T aw → Key q aw
  | .known _ => dummy
  | .fetch _ _ k => k

/-- Assemble the slot answer with the actual temporary reply only when
the public plan asks for it. -/
def reconstruct {q T aw : ℕ} (reply : BitVec aw) : PositionPlan q T aw → Index T aw
  | .known i => i
  | .fetch upper t _ => if upper then .inl (t, reply) else .inr (t, reply)

/-- Each computed slot is exactly a slot of the hard matrix, including
clock boundaries, inverse calls, and the identity extension. -/
theorem position_correct {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw))
    (dummy : Key q aw) (i : Index T aw) (slot : Fin 2) :
    reconstruct (permutations π (key dummy (positionPlan i slot))) (positionPlan (q := q) i slot) =
      position (extend π) i slot := by
  rcases i with ⟨k, x⟩ | ⟨k, x⟩
  · by_cases hk : slot = 1 ∧ 0 < k.val
    · by_cases hq : k.val - 1 < q <;>
        simp [positionPlan, hk, hq, reconstruct, permutations, key, position, predecessor, extend]
    · simp [positionPlan, hk, reconstruct, position]
  · by_cases hk : k.val + 1 < T
    · by_cases hs : slot = 1
      · by_cases hq : k.val < q <;>
          simp [positionPlan, hk, hs, hq, reconstruct, permutations, key, position, successor, extend]
      · simp [positionPlan, hk, hs, reconstruct, position]
    · simp [positionPlan, hk, reconstruct, position]

/-- Value queries compare the caller's column to the two actual slots.
A repeated boundary slot keeps the paired value. -/
def entryAt {T aw : ℕ} (row col other : Index T aw) : Entry :=
  if col = paired row then .paired else if col = other then .history else .vacant

/-- The numerical reply computed from the actual slot agrees with the
concrete Hermitian history matrix at an arbitrary row and column. -/
theorem entry_correct {T aw : ℕ} (π : ℕ → Equiv.Perm (BitVec aw)) (ρ : ℝ)
    (i j : Index T aw) :
    entryValue ρ (entryAt i j (position π i 1)) = hardMatrix T π ρ i j := by
  rcases i with i | i <;> rcases j with j | j
  · simp [entryAt, entryValue, paired, position, hardMatrix]
  · by_cases hj : j = i
    · subst j
      have hno : ¬ (0 < i.1.val ∧ i = predecessor π i) := by
        rintro ⟨hi, he⟩
        have ht := congrArg (fun p : Fin T × BitVec aw => p.1.val) he
        dsimp only [predecessor] at ht
        omega
      simp [entryAt, entryValue, paired, hardMatrix, shift, hno]
    · have h1 : (1 : Matrix (Fin T × BitVec aw) (Fin T × BitVec aw) ℂ) i j = 0 :=
        Matrix.one_apply_ne (Ne.symm hj)
      change _ = (1 / 2 : ℂ) * ((1 : Matrix (Fin T × BitVec aw) (Fin T × BitVec aw) ℂ) i j -
        (ρ : ℂ) * shift T π i j)
      rw [h1]
      by_cases hi : 0 < i.1.val
      · simp only [entryAt, paired, Sum.inr.injEq, ite_eq_right hj, position, true_and,
          and_true, hi, ite_eq_left, shift, Matrix.of_apply]
        by_cases he : j = predecessor π i
        · simp only [ite_eq_left he]
          simp only [entryValue, mul_one, zero_sub]
          ring
        · simp only [ite_eq_right he]
          simp [entryValue]
      · simp [entryAt, entryValue, paired, position, shift, hi, hj]
  · by_cases hj : i = j
    · subst j
      have hno : ¬ (0 < i.1.val ∧ i = predecessor π i) := by
        rintro ⟨hi, he⟩
        have ht := congrArg (fun p : Fin T × BitVec aw => p.1.val) he
        dsimp only [predecessor] at ht
        omega
      simp [entryAt, entryValue, paired, hardMatrix, shift, hno, Matrix.conjTranspose_apply]
    · have h1 : (1 : Matrix (Fin T × BitVec aw) (Fin T × BitVec aw) ℂ) j i = 0 :=
        Matrix.one_apply_ne (Ne.symm hj)
      change _ = star ((1 / 2 : ℂ) * ((1 : Matrix (Fin T × BitVec aw) (Fin T × BitVec aw) ℂ) j i -
        (ρ : ℂ) * shift T π j i))
      rw [h1]
      by_cases hi : i.1.val + 1 < T
      · have ha : (0 < j.1.val ∧ i = predecessor π j) ↔ j = successor π i hi := by
          rw [successor_relation]
          exact ⟨fun h => h.choose_spec, fun h => ⟨hi, h⟩⟩
        simp only [entryAt, paired, Sum.inl.injEq, ite_eq_right (Ne.symm hj), position, dite_eq_left hi,
          eq_self, ite_true, shift, Matrix.of_apply, ha]
        by_cases he : j = successor π i hi
        · simp only [ite_eq_left he, entryValue, mul_one, zero_sub, star_mul, map_neg,
            Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
          ring
        · simp [ite_eq_right he, entryValue]
      · have hno : ¬ (0 < j.1.val ∧ i = predecessor π j) := by
          rw [successor_relation]
          intro he
          exact hi he.choose
        simp [entryAt, entryValue, paired, position, shift, hi, hno, Ne.symm hj]
  · simp [entryAt, entryValue, paired, position, hardMatrix]

/-- An algorithm can use the row and column locations and the matrix
value at a pair of basis addresses in the same parallel layer. -/
inductive Request (T aw : ℕ)
  | row : Index T aw → Fin 2 → Request T aw
  | col : Index T aw → Fin 2 → Request T aw
  | value : Index T aw → Index T aw → Request T aw
  deriving DecidableEq

/-- The query key for a value call is the key for its second row slot. -/
def requestPlan {q T aw : ℕ} : Request T aw → PositionPlan q T aw
  | .row r k | .col r k => positionPlan r k
  | .value i _ => positionPlan i 1

/-- Copying a reply into the caller's register depends only on known
local comparisons and the encoded slot or numerator. -/
def answer {T aw s : ℕ} (addressCode : Index T aw → BitVec s) (valueCode : Entry → BitVec s)
    (r : Request T aw) (reply : BitVec aw) (q : ℕ) : BitVec s :=
  let other := reconstruct reply (requestPlan (q := q) r)
  match r with
  | .row _ _ | .col _ _ => addressCode other
  | .value i j => valueCode (entryAt i j other)

/-- The charged reduction returns exactly the sparse reply for all
three operations. The arithmetic value interpretation is supplied
by the signed numerator lemma. -/
theorem answer_correct {q T aw s : ℕ} (π : Fin q → Equiv.Perm (BitVec aw))
    (dummy : Key q aw) (addressCode : Index T aw → BitVec s) (valueCode : Entry → BitVec s)
    (r : Request T aw) :
    answer addressCode valueCode r
        (permutations π (key dummy (requestPlan r))) q =
      match r with
      | .row i slot | .col i slot => addressCode (position (extend π) i slot)
      | .value i j => valueCode (entryAt i j (position (extend π) i 1)) := by
  cases r <;> simp only [answer, requestPlan, position_correct]

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointOracle
