module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.HardReadout
public import Qatlib.Foundations.PureStateMath.Qubit

/-!

The original row, column and value queries on the triangular hard family
reduce to a single addressed binary phase oracle in the answer Fourier basis.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.HardMatrixAccess

open SparseHardFamily CartesianHardGraph QueryProgress

/-- The coordinates of the original triangular system. -/
abbrev Coordinate (blocks m : ℕ) := Index blocks m ⊕ Index blocks m

/-- The three point-query interfaces with the common public slot width. -/
inductive Request (blocks m : ℕ)
  | row (i : Coordinate blocks m) (slot : Fin (m + 1))
  | column (j : Coordinate blocks m) (slot : Fin (m + 1))
  | value (i j : Coordinate blocks m)

/-- Slot zero supplies the diagonal. Other row slots are the cross-block
columns in the top half, with invalid slots in the bottom half. -/
def rowSlot {blocks m : ℕ} (i : Coordinate blocks m) (k : Fin (m + 1)) :
    Option (Coordinate blocks m) :=
  if h : k.val = 0 then some i else
    match i with
    | .inl r => some (.inr (r.1, ⟨k.val - 1, by have hk := k.isLt; omega⟩))
    | .inr _ => none

/-- Column slots list the same support in the transposed direction. -/
def columnSlot {blocks m : ℕ} (j : Coordinate blocks m) (k : Fin (m + 1)) :
    Option (Coordinate blocks m) :=
  if h : k.val = 0 then some j else
    match j with
    | .inl _ => none
    | .inr c => some (.inl (c.1, ⟨k.val - 1, by have hk := k.isLt; omega⟩))

/-- The only hidden value data address the sign of a top-to-bottom entry
inside the same public diagonal block. -/
def signAddress {blocks m : ℕ} (i j : Coordinate blocks m) :
    Option (Index blocks m × Fin m) :=
  match i, j with
  | .inl r, .inr c => if r.1 = c.1 then some (r, c.2) else none
  | _, _ => none

/-- The public value tag when all hidden bits are zero. -/
def baseTag {blocks m : ℕ} (i j : Coordinate blocks m) : BitVec 2 :=
  if i = j then 1 else if (signAddress i j).isSome then 3 else 0

/-- The actual numeric tag is its public baseline except when its active
binary oracle bit changes the sign. -/
theorem valueTag_from_address {blocks m low high : ℕ} (x : Input blocks m low high)
    (i j : Coordinate blocks m) :
    valueTag x i j = if (signAddress i j).elim false (signBit x) then 2 else baseTag i j := by
  cases i with
  | inl r =>
    cases j with
    | inl c => simp [valueTag, signAddress, baseTag]
    | inr c =>
      by_cases h : r.1 = c.1 <;> simp [valueTag, signAddress, baseTag, h]
  | inr r =>
    cases j <;> simp [valueTag, signAddress, baseTag]

/-- Decoding the value oracle at every coordinate and multiplying by an
explicit vector gives exactly the triangular system used by the readout. -/
theorem decodedMatrix_mul {blocks m low high : ℕ} (x : Input blocks m low high)
    (a gamma : ℝ) (v : (Index blocks m → ℝ) × (Index blocks m → ℝ)) :
    (fun i : Coordinate blocks m =>
      ∑ j, decode a gamma m (valueTag x i j) * (Sum.elim v.1 v.2 j)) =
      Sum.elim (triangularAction a (signBlock x gamma) v).1
        (triangularAction a (signBlock x gamma) v).2 := by
  funext i
  cases i with
  | inl r =>
    have hdiag (j : Index blocks m) :
        decode a gamma m (valueTag x (Sum.inl r) (Sum.inl j)) = if j = r then a else 0 := by
      by_cases h : j = r
      · subst j
        norm_num [valueTag, decode]
      · norm_num [valueTag, decode, h, Ne.symm h]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hdiag, decode_offDiagonal,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, triangularAction]
    simp_rw [mul_assoc, ← Finset.mul_sum, blockMul, mul_add]
  | inr r =>
    have hdiag (j : Index blocks m) :
        decode a gamma m (valueTag x (Sum.inr r) (Sum.inr j)) = if j = r then a else 0 := by
      by_cases h : j = r
      · subst j
        norm_num [valueTag, decode]
      · norm_num [valueTag, decode, h, Ne.symm h]
    have hzero (j : Index blocks m) :
        decode a gamma m (valueTag x (Sum.inr r) (Sum.inl j)) = 0 := by
      norm_num [valueTag, decode]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hdiag, hzero, ite_mul, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true, triangularAction]

private theorem unique_slot {m : ℕ} (n : ℕ) (hn : n < m + 1) :
    ∃! k : Fin (m + 1), k.val = n :=
  ⟨⟨n, hn⟩, rfl, fun _ hk => Fin.ext hk⟩

/-- A public row slot lists every nonzero tag exactly once. Missing slots
carry the invalid marker and never repeat a genuine entry. -/
theorem rowSlot_support {blocks m low high : ℕ} (x : Input blocks m low high)
    (i j : Coordinate blocks m) :
    (∃! k, rowSlot i k = some j) ↔ valueTag x i j ≠ 0 := by
  cases i with
  | inl r =>
    cases j with
    | inl s =>
      by_cases hrs : r = s
      · subst s
        have h (k : Fin (m + 1)) : rowSlot (Sum.inl r) k = some (Sum.inl r) ↔ k.val = 0 := by
          by_cases hk : k.val = 0 <;> simp [rowSlot, hk]
        simp only [valueTag]
        exact iff_of_true (by simp_rw [h]; exact unique_slot 0 (by omega)) (by decide)
      · have h (k : Fin (m + 1)) : rowSlot (Sum.inl r) k ≠ some (Sum.inl s) := by
          by_cases hk : k.val = 0 <;> simp [rowSlot, hk, hrs]
        simp [h, valueTag, hrs]
    | inr c =>
      have h (k : Fin (m + 1)) :
          rowSlot (Sum.inl r) k = some (Sum.inr c) ↔ r.1 = c.1 ∧ k.val = c.2.val + 1 := by
        by_cases hk : k.val = 0
        · simp [rowSlot, hk]
        · rcases r with ⟨rb, rj⟩
          rcases c with ⟨cb, cj⟩
          simp only [rowSlot, dite_eq_right hk, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq,
            Fin.ext_iff]
          omega
      by_cases hrc : r.1 = c.1
      · simp only [h, hrc, true_and]
        have hlt := c.2.isLt
        refine iff_of_true (unique_slot _ (by omega)) ?_
        cases hb : signBit x (r, c.2) <;> simp [valueTag, hrc, hb]
      · simp [h, valueTag, hrc]
  | inr r =>
    cases j with
    | inl s => simp [rowSlot, valueTag]
    | inr s =>
      by_cases hrs : r = s
      · subst s
        have h (k : Fin (m + 1)) : rowSlot (Sum.inr r) k = some (Sum.inr r) ↔ k.val = 0 := by
          by_cases hk : k.val = 0 <;> simp [rowSlot, hk]
        simp only [valueTag]
        exact iff_of_true (by simp_rw [h]; exact unique_slot 0 (by omega)) (by decide)
      · have h (k : Fin (m + 1)) : rowSlot (Sum.inr r) k ≠ some (Sum.inr s) := by
          by_cases hk : k.val = 0 <;> simp [rowSlot, hk, hrs]
        simp [h, valueTag, hrs]

private def swapHalf {blocks m : ℕ} : Coordinate blocks m → Coordinate blocks m
  | .inl r => .inr r
  | .inr r => .inl r

private theorem swapHalf_inj {blocks m : ℕ} :
    Function.Injective (@swapHalf blocks m) := by
  intro i j h
  cases i <;> cases j <;> simp_all [swapHalf]

/-- The column list is the row list of the public support after exchanging
the two halves and swapping the order of the queried coordinates. -/
theorem columnSlot_support {blocks m low high : ℕ} (x : Input blocks m low high)
    (i j : Coordinate blocks m) :
    (∃! k, columnSlot j k = some i) ↔ valueTag x i j ≠ 0 := by
  have hslot (k : Fin (m + 1)) :
      Option.map swapHalf (columnSlot j k) = rowSlot (swapHalf j) k := by
    by_cases hk : k.val = 0 <;> cases j <;> simp [rowSlot, columnSlot, swapHalf, hk]
  have he (k : Fin (m + 1)) :
      columnSlot j k = some i ↔ rowSlot (swapHalf j) k = some (swapHalf i) := by
    rw [← hslot]
    cases hk : columnSlot j k <;> simp [swapHalf_inj.eq_iff]
  have htag : valueTag x (swapHalf j) (swapHalf i) ≠ 0 ↔ valueTag x i j ≠ 0 := by
    cases i with
    | inr r => cases j <;> simp [valueTag, swapHalf, eq_comm]
    | inl r =>
      cases j with
      | inl c => simp [valueTag, swapHalf, eq_comm]
      | inr c =>
        by_cases hrc : r.1 = c.1
        · simp only [swapHalf, valueTag, ite_eq_left hrc, ite_eq_left (Eq.symm hrc)]
          cases signBit x (r, c.2) <;> cases signBit x (c, r.2) <;> decide
        · simp [valueTag, swapHalf, hrc, Ne.symm hrc]
  simp_rw [he]
  exact (rowSlot_support x (swapHalf j) (swapHalf i)).trans htag

/-- The physical answer register uses the caller's fixed exact encodings of
coordinates, the invalid slot and the four possible numeric words. -/
def answer {blocks m low high : ℕ} {W : Type}
    (location : Option (Coordinate blocks m) → W) (value : BitVec 2 → W)
    (x : Input blocks m low high) : Request blocks m → W
  | .row i k => location (rowSlot i k)
  | .column j k => location (columnSlot j k)
  | .value i j => value (valueTag x i j)

/-- The query phase on every basis component, with the answer index in the
Fourier basis. The parity function is the character for that answer index. -/
def accessPhase {blocks m low high : ℕ} {H W : Type}
    (request : H → Request blocks m) (location : Option (Coordinate blocks m) → W)
    (value : BitVec 2 → W) (parity : H → W → Bool)
    (x : Input blocks m low high) (i : H) : Bool :=
  parity i (answer location value x (request i))

/-- The part of the query phase supplied entirely by the known support and
the public answer words. -/
def publicPhase {blocks m : ℕ} {H W : Type}
    (request : H → Request blocks m) (location : Option (Coordinate blocks m) → W)
    (value : BitVec 2 → W) (parity : H → W → Bool) (i : H) : Bool :=
  parity i (match request i with
    | .row r k => location (rowSlot r k)
    | .column c k => location (columnSlot c k)
    | .value r c => value (baseTag r c))

/-- A phase query slot reads a hidden bit exactly when the two possible
value codes have different parity. Public position calls have no active bit. -/
def binaryAddress {blocks m : ℕ} {H W : Type}
    (request : H → Request blocks m) (value : BitVec 2 → W)
    (parity : H → W → Bool) (i : H) : Option (Index blocks m × Fin m) :=
  match request i with
  | .value r c => if parity i (value 2) = parity i (value 3) then none else signAddress r c
  | _ => none

/-- The aggregate row, column and value phase oracle is the XOR of its
public phase and the addressed binary phase. This identity is pointwise on
basis labels and holds for superpositions of all three query interfaces. -/
theorem accessPhase_factor {blocks m low high : ℕ} {H W : Type}
    (request : H → Request blocks m) (location : Option (Coordinate blocks m) → W)
    (value : BitVec 2 → W) (parity : H → W → Bool)
    (x : Input blocks m low high) (i : H) :
    accessPhase request location value parity x i =
      Bool.xor (publicPhase request location value parity i)
        (phaseInput (binaryAddress request value parity) x i) := by
  cases hreq : request i with
  | row r k => simp [accessPhase, answer, publicPhase, binaryAddress, phaseInput, hreq]
  | column c k => simp [accessPhase, answer, publicPhase, binaryAddress, phaseInput, hreq]
  | value r c =>
    cases hr : signAddress r c with
    | none =>
      simp [accessPhase, answer, publicPhase, binaryAddress, phaseInput, hreq,
        valueTag_from_address, hr]
    | some addr =>
      have hd : r ≠ c := by
        rintro rfl
        cases r <;> simp [signAddress] at hr
      cases h₂ : parity i (value 2#2) <;> cases h₃ : parity i (value 3#2) <;>
        cases hb : signBit x addr <;>
        simp [accessPhase, answer, publicPhase, binaryAddress, phaseInput, hreq,
          valueTag_from_address, baseTag, hr, hd, h₂, h₃, hb]

/-- XOR of two exact answer register words. -/
def answerXor {width : ℕ} (z word : Reg width) : Reg width :=
  fun i => Bool.xor (z i) (word i)

/-- The Walsh character is the parity of set bits selected by the mask. -/
def answerParity {width : ℕ} (mask word : Reg width) : Bool :=
  Fin.foldl width (fun parity i => Bool.xor parity (mask i && word i)) false

private theorem parity_sign {width : ℕ} (mask word : Reg width) :
    (∏ i, if mask i && word i then (-1 : ℂ) else 1) =
      if answerParity mask word then -1 else 1 := by
  induction width with
  | zero => simp [answerParity]
  | succ width ih =>
    let prior := answerParity (fun i : Fin width => mask i.castSucc) (fun i => word i.castSucc)
    let last := mask (Fin.last width) && word (Fin.last width)
    rw [Fin.prod_univ_castSucc]
    unfold answerParity
    rw [Fin.foldl_succ_last]
    change (∏ i : Fin width, if mask i.castSucc && word i.castSucc then (-1 : ℂ) else 1) *
      (if last then -1 else 1) = if Bool.xor prior last then -1 else 1
    rw [ih]
    change (if prior then (-1 : ℂ) else 1) * (if last then -1 else 1) =
      if Bool.xor prior last then -1 else 1
    cases prior <;> cases last <;> simp

private theorem hadamard_xor {width : ℕ} (mask z word : Reg width) :
    HadamardN width mask (answerXor z word) =
      (if answerParity mask word then -1 else 1) * HadamardN width mask z := by
  rw [hadamardN_apply, hadamardN_apply, ← parity_sign]
  have h (i : Fin width) :
      (if mask i && answerXor z word i then (-1 : ℂ) else 1) =
        (if mask i && word i then -1 else 1) * (if mask i && z i then -1 else 1) := by
    cases hm : mask i <;> cases hz : z i <;> cases hw : word i <;> simp_all [answerXor]
  simp_rw [h, Finset.prod_mul_distrib]
  ring

/-- On a fixed address and work register, the original coherent XOR answer
and its Walsh phase representation agree under the answer Hadamard transform.
The equality acts on arbitrary amplitudes in the entire answer register. -/
theorem hadamard_after_answerXor {width : ℕ} (word : Reg width) (ψ : QState (Reg width))
    (mask : Reg width) :
    ApplyGate (HadamardN width) (fun z => ψ (answerXor z word)) mask =
      if answerParity mask word then -(ApplyGate (HadamardN width) ψ mask)
      else ApplyGate (HadamardN width) ψ mask := by
  have hinv (z : Reg width) : answerXor (answerXor z word) word = z := by
    funext i
    simp [answerXor]
  have hsum :
      (∑ z, HadamardN width mask z * ψ (answerXor z word)) =
        ∑ z, HadamardN width mask (answerXor z word) * ψ z := by
    apply Finset.sum_bij (fun z _ => answerXor z word)
    · simp
    · intro x _ y _ he
      simpa only [hinv] using congrArg (fun z => answerXor z word) he
    · intro z _
      exact ⟨answerXor z word, Finset.mem_univ _, hinv _⟩
    · intro z _
      rw [hinv]
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [hsum]
  simp_rw [hadamard_xor, mul_assoc, ← Finset.mul_sum]
  cases answerParity mask word <;> simp

/-- The original computational-basis update keeps the request and work
register fixed while XORing the exact answer word into the target. -/
def xorBasis {I : Type} {width : ℕ} (response : I → Reg width)
    (p : I × Reg width) : I × Reg width :=
  (p.1, answerXor p.2 (response p.1))

private theorem xorBasis_involutive {I : Type} {width : ℕ} (response : I → Reg width) :
    Function.Involutive (xorBasis response) := by
  rintro ⟨i, z⟩
  change (i, answerXor (answerXor z (response i)) (response i)) = (i, z)
  congr 1
  funext j
  simp [answerXor]

/-- The original coherent answer oracle, as a computational-basis
permutation of the target and the address/work register. -/
noncomputable def xorOracle {I : Type} [DecidableEq I] {width : ℕ} (response : I → Reg width) :
    Matrix (I × Reg width) (I × Reg width) ℂ :=
  permMatrix (xorBasis response)

/-- The change of basis for the answer register, tensored with identity on
the rest of the input. -/
noncomputable def answerFourier (I : Type) [DecidableEq I] (width : ℕ) :
    Matrix (I × Reg width) (I × Reg width) ℂ :=
  TensorGate (1 : Matrix I I ℂ) (HadamardN width)

private theorem answerFourier_unitary (I : Type) [Fintype I] [DecidableEq I] (width : ℕ) :
    answerFourier I width ∈ Matrix.unitaryGroup (I × Reg width) ℂ :=
  tensorGate_unitary (by simp) (hadamardN_unitary width)

private theorem answerFourier_involutive (I : Type) [Fintype I] [DecidableEq I] (width : ℕ)
    (state : QState (I × Reg width)) :
    ApplyGate (answerFourier I width) (ApplyGate (answerFourier I width) state) = state := by
  have h := hadamardN_unitary width
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  have hstar : (HadamardN width).conjTranspose = HadamardN width := by
    ext y z
    rw [Matrix.conjTranspose_apply, RCLike.star_def, hadamardN_conj]
    simp [hadamardN_apply, Bool.and_comm]
  rw [hstar] at h
  rw [← applyGate_mul, answerFourier, tensorGate_mul, one_mul, h, tensorGate_one, applyGate_one]

private theorem answerFourier_apply {I : Type} [Fintype I] [DecidableEq I] {width : ℕ}
    (state : QState (I × Reg width)) (i : I) (mask : Reg width) :
    ApplyGate (answerFourier I width) state (i, mask) =
      ApplyGate (HadamardN width) (fun z => state (i, z)) mask := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, answerFourier,
    tensorGate_apply, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

/-- On an arbitrary entangled state, the computational-basis XOR oracle
is conjugate to the phase oracle by the answer-register Hadamard gates. -/
theorem xorOracle_eq_fourier_phase {I : Type} [Fintype I] [DecidableEq I] {width : ℕ}
    (response : I → Reg width) (state : QState (I × Reg width)) :
    ApplyGate (xorOracle response) state =
      ApplyGate (answerFourier I width)
        (ApplyGate (oracle (fun (_ : Unit) p => answerParity p.2 (response p.1)) ())
          (ApplyGate (answerFourier I width) state)) := by
  have h :
      ApplyGate (answerFourier I width) (ApplyGate (xorOracle response) state) =
        ApplyGate (oracle (fun (_ : Unit) p => answerParity p.2 (response p.1)) ())
          (ApplyGate (answerFourier I width) state) := by
    funext p
    obtain ⟨i, mask⟩ := p
    rw [answerFourier_apply, oracle_apply, answerFourier_apply]
    simp only [xorOracle, applyGate_permMatrix (xorBasis_involutive response), xorBasis]
    exact hadamard_after_answerXor (response i) (fun z => state (i, z)) mask
  simpa only [answerFourier_involutive] using congrArg (ApplyGate (answerFourier I width)) h

/-- Replace each original XOR answer query by its phase-basis realization,
keeping the initial and terminal states in the original basis. -/
noncomputable def fourierize {I : Type} [DecidableEq I] {width : ℕ} :
    Circuit (I × Reg width) → Circuit (I × Reg width)
  | [] => []
  | .gate U :: rest => .gate U :: fourierize rest
  | .query :: rest =>
    .gate (answerFourier I width) :: .query :: .gate (answerFourier I width) :: fourierize rest

/-- Each original XOR query becomes one phase query. -/
theorem fourierize_queryCount {I : Type} [DecidableEq I] {width : ℕ}
    (C : Circuit (I × Reg width)) : QueryCount (fourierize C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [fourierize, ih]

/-- The Fourier conversion adds only input-independent unitary gates. -/
theorem fourierize_unitary {I : Type} [Fintype I] [DecidableEq I] {width : ℕ}
    (C : Circuit (I × Reg width)) (hC : IsUnitaryCircuit C) : IsUnitaryCircuit (fourierize C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons op rest ih =>
    cases op with
    | gate U =>
      obtain ⟨hu, hr⟩ := (isUnitaryCircuit_gate U rest).1 hC
      exact (isUnitaryCircuit_gate U _).2 ⟨hu, ih hr⟩
    | query =>
      have hr := (isUnitaryCircuit_query rest).1 hC
      have hu := answerFourier_unitary I width
      exact (isUnitaryCircuit_gate _ _).2
        ⟨hu, (isUnitaryCircuit_query _).2 ((isUnitaryCircuit_gate _ _).2 ⟨hu, ih hr⟩)⟩

/-- The whole converted circuit has exactly the original XOR oracle's
terminal state, so no measurement decoder needs to change. -/
theorem fourierize_run {I : Type} [Fintype I] [DecidableEq I] {width : ℕ}
    (response : I → Reg width) (C : Circuit (I × Reg width)) (state : QState (I × Reg width)) :
    Run (oracle (fun (_ : Unit) p => answerParity p.2 (response p.1)) ()) (fourierize C) state =
      Run (xorOracle response) C state := by
  induction C generalizing state with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | gate U => exact ih _
    | query =>
      simp only [fourierize, run_gate, run_query, ← xorOracle_eq_fourier_phase]
      exact ih _

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Each original query is replaced by a public phase gate and a single
binary query. The compiler works before the hard input is chosen. -/
noncomputable def compile (publicBit : H → Bool) : Circuit H → Circuit H
  | [] => []
  | .gate U :: rest => .gate U :: compile publicBit rest
  | .query :: rest => .gate (oracle (fun (_ : Unit) => publicBit) ()) :: .query :: compile publicBit rest

omit [Fintype H] in
/-- The compiled word makes exactly one binary query per original point call. -/
theorem compile_queryCount (publicBit : H → Bool) (C : Circuit H) :
    QueryCount (compile publicBit C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [compile, ih]

/-- Compiling point queries preserves unitarity of the input-independent gates. -/
theorem compile_unitary (publicBit : H → Bool) (C : Circuit H) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (compile publicBit C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons op rest ih =>
    cases op with
    | gate U =>
      obtain ⟨hu, hr⟩ := (isUnitaryCircuit_gate U rest).1 hC
      exact (isUnitaryCircuit_gate U _).2 ⟨hu, ih hr⟩
    | query =>
      have hr := (isUnitaryCircuit_query rest).1 hC
      exact (isUnitaryCircuit_gate _ _).2
        ⟨oracle_unitary (fun (_ : Unit) => publicBit) (), (isUnitaryCircuit_query _).2 (ih hr)⟩

/-- The reduction preserves the entire terminal state and hence the
probabilities of every decoded output event. -/
theorem compile_run {blocks m low high : ℕ} {W : Type}
    (request : H → Request blocks m) (location : Option (Coordinate blocks m) → W)
    (value : BitVec 2 → W) (parity : H → W → Bool)
    (x : Input blocks m low high) (C : Circuit H) (start : QState H) :
    Run (oracle (phaseInput (binaryAddress request value parity)) x)
        (compile (publicPhase request location value parity) C) start =
      Run (oracle (accessPhase request location value parity) x) C start := by
  have hquery (state : QState H) :
      ApplyGate (oracle (phaseInput (binaryAddress request value parity)) x)
        (ApplyGate (oracle (fun (_ : Unit) => publicPhase request location value parity) ()) state) =
      ApplyGate (oracle (accessPhase request location value parity) x) state := by
    funext i
    simp only [oracle_apply, accessPhase_factor]
    cases publicPhase request location value parity i <;>
      cases phaseInput (binaryAddress request value parity) x i <;> simp
  induction C generalizing start with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | gate U => exact ih _
    | query =>
      simpa only [compile, run_gate, run_query, hquery] using
        ih (ApplyGate (oracle (accessPhase request location value parity) x) start)

/-- The matrix point calls of a solver on the hard family must meet the
query lower bound when the spectral tail is small enough. The success
probability is the measurement of the original circuit's complete output. -/
theorem matrix_query_budget {blocks m low high : ℕ} {W : Type}
    [Nonempty (Input blocks m low high)] (hblocks : 0 < blocks)
    (hl : low < high) (hs : high + low = m)
    (request : H → Request blocks m) (location : Option (Coordinate blocks m) → W)
    (value : BitVec 2 → W) (parity : H → W → Bool)
    (C : Circuit H) (hC : IsUnitaryCircuit C) (start : QState H) (hstart : Normalized start)
    (output : H → (Index blocks m → ℝ) × (Index blocks m → ℝ))
    (a c gamma ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hg : 0 < gamma)
    (hscale : ε ^ 2 ≤ c ^ 2 * (signal blocks m low high a gamma) ^ 2 * (blocks * m : ℕ) / 64)
    (htail : 64 * (Finset.univ.filter (fun x : Input blocks m low high =>
      ¬HardReadout.spectrum a c (signBlock x gamma))).card ≤ Fintype.card (Input blocks m low high))
    (hsolver : ∀ x : Input blocks m low high, HardReadout.spectrum a c (signBlock x gamma) →
      2 / 3 ≤ outcomeMass (Run (oracle (accessPhase request location value parity) x) C start)
        (fun i => HardReadout.succeeds ε (triangularSolution a (signBlock x gamma)
          (bottomRhs blocks m)) (output i))) :
    blocks * m * high ≤ 64 * QueryCount C * (high - low) := by
  let address := binaryAddress request value parity
  let C' := compile (publicPhase request location value parity) C
  let state (x : Input blocks m low high) := Run (oracle (phaseInput address) x) C' start
  have hC' : IsUnitaryCircuit C' := compile_unitary _ _ hC
  have hnorm (x : Input blocks m low high) : Normalized (state x) :=
    hC'.normalized_run (oracle_unitary (phaseInput address) x) hstart
  have hsolver' (x : Input blocks m low high)
      (hp : HardReadout.spectrum a c (signBlock x gamma)) :
      2 / 3 ≤ outcomeMass (state x) (fun i =>
        HardReadout.succeeds ε (triangularSolution a (signBlock x gamma) (bottomRhs blocks m)) (output i)) := by
    simpa only [state, address, C', compile_run] using hsolver x hp
  have he := HardReadout.mean_error_of_spectral_tail hl hs (Nat.mul_pos hblocks (by omega))
    a c gamma ε ha hc hg hscale state hnorm output htail hsolver'
  have hb := hard_query_budget hblocks hl hs address C' hC' start hstart
    (fun i => (output i).1) _ he rfl
  simpa only [C', compile_queryCount] using hb

end ExplicitQLS.HardMatrixAccess
