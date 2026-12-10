import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandPrecision
import Mathlib.Data.BitVec
set_option backward.isDefEq.respectTransparency false
/-! Concrete finite rank scan and encoded copy/XOR cleanup semantics.
These return-value/permutation definitions do not replace actual DAG gate execution. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G s)

def GrandSlots.rankScanBit (r : Fin κ) (x : Fin n) (bit : ℕ) : Bool :=
  (List.finRange s).any fun j => decide (P.lookup (G.image r x) r j = some x) && j.val.testBit bit

theorem rankScanBit_of_lookup (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n)
    (hj : P.lookup a r j = some x) (bit : ℕ) :
    GrandSlots.rankScanBit G P r x bit = j.val.testBit bit := by
  have hx := P.sound a r j x hj
  apply Bool.eq_iff_iff.mpr
  simp only [GrandSlots.rankScanBit, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk, hb⟩
    rw [hx] at hk
    have he := GrandSlots.unique G P a r k j x hk hj
    simpa [he] using hb
  · intro hb
    exact ⟨j, by simpa [hx] using hj, hb⟩

def GrandSlots.rankScan (J : ℕ) (r : Fin κ) (x : Fin n) : BitVec J :=
  (BitVec.ofBoolListLE (List.ofFn (fun bit : Fin J => GrandSlots.rankScanBit G P r x bit.val))).setWidth J

theorem rankScan_of_lookup (J : ℕ) (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    GrandSlots.rankScan G P J r x = BitVec.ofNat J j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  rw [GrandSlots.rankScan, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hb, dif_pos, Option.getD_some]
  exact rankScanBit_of_lookup G P a r j x hj bit
/-- LSB encoding with explicit capacity, unrelated to the state-count binder n. -/
def grandEncode (b : ℕ) {N : ℕ} (x : Fin N) : BitVec b := BitVec.ofNat b x.val

def grandDecode (N : ℕ) {b : ℕ} (v : BitVec b) : Option (Fin N) :=
  if h : v.toNat < N then some ⟨v.toNat,h⟩ else none

theorem grandDecode_encode (b : ℕ) {N : ℕ} (hN : N ≤ 2^b) (x : Fin N) :
    grandDecode N (grandEncode b x) = some x := by
  have hx : x.val < 2^b := x.isLt.trans_le hN
  simp [grandDecode, grandEncode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, x.isLt]

/-- Zero totalization is a comparison convention, not a claim about raw invalid
preimage outputs of the Python source DAG. Only valid-support equality is used. -/
def GrandSlots.lookupBits (b J R : ℕ) (a : BitVec b) (r : BitVec R) (j : BitVec J) : BitVec b :=
  match grandDecode n a, grandDecode κ r, grandDecode s j with
  | some a, some r, some j => (P.lookup a r j).elim 0 (grandEncode b)
  | _, _, _ => 0

def grandImageBits (b R : ℕ) (x : BitVec b) (r : BitVec R) : BitVec b :=
  match grandDecode n x, grandDecode κ r with
  | some x, some r => grandEncode b (G.image r x)
  | _, _ => 0

def GrandSlots.rankBits (b J R : ℕ) (x : BitVec b) (r : BitVec R) : BitVec J :=
  match grandDecode n x, grandDecode κ r with
  | some x, some r => GrandSlots.rankScan G P J r x
  | _, _ => 0

/-- Full padded register space: (old a,position j),(seed r,new x). -/
abbrev GrandRegisters (b J R : ℕ) := (BitVec b × BitVec J) × (BitVec R × BitVec b)

def grandCopyX (b J R : ℕ) (v : GrandRegisters b J R) : GrandRegisters b J R :=
  (v.1, (v.2.1, v.2.2 ^^^ GrandSlots.lookupBits G P b J R v.1.1 v.2.1 v.1.2))
def grandClearA (b J R : ℕ) (v : GrandRegisters b J R) : GrandRegisters b J R :=
  ((v.1.1 ^^^ grandImageBits G b R v.2.2 v.2.1, v.1.2), v.2)
def grandClearJ (b J R : ℕ) (v : GrandRegisters b J R) : GrandRegisters b J R :=
  ((v.1.1, v.1.2 ^^^ GrandSlots.rankBits G P b J R v.2.2 v.2.1), v.2)

theorem grandCopyX_involutive (b J R : ℕ) : Function.Involutive (grandCopyX G P b J R) := by
  intro v
  simp [grandCopyX, BitVec.xor_assoc]
theorem grandClearA_involutive (b J R : ℕ) : Function.Involutive (grandClearA G b J R) := by
  intro v
  simp [grandClearA, BitVec.xor_assoc]
theorem grandClearJ_involutive (b J R : ℕ) : Function.Involutive (grandClearJ G P b J R) := by
  intro v
  simp [grandClearJ, BitVec.xor_assoc]

def grandCleanup (b J R : ℕ) (v : GrandRegisters b J R) : GrandRegisters b J R :=
  grandClearJ G P b J R (grandClearA G b J R (grandCopyX G P b J R v))

/-- Valid support branches clean exactly; all padding extensions stay total. -/
theorem grandCleanup_encoded (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J)
    (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n) (hj : P.lookup a r j = some x) :
    grandCleanup G P b J R ((grandEncode b a, grandEncode J j),(grandEncode R r,0)) =
      ((0,0),(grandEncode R r,grandEncode b x)) := by
  have hx := P.sound a r j x hj
  simp [grandCleanup, grandCopyX, grandClearA, grandClearJ, GrandSlots.lookupBits,
    GrandSlots.rankBits, grandImageBits, grandDecode_encode b hN, grandDecode_encode R hκ,
    grandDecode_encode J hs, hj, hx, rankScan_of_lookup G P J a r j x hj]
  rfl
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
