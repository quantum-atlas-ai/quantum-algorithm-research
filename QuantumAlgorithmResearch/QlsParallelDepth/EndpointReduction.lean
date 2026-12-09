module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointOracle
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointPromise
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointReadout

/-!

Every sparse position or value call on the dyadic hard family compiles
into two calls to the bidirectional permutation oracle at the same
parallel width, for an entire coherent query circuit.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointReduction

open EndpointHistory EndpointOracle

local instance {p w s : ℕ} {A K : Type} [DecidableEq A] [DecidableEq K] :
    DecidableEq (Fin p → ChargedOracle.Tape A K w s) := Fintype.decidablePiFintype

/-- All request tags and fields have their literal finite product
alphabet. -/
noncomputable instance requestFintype (T aw : ℕ) : Fintype (Request T aw) :=
  Fintype.ofEquiv (((Index T aw × Fin 2) ⊕ (Index T aw × Fin 2)) ⊕
      (Index T aw × Index T aw)) {
    toFun := fun
      | .inl (.inl (i, k)) => .row i k
      | .inl (.inr (i, k)) => .col i k
      | .inr (i, j) => .value i j
    invFun := fun
      | .row i k => .inl (.inl (i, k))
      | .col i k => .inl (.inr (i, k))
      | .value i j => .inr (i, j)
    left_inv := by rintro ((⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩) <;> rfl
    right_inv := by intro x; cases x <;> rfl
  }

/-- One register carries either an address or a signed numerator. -/
def answerWidth (T aw bits : ℕ) : ℕ :=
  max (1 + Nat.clog 2 T + aw) (bits + 2)

/-- Pack the sector and the clock above the original address bits. -/
def addressNat {T aw : ℕ} : Index T aw → ℕ
  | .inl (t, x) => (2 * t.val) * 2 ^ aw + x.toNat
  | .inr (t, x) => (2 * t.val + 1) * 2 ^ aw + x.toNat

private theorem addressNat_lt {T aw : ℕ} (i : Index T aw) :
    addressNat i < 2 ^ (1 + Nat.clog 2 T + aw) := by
  have ht := Nat.le_pow_clog (by decide : 1 < 2) T
  rw [pow_add, pow_add, pow_one]
  rcases i with ⟨t, x⟩ | ⟨t, x⟩
  · have hh : 2 * t.val + 1 ≤ 2 * 2 ^ Nat.clog 2 T := by omega
    have hx := x.isLt
    have hc := Nat.mul_le_mul_right (2 ^ aw) hh
    simp only [addressNat, Nat.add_mul, Nat.one_mul] at *
    omega
  · have hh : 2 * t.val + 1 + 1 ≤ 2 * 2 ^ Nat.clog 2 T := by omega
    have hx := x.isLt
    have hc := Nat.mul_le_mul_right (2 ^ aw) hh
    simp only [addressNat, Nat.add_mul, Nat.one_mul] at *
    omega

/-- The actual XOR position reply uses binary packing, independent of
the permutation tables. -/
def addressCode {T aw : ℕ} (bits : ℕ) (i : Index T aw) : BitVec (answerWidth T aw bits) :=
  BitVec.ofNat _ (addressNat i)

theorem addressCode_exact {T aw : ℕ} (bits : ℕ) (i : Index T aw) :
    (addressCode bits i).toNat = addressNat i := by
  rw [addressCode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact (addressNat_lt i).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _))

/-- The actual value reply widens the signed numerator before XOR. -/
def valueCode (T aw bits : ℕ) (kind : Entry) : BitVec (answerWidth T aw bits) :=
  BitVec.ofInt _ (entryNumerator bits kind)

theorem valueCode_exact (T aw bits : ℕ) (kind : Entry) :
    (valueCode T aw bits kind).toInt = (entryCode bits kind).toInt := by
  have hbits : (0 : ℤ) < 2 ^ bits := by positivity
  have hw : bits + 1 ≤ answerWidth T aw bits - 1 := by
    have h := le_max_right (1 + Nat.clog 2 T + aw) (bits + 2)
    unfold answerWidth
    omega
  have hp : (2 : ℤ) ^ (bits + 1) ≤ 2 ^ (answerWidth T aw bits - 1) :=
    pow_le_pow_right₀ (by norm_num) hw
  have hsmall : -(2 : ℤ) ^ (bits + 1) ≤ entryNumerator bits kind ∧
      entryNumerator bits kind < (2 : ℤ) ^ (bits + 1) := by
    cases kind <;> dsimp only [entryNumerator] <;> rw [pow_succ] <;> omega
  unfold valueCode entryCode
  rw [BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by omega)]
  · simpa only [show bits + 2 - 1 = bits + 1 by omega] using hsmall.1
  · simpa only [show bits + 2 - 1 = bits + 1 by omega] using hsmall.2

/-- The zero clock and zero address give a legal harmless read for
requests with an already known reply. -/
def initial {q aw : ℕ} (hq : 0 < q) : Key q aw := (⟨0, hq⟩, true, 0)

/-- Circuit schedule depending only on the public dimensions and the
requested address, with no access to a matrix or permutation table. -/
noncomputable def compile {q T aw p : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hq : 0 < q) (bits : ℕ)
    (c : Circuit (ChargedOracle.Original p (answerWidth T aw bits) (Request T aw) W)) :
    Circuit (ChargedOracle.Extended p aw (answerWidth T aw bits) (Request T aw) (Key q aw) W) :=
  ChargedOracle.compile (fun r => key (initial hq) (requestPlan r)) (initial hq)
    (fun r v => answer (addressCode bits) (valueCode T aw bits) r v q) c

/-- The sparse point oracle acted on by a solver, on any superposition
of position and value requests across the lanes. -/
def sparseOracle {q T aw p : ℕ} {W : Type} [DecidableEq W]
    (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ)
    : Matrix (ChargedOracle.Original p (answerWidth T aw bits) (Request T aw) W)
        (ChargedOracle.Original p (answerWidth T aw bits) (Request T aw) W) ℂ :=
  permMatrix (fun x =>
    (fun i =>
      let r := (x.1 i).1
      (r, (x.1 i).2 ^^^ (match r with
        | .row j slot | .col j slot => addressCode bits (EndpointSparse.position (extend π) j slot)
        | .value j k => valueCode T aw bits
            (entryAt j k (EndpointSparse.position (extend π) j 1)))), x.2))

/-- The full reduction preserves the output coherently and doubles
the paid parallel rounds. -/
theorem reduction {q T aw p : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hq : 0 < q) (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ)
    (c : Circuit (ChargedOracle.Original p (answerWidth T aw bits) (Request T aw) W))
    (ψ : QState (ChargedOracle.Original p (answerWidth T aw bits) (Request T aw) W)) :
    QueryCount (compile hq bits c) = 2 * QueryCount c ∧
      (IsUnitaryCircuit c → IsUnitaryCircuit (compile hq bits c)) ∧
      Run (ChargedOracle.oracle (permutations π)) (compile hq bits c)
          (ChargedOracle.includeState (initial hq) ψ) =
        ChargedOracle.includeState (initial hq) (Run (sparseOracle π bits) c ψ) := by
  have horacle :
      ChargedOracle.directOracle (p := p) (W := W) (permutations π)
        (fun r : Request T aw => key (initial hq) (requestPlan r))
        (fun r v => answer (addressCode bits) (valueCode T aw bits) r v q) = sparseOracle π bits := by
    unfold ChargedOracle.directOracle ChargedOracle.direct sparseOracle
    congr 1
    funext x
    refine Prod.ext (funext fun i => ?_) rfl
    simp only []
    rw [answer_correct]
    rfl
  unfold compile
  have hr := ChargedOracle.compile_resources (p := p) (W := W)
    (fun r : Request T aw => key (initial hq) (requestPlan r)) (initial hq)
    (fun r v => answer (addressCode bits) (valueCode T aw bits) r v q) c
  refine ⟨hr.1, hr.2, ?_⟩
  rw [← horacle]
  exact ChargedOracle.compile_correct _ _ _ _ _ _

/-- The numerical promise and the actual sparse value responses refer
to the same dyadic hard matrix. -/
theorem dyadic_promise {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ) :
    let ρ := 1 - ((2 : ℝ) ^ bits)⁻¹
    let A := hardMatrix T (extend π) ρ
    let H := inverseHistory T (extend π) ρ
    let B := fromBlocks 0 Hᴴ H 0
    Aᴴ = A ∧ ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 2 * (2 : ℝ) ^ bits ∧
      (A * B = 1 ∧ B * A = 1) ∧
      (∀ i j, Complex.ofReal
          (((valueCode T aw bits (entryAt i j (EndpointSparse.position (extend π) i 1))).toInt : ℝ) /
            2 ^ (bits + 1)) = A i j) := by
  let ρ := 1 - ((2 : ℝ) ^ bits)⁻¹
  have hp : (1 : ℝ) ≤ 2 ^ bits := one_le_pow₀ (by norm_num)
  have hρ : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  have hρ1 : ρ < 1 := sub_lt_self _ (by positivity)
  refine ⟨EndpointSparse.hard_hermitian _ _ _, EndpointPromise.hard_norm _ _ _ hρ hρ1.le, ?_, EndpointHistory.hardMatrix_inverse _ _ _, ?_⟩
  · simpa only [ρ, sub_sub_cancel, div_inv_eq_mul] using
      EndpointPromise.inverse_norm T (extend π) ρ hρ hρ1
  · intro i j
    rw [valueCode_exact, entryCode_correct, entry_correct]

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointReduction
