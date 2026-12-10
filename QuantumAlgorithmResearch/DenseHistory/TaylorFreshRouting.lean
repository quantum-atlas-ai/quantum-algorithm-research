import Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPositivePower
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-!
Logical routing on the whole bank/data space. Swapping a fixed port p with j,
applying the port's freshLift, and swapping back acts exactly on slot j.
There is no clean-bank, product-state, normalization, or unitarity premise on
the routed body. Both p and j are actual Fin K values, so K=0 creates no port.

The permutation matrix below is a semantic object, not a claimed elementary
gate or free physical relabeling. Its actual three-CNOT-per-bit realization,
wire layout, controlled-oracle calls, and costs are separate consumers.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFreshRouting

open Matrix

section Coordinates

variable {B I : Type*} {K : ℕ}

/-- Exchange bank coordinates p and j and leave the data coordinate unchanged. -/
def bankSwapLabel (p j : Fin K) (x : (Fin K → B) × I) : (Fin K → B) × I :=
  (fun k => x.1 (Equiv.swap p j k), x.2)

theorem bankSwapLabel_involutive (p j : Fin K) :
    Function.Involutive (bankSwapLabel (B := B) (I := I) p j) := by
  intro x
  apply Prod.ext
  · funext k
    exact congrArg x.1 (Equiv.swap_apply_self p j k)
  · rfl

def bankSwapEquiv (p j : Fin K) : ((Fin K → B) × I) ≃ ((Fin K → B) × I) where
  toFun := bankSwapLabel p j
  invFun := bankSwapLabel p j
  left_inv := bankSwapLabel_involutive p j
  right_inv := bankSwapLabel_involutive p j

@[simp] theorem bankSwapLabel_port (p j : Fin K) (x : (Fin K → B) × I) :
    (bankSwapLabel p j x).1 p = x.1 j := by
  simp [bankSwapLabel]

@[simp] theorem bankSwapLabel_target (p j : Fin K) (x : (Fin K → B) × I) :
    (bankSwapLabel p j x).1 j = x.1 p := by
  simp [bankSwapLabel]

theorem bankSwapLabel_spectator (p j k : Fin K) (x : (Fin K → B) × I)
    (hkp : k ≠ p) (hkj : k ≠ j) :
    (bankSwapLabel p j x).1 k = x.1 k := by
  change x.1 (Equiv.swap p j k) = x.1 k
  rw [Equiv.swap_apply_of_ne_of_ne hkp hkj]

@[simp] theorem bankSwapLabel_data (p j : Fin K) (x : (Fin K → B) × I) :
    (bankSwapLabel p j x).2 = x.2 := rfl

/-- The complete spectator constraint is transported, not just a clean fiber. -/
private theorem spectators_swap_iff (p j : Fin K) (f g : Fin K → B) :
    (∀ k : Fin K, k ≠ p → f (Equiv.swap p j k) = g (Equiv.swap p j k)) ↔
      (∀ k : Fin K, k ≠ j → f k = g k) := by
  constructor
  · intro h k hkj
    have hsp : Equiv.swap p j k ≠ p := by
      intro he
      apply hkj
      simpa only [Equiv.swap_apply_self, Equiv.swap_apply_left] using
        congrArg (Equiv.swap p j) he
    simpa only [Equiv.swap_apply_self] using h (Equiv.swap p j k) hsp
  · intro h k hkp
    have hsj : Equiv.swap p j k ≠ j := by
      intro he
      apply hkp
      simpa only [Equiv.swap_apply_self, Equiv.swap_apply_right] using
        congrArg (Equiv.swap p j) he
    exact h (Equiv.swap p j k) hsj

end Coordinates

/-- Semantic swap matrix; no elementary-gate ledger is attached to this object. -/
noncomputable def bankSwapMatrix {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K) :
    Matrix ((Fin K → B) × I) ((Fin K → B) × I) ℂ :=
  permMatrix (bankSwapLabel p j)

theorem bankSwapMatrix_mul_self {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K) :
    bankSwapMatrix (B := B) (I := I) p j * bankSwapMatrix p j = 1 :=
  permMatrix_mul_self (bankSwapLabel_involutive p j)

theorem bankSwapMatrix_adjoint {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K) :
    (bankSwapMatrix (B := B) (I := I) p j)ᴴ = bankSwapMatrix p j :=
  permMatrix_conjTranspose (bankSwapLabel_involutive p j)

theorem bankSwapMatrix_unitary {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K) :
    bankSwapMatrix (B := B) (I := I) p j ∈
      Matrix.unitaryGroup ((Fin K → B) × I) ℂ :=
  permMatrix_unitary (bankSwapLabel_involutive p j)

theorem bankSwapMatrix_basis {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K) (x : (Fin K → B) × I) :
    ApplyGate (bankSwapMatrix p j) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (bankSwapLabel p j x) :=
  applyGate_permMatrix_ket (bankSwapLabel_involutive p j) x

private theorem swap_mul_entry {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (M : Matrix ((Fin K → B) × I) ((Fin K → B) × I) ℂ)
    (x y : (Fin K → B) × I) :
    (bankSwapMatrix (B := B) (I := I) p j * M) x y = M (bankSwapLabel p j x) y := by
  change ApplyGate (permMatrix (bankSwapLabel p j)) (fun z => M z y) x = _
  exact applyGate_permMatrix (bankSwapLabel_involutive p j) (fun z => M z y) x

private theorem mul_swap_entry {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (M : Matrix ((Fin K → B) × I) ((Fin K → B) × I) ℂ)
    (x y : (Fin K → B) × I) :
    (M * bankSwapMatrix (B := B) (I := I) p j) x y = M x (bankSwapLabel p j y) := by
  simp only [Matrix.mul_apply, bankSwapMatrix, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (bankSwapLabel p j y)]
  · simp
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact coordinate identity for the original Frozen freshLift definition.
V is arbitrary: this does not assume a block corner or even unitarity. -/
theorem freshLift_swapped_entry {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) (x y : (Fin K → B) × I) :
    freshLift p V (bankSwapLabel p j x) (bankSwapLabel p j y) = freshLift j V x y := by
  change (if ∀ k : Fin K, k ≠ p → x.1 (Equiv.swap p j k) = y.1 (Equiv.swap p j k)
      then (1 : ℂ) else 0) *
      V (x.1 (Equiv.swap p j p), x.2) (y.1 (Equiv.swap p j p), y.2) =
    (if ∀ k : Fin K, k ≠ j → x.1 k = y.1 k then (1 : ℂ) else 0) *
      V (x.1 j, x.2) (y.1 j, y.2)
  simp only [spectators_swap_iff, Equiv.swap_apply_left]

/-- Full-space routing identity, valid also when p=j and for empty data spaces.
No port-cleanliness or independent-state assumption occurs. -/
theorem bankSwapMatrix_freshLift {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    bankSwapMatrix p j * freshLift p V * bankSwapMatrix p j = freshLift j V := by
  ext x y
  rw [mul_swap_entry, swap_mul_entry]
  exact freshLift_swapped_entry p j V x y

/-- The same equality in the literal adjoint-conjugation convention. -/
theorem bankSwapMatrix_adjoint_freshLift {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    (bankSwapMatrix p j)ᴴ * freshLift p V * bankSwapMatrix p j = freshLift j V := by
  rw [bankSwapMatrix_adjoint]
  exact bankSwapMatrix_freshLift p j V

/-- Arbitrary coherent bank/data input, including dirty and entangled banks.
The equation follows from the whole-space matrix identity, not a basis-only
clean-frame assumption. -/
theorem bankSwapMatrix_route_state {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {K : ℕ} (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState ((Fin K → B) × I)) :
    ApplyGate (bankSwapMatrix p j)
      (ApplyGate (freshLift p V) (ApplyGate (bankSwapMatrix p j) ψ)) =
      ApplyGate (freshLift j V) ψ := by
  rw [← applyGate_mul, ← applyGate_mul, bankSwapMatrix_freshLift]

end QuantumAlgorithmResearch.DenseHistory.TaylorFreshRouting
