import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! Exact comparison of redundant fractions by natural comparisons only.
The later machine pays sign testing on the four encoded fields; preparation
of a subtraction/score remains a separate source-program obligation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantOrder
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def negativeData (p n r s : ℕ) : Bool :=
  (decide (n < p) && decide (r < s)) || (decide (p < n) && decide (s < r))

theorem negativeData_spec (p n r s : ℕ) :
    negativeData p n r s = decide (((p : ℚ) - n) / ((r : ℚ) - s) < 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [negativeData, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    div_neg_iff, sub_pos, sub_neg, Nat.cast_lt]

def negative (x : Frac) : Bool := negativeData x.num.1 x.num.2 x.den.1 x.den.2
def lt (x y : Frac) : Bool := negative (sub x y)

theorem negative_spec (x : Frac) : negative x = decide (value x < 0) := negativeData_spec _ _ _ _
theorem lt_spec (x y : Frac) : lt x y = decide (value x < value y) := by
  simp only [lt, negative_spec, value_sub, sub_neg]

/-- Strict comparison preserves the original earlier-index tie rule. -/
def scan {α : Type} (score : α → Frac) (a : α) : List α → α
  | [] => a
  | b :: bs => scan score (if lt (score b) (score a) then b else a) bs

def scanStep {α : Type} (score : α → Frac) (a b : α) : α :=
  if lt (score b) (score a) then b else a

def scanFold {α : Type} (score : α → Frac) (a : α) (xs : List α) : α :=
  xs.foldl (scanStep score) a

theorem scan_fold_eq {α : Type} (score : α → Frac) (a : α) (xs : List α) :
    scanFold score a xs = scan score a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change scanFold score (scanStep score a b) bs =
        scan score (scanStep score a b) bs
      exact ih _

theorem scan_eq {α : Type} (score : α → Frac) (a : α) (xs : List α) :
    scan score a xs = PellRationalSelection.scan (fun i => value (score i)) a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [scan, lt_spec, decide_eq_true_eq, PellRationalSelection.scan, ih]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantOrder
