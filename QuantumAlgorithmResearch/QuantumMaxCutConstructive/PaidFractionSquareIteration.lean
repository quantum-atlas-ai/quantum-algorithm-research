import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! One runtime-counted TM0 for exact unreduced repeated squaring.

The same machine reads the binary count and the framed canonical fraction.
Each body call has a clean raw tape, so it is actually reusable. Field growth
is retained in the budget; no polynomial bound in the count is asserted.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareIteration

def step (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x
def bodyFee (coef : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  coef * (1 + (RedundantGridTable.encode x).length) ^ 3
def budgetBase (coef n : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase RedundantGridTable.encode step (bodyFee coef) n x

theorem raw_iterates :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
        Runs N (natBits n ++ framed (RedundantGridTable.encode x))
          (RedundantGridTable.encode ((step^[n]) x))
          (C * (budgetBase coef n x) ^ 2) (C * (budgetBase coef n x) ^ 2) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidFractionSquareRaw.raw_square
  have hs : ∀ x, Runs M (RedundantGridTable.encode x) (RedundantGridTable.encode (step x))
      (bodyFee coef x) (bodyFee coef x) := by
    intro x
    simpa only [step, bodyFee] using hM x
  obtain ⟨r, N, C, hC, hN⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates M
    RedundantGridTable.encode step (bodyFee coef) (bodyFee coef) hs
  exact ⟨r, coef, C, N, hc, hC, hN⟩

theorem value_iterate (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (n : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value ((step^[n]) x) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul, ih,
      Nat.pow_succ, pow_mul, pow_two]

def fieldBound (b n : ℕ) : ℕ := (b + 1) * 4 ^ n
def widthBound (b n : ℕ) : ℕ := 8 * fieldBound b n + 13

theorem iterate_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (n : ℕ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (fieldBound b n) ((step^[n]) x) := by
  induction n with
  | zero => exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono hx (by simp [fieldBound])
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ih ih)
    have hp : 0 < (b + 1) * 4 ^ n := by positivity
    dsimp only [fieldBound]
    rw [Nat.pow_succ]
    nlinarith

theorem width_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (n : ℕ) :
    1 + (RedundantGridTable.encode ((step^[n]) x)).length ≤ widthBound b n := by
  have h := RedundantGridTable.encode_length (iterate_bound hx n)
  dsimp [widthBound]
  omega

theorem width_mono {b m n : ℕ} (h : m ≤ n) : widthBound b m ≤ widthBound b n := by
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 4) h
  have hb := Nat.mul_le_mul_left (b + 1) hp
  dsimp [widthBound, fieldBound]
  omega

theorem input_length_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (n : ℕ) :
    (natBits n ++ framed (RedundantGridTable.encode x)).length ≤ 2 * n + 24 * b + 38 := by
  have hn := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  have hl := RedundantGridTable.encode_length hx
  have hf := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (RedundantGridTable.encode x).length
  simp only [natBits, framed, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

def sizeBudget (coef b n : ℕ) : ℕ :=
  1 + (2 * n + 24 * b + 38) + n + widthBound b n +
    n * (coef * (widthBound b n) ^ 3) + n * widthBound b n

theorem budget_bound {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (coef n : ℕ) :
    budgetBase coef n x ≤ sizeBudget coef b n := by
  have hw : ∀ j ≤ n, 1 + (RedundantGridTable.encode ((step^[j]) x)).length ≤ widthBound b n := by
    intro j hj
    exact (width_bound hx j).trans (width_mono hj)
  have ht := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (bodyFee coef) n x
    (coef * (widthBound b n) ^ 3) (by
      intro j hj
      exact Nat.mul_le_mul_left coef (Nat.pow_le_pow_left (hw j (by omega)) 3))
  have hl := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step
    (fun y => (RedundantGridTable.encode y).length) n x (widthBound b n) (by
      intro j hj
      change (RedundantGridTable.encode ((step^[j]) x)).length ≤ widthBound b n
      have h := hw j (by omega)
      omega)
  have hi := input_length_bound hx n
  have ho := hw n le_rfl
  dsimp only [budgetBase, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase, sizeBudget]
  omega

/-- Coefficients and the machine are fixed before the count, field budget and
fraction. The bound explicitly includes exponential unreduced field growth. -/
theorem bounded_iterates :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ (b n : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac), Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x →
        Runs N (natBits n ++ framed (RedundantGridTable.encode x))
          (RedundantGridTable.encode ((step^[n]) x))
          (C * (sizeBudget coef b n) ^ 2) (C * (sizeBudget coef b n) ^ 2) := by
  obtain ⟨r, coef, C, N, hc, hC, hN⟩ := raw_iterates
  refine ⟨r, coef, C, N, hc, hC, ?_⟩
  intro b n x hx
  have hb := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (budget_bound hx coef n) 2)
  exact runs_mono (hN n x) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareIteration
