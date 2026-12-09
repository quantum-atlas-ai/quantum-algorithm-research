import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmeticModel
import Mathlib.Tactic
/-! The arithmetic programs' actual paid reversal and canonicalization suffix.
The decoder and Nat.bits below specify values; each runtime transition is a
single-bit pop or push from the existing finite program tables. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- The mathematical list decoder agrees with the canonical Nat representation. -/
theorem binary_lsb_value_bits (n : ℕ) : binaryLSBValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [binaryLSBValue]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [binaryLSBValue,ih,Nat.bit,Nat.add_comm]

/-- Concatenation places the second input above every bit of the first. -/
theorem binary_lsb_value_append (xs ys : List Bool) :
    binaryLSBValue (xs++ys) = binaryLSBValue xs + 2^xs.length * binaryLSBValue ys := by
  induction xs with
  | nil => simp [binaryLSBValue]
  | cons b xs ih =>
    simp only [List.cons_append,binaryLSBValue,ih,List.length_cons,pow_succ]
    ring

/-- Appending a high one certifies a nonzero canonical leading digit. -/
theorem binary_lsb_value_append_true (xs : List Bool) :
    binaryLSBValue (xs++[true]) = binaryLSBValue xs + 2^xs.length := by
  rw [binary_lsb_value_append]
  simp [binaryLSBValue]

/-- Arbitrary high zero padding is permitted in the input representation. -/
theorem binary_lsb_value_lt_pow_length (xs : List Bool) :
    binaryLSBValue xs < 2^xs.length := by
  induction xs with
  | nil => simp [binaryLSBValue]
  | cons b xs ih =>
    simp only [binaryLSBValue,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- A list ending in a high one is exactly the canonical bit representation
of its decoded value; no restriction is imposed on the lower bits. -/
theorem binary_lsb_bits_append_true (xs : List Bool) :
    (binaryLSBValue (xs++[true])).bits = xs++[true] := by
  induction xs with
  | nil => simp [binaryLSBValue]
  | cons b xs ih =>
    have hp : 0 < binaryLSBValue (xs++[true]) := by
      rw [binary_lsb_value_append_true]
      positivity
    cases b with
    | false =>
      simp only [List.cons_append,binaryLSBValue,Bool.toNat_false,Nat.zero_add]
      rw [Nat.bit0_bits _ hp.ne',ih]
    | true =>
      simp only [List.cons_append,binaryLSBValue,Bool.toNat_true]
      rw [Nat.add_comm 1, Nat.bit1_bits,ih]

private def canonicalCfg (pc : Fin 18) (z out : List Bool) : BitStackConfig 18 4 :=
  ⟨pc, ![[],[],z,out]⟩

private theorem canonical_update2 (z out tail : List Bool) :
    Function.update ![[],[],z,out] (2 : Fin 4) tail = ![[],[],tail,out] := by
  funext i; fin_cases i <;> simp
private theorem canonical_update3 (z out tail : List Bool) :
    Function.update ![[],[],z,out] (3 : Fin 4) tail = ![[],[],z,tail] := by
  funext i; fin_cases i <;> simp

private theorem canonical_run_add (sub : Bool) (m n : ℕ) (x : BitStackConfig 18 4) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) (m+n) x =
      bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) m
        (bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) n x) :=
  Function.iterate_add_apply _ m n x

private theorem canonical_reverse_nil (sub : Bool) (out : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) 1
      (canonicalCfg 14 [] out) = canonicalCfg 17 [] out := by
  cases sub <;> simp [bitStackRun,canonicalCfg,bitStackStep,
    binaryStackAddProgram,binaryStackSubProgram]

private theorem canonical_reverse_cons (sub b : Bool) (z out : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) 2
      (canonicalCfg 14 (b::z) out) = canonicalCfg 14 z (b::out) := by
  cases sub <;> cases b <;>
    simp [bitStackRun,Function.iterate_succ_apply,canonicalCfg,bitStackStep,
      binaryStackAddProgram,binaryStackSubProgram,canonical_update2,canonical_update3]

private theorem canonical_reverse_run (sub : Bool) (z out : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram)
      (2*z.length+1) (canonicalCfg 14 z out) = canonicalCfg 17 [] (z.reverse++out) := by
  induction z generalizing out with
  | nil => simpa using canonical_reverse_nil sub out
  | cons b z ih =>
    have ht : 2*(b::z).length+1 = (2*z.length+1)+2 := by simp; omega
    rw [ht,canonical_run_add,canonical_reverse_cons,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem canonical_trim_nil (sub : Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) 1
      (canonicalCfg 13 [] []) = canonicalCfg 17 [] [] := by
  cases sub <;> simp [bitStackRun,canonicalCfg,bitStackStep,
    binaryStackAddProgram,binaryStackSubProgram]

private theorem canonical_trim_false (sub : Bool) (z : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) 1
      (canonicalCfg 13 (false::z) []) = canonicalCfg 13 z [] := by
  cases sub <;> simp [bitStackRun,canonicalCfg,bitStackStep,
    binaryStackAddProgram,binaryStackSubProgram,canonical_update2]

private theorem canonical_trim_true (sub : Bool) (z : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram) 2
      (canonicalCfg 13 (true::z) []) = canonicalCfg 14 z [true] := by
  cases sub <;> simp [bitStackRun,Function.iterate_succ_apply,canonicalCfg,bitStackStep,
    binaryStackAddProgram,binaryStackSubProgram,canonical_update2,canonical_update3]

/-- The common arithmetic suffix physically removes high zeros and reverses
scratch into the output stack, clearing scratch, within the paid budget. -/
theorem binary_stack_canonicalize (sub : Bool) (z : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram)
      (2*z.length+1) (⟨13, ![[],[],z,[]]⟩ : BitStackConfig 18 4) =
      binaryStackArithmeticOutput (binaryLSBValue z.reverse) := by
  change bitStackRun _ (2*z.length+1) (canonicalCfg 13 z []) = _
  induction z with
  | nil =>
    simpa [binaryStackArithmeticOutput,canonicalCfg,binaryLSBValue] using canonical_trim_nil sub
  | cons b z ih =>
    cases b with
    | false =>
      have ht : 2*(false::z).length+1 = 1+((2*z.length+1)+1) := by simp; omega
      rw [ht,canonical_run_add,canonical_run_add,canonical_trim_false,ih]
      have hv : binaryLSBValue (false::z).reverse = binaryLSBValue z.reverse := by
        rw [List.reverse_cons,binary_lsb_value_append]
        simp [binaryLSBValue]
      rw [hv]
      cases sub <;> rfl
    | true =>
      have ht : 2*(true::z).length+1 = (2*z.length+1)+2 := by simp; omega
      rw [ht,canonical_run_add,canonical_trim_true,canonical_reverse_run]
      simp only [List.reverse_cons,binaryStackArithmeticOutput,binary_lsb_bits_append_true]
      rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling
