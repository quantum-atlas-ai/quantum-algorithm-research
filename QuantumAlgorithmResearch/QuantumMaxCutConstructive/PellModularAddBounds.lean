import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Mathlib.Data.Nat.Size
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Input-length bounds for the physical modular-add body. Child constants
are natural numbers, not functions or executions. The source and raw-I/O
budgets retain all machine simulation costs explicitly. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddBounds
abbrev input := PaidNaturalTripleInput.input
abbrev result := PellMeshAddressRecurrence.modularAdd
structure Constants where
 add : ℕ
 compare : ℕ
 subtract : ℕ

def width (n : ℕ) := 4*(1+n)
def callSize (C n : ℕ) := 100*(1+width n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (C*(1+2*width n)^2)+1
def sourceSize (P : Constants) (n : ℕ) := 2000*(1+n)^2+
 1000*(1+width n)^2+callSize P.add n+callSize P.compare n+callSize P.subtract n+
 200*(1+3*width n)^2+20
def sizeBudget (P : Constants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+3*width n)^2

theorem bits_length_mono {a b : ℕ} (h:a ≤ b) : a.bits.length ≤ b.bits.length := by
 rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
 exact Nat.size_le_size h

theorem components (q c a : ℕ) :
 (natBits q).length ≤ (input q c a).length ∧
 (natBits c).length ≤ (input q c a).length ∧
 (natBits a).length ≤ (input q c a).length := by
 simp only [input,PaidNaturalTripleInput.input,List.length_append]
 omega

theorem sum_length (q c a : ℕ) : (natBits (a+c)).length ≤ width (input q c a).length := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length a c
 simp only [width,input,PaidNaturalTripleInput.input,List.length_append,natBits_length]
 omega

theorem result_le_sum (q c a : ℕ) : result q c a ≤ a+c := by
 unfold result PellMeshAddressRecurrence.modularAdd
 split_ifs
 · exact Nat.sub_le _ _
 · exact le_rfl

theorem result_length (q c a : ℕ) : (natBits (result q c a)).length ≤ width (input q c a).length := by
 have h:=bits_length_mono (result_le_sum q c a)
 have hs:=sum_length q c a
 simp only [natBits_length] at hs ⊢
 omega

theorem field_width (q c a : ℕ) :
 (natBits q).length ≤ width (input q c a).length ∧
 (natBits c).length ≤ width (input q c a).length ∧
 (natBits a).length ≤ width (input q c a).length := by
 obtain ⟨hq,hc,ha⟩:=components q c a
 unfold width
 omega

theorem output_length (q c a : ℕ) :
 (natBits q++(natBits c++natBits (result q c a))).length ≤ 3*width (input q c a).length := by
 obtain ⟨hq,hc,_⟩:=field_width q c a
 have ha:=result_length q c a
 simp only [List.length_append]
 omega

theorem binary_call_bound (C n : ℕ) (left right : Bits)
 (hl:left.length ≤ width n) (hr:right.length ≤ width n) :
 PaidBinaryMachineCall.budget left right (C*(1+(left++right).length)^2) ≤ callSize C n := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa using hl) (by simpa using hr)
 have hn:left.length+right.length ≤ 2*width n:=by omega
 have ht:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left hn 1) 2)
 simp only [List.length_append] at ht ⊢
 unfold PaidBinaryMachineCall.budget callSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 have hp:=Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_left hn 1) ht) 2
 exact Nat.add_le_add_right (Nat.add_le_add hh (Nat.mul_le_mul_left 10050 hp)) 1

theorem copy_bound (n : ℕ) (word : Bits) (h:word.length ≤ width n) :
 PaidWordCopy.budget word ≤ 100*(1+width n)^2 :=
 (PaidWordCopy.budget_bound word).trans
  (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2))


def sourceBudget (q c a tA tC tS : ℕ) :=
 PaidNaturalTripleInput.budget q c a+PaidWordCopy.budget (natBits c)+
 PaidWordCopy.budget (natBits q)+PaidWordCopy.budget (natBits (a+c))+
 PaidWordCopy.budget (natBits q)+
 PaidBinaryMachineCall.budget (natBits a) (natBits c) tA+
 PaidBinaryMachineCall.budget (natBits q) (natBits (a+c)) tC+
 PaidBinaryMachineCall.budget (natBits (a+c)) (natBits q) tS+20+
 PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits (result q c a)) []+1

theorem sourceBudget_bound (P : Constants) (q c a : ℕ) :
 sourceBudget q c a
  (P.add*(1+(natBits a++natBits c).length)^2)
  (P.compare*(1+(natBits q++natBits (a+c)).length)^2)
  (P.subtract*(1+(natBits (a+c)++natBits q).length)^2) ≤ sourceSize P (input q c a).length := by
 let n:=(input q c a).length
 obtain ⟨hq,hc,ha⟩:=field_width q c a
 have hs:=sum_length q c a
 have ho:=result_length q c a
 change _ ≤ width n at hq hc ha hs ho
 have ht:=PaidNaturalTripleInput.budget_bound q c a
 have h1:=copy_bound n (natBits c) hc
 have h2:=copy_bound n (natBits q) hq
 have h3:=copy_bound n (natBits (a+c)) hs
 have hA:=binary_call_bound P.add n (natBits a) (natBits c) ha hc
 have hC:=binary_call_bound P.compare n (natBits q) (natBits (a+c)) hq hs
 have hS:=binary_call_bound P.subtract n (natBits (a+c)) (natBits q) hs hq
 have hpack:PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits (result q c a)) [] ≤
  200*(1+3*width n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
 unfold sourceBudget sourceSize
 change _ ≤ 2000*(1+n)^2+1000*(1+width n)^2+
  callSize P.add n+callSize P.compare n+callSize P.subtract n+200*(1+3*width n)^2+20
 change PaidNaturalTripleInput.budget q c a ≤ 2000*(1+n)^2 at ht
 have hp:0 < (1+width n)^2:=by positivity
 omega

theorem compiler_fee_bound (P : Constants) (q c a clock : ℕ)
 (hc:clock ≤ sourceSize P (input q c a).length) :
 (1+(input q c a).length)^2+clock+
  (1+(natBits q++(natBits c++natBits (result q c a))).length)^2 ≤ sizeBudget P (input q c a).length := by
 have ho:=output_length q c a
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 unfold sizeBudget
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 unfold sizeBudget sourceSize callSize width Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddBounds
