import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanBounds
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Complete coarse costs of the physical pending-preserving scan body.
Bounds use its whole input length and the numerical Pell denominator. They do
not supply a score producer, an initializer, or an iteration count. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanCost

def childWidth (n : ℕ) : ℕ := 10*(1+n)
def recordWidth (n q : ℕ) : ℕ := PaidScoredRecordUpdate.comboWidth (childWidth n) q
def outputWidth (n q : ℕ) : ℕ := 10*(1+n)+recordWidth n q
def updateTime (P : PaidScoredRecordUpdate.Constants) (C n q : ℕ) : ℕ :=
 C*PaidScoredRecordUpdate.sizeBudget P (childWidth n) q
def sourceSize (P : PaidScoredRecordUpdate.Constants) (C n q : ℕ) : ℕ :=
 10000000*(1+n)^3+1000000*(1+outputWidth n q)^3+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (childWidth n) (updateTime P C n q)
def sizeBudget (P : PaidScoredRecordUpdate.Constants) (C n q : ℕ) : ℕ :=
 (1+n)^2+sourceSize P C n q+(1+outputWidth n q)^2

theorem empty_output_width (n q : ℕ) : n ≤ outputWidth n q := by
 unfold outputWidth
 omega

theorem output_length_bound (Aword : Bits) (k : ℕ) (out tail : Bits) {n q : ℕ}
 (ha : Aword.length ≤ n) (hk : (natBits k).length ≤ n) (ht : tail.length ≤ n)
 (ho : out.length ≤ recordWidth n q) :
 (PaidPellScanStatePack.outputWord Aword (natBits k) out tail).length ≤ outputWidth n q := by
 have h:=PaidPellScanStatePack.output_length_bound Aword (natBits k) out tail
 unfold outputWidth
 omega

private theorem empty_lengths (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 let n:=(PaidPellScoredScanStep.input Aword k u x []).length
 Aword.length ≤ n ∧ (natBits k).length ≤ n ∧
 (PaidPellScoredScanStep.recordWord u x).length ≤ n ∧
 u.length+(RedundantGridTable.encode x).length ≤ n := by
 simp only [PaidPellScoredScanStep.input,PaidPellScanStateInput.input,
  PaidScoredRecordInput.input,PaidPellScoredScanStep.recordWord,framed,
  List.length_append,List.length_nil]
 omega

theorem budgetEmpty_bound (P : PaidScoredRecordUpdate.Constants) (C : ℕ)
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) {q : ℕ} :
 PaidPellScoredScanStep.budgetEmpty Aword k u x ≤
 sourceSize P C (PaidPellScoredScanStep.input Aword k u x []).length q := by
 let n:=(PaidPellScoredScanStep.input Aword k u x []).length
 obtain ⟨ha,hk,hr,hux⟩:=empty_lengths Aword k u x
 have hf : PaidPellScanStateInput.budget Aword k u x []=200000*(1+n)^3 := rfl
 have hp : PaidFramedPairPack.budget u (RedundantGridTable.encode x) ≤100000*(1+n)^3 := by
  unfold PaidFramedPairPack.budget
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
 have hreuse : 40*(1+(PaidPellScoredScanStep.recordWord u x).length)^2 ≤40*(1+n)^2 := by gcongr
 have hs : PaidPellScanStatePack.budget Aword (natBits k)
  (PaidPellScoredScanStep.recordWord u x) [] ≤100000*(1+outputWidth n q)^3 := by
  unfold PaidPellScanStatePack.budget PaidPellScanStatePack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold outputWidth
  omega
 have h23 : (1+n)^2 ≤ (1+n)^3 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 1 ≤ (1+n)^3 := Nat.one_le_pow 3 _ (by omega)
 unfold PaidPellScoredScanStep.budgetEmpty
 rw [hf]
 change _ ≤10000000*(1+n)^3+1000000*(1+outputWidth n q)^3+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (childWidth n) (updateTime P C n q)
 omega

theorem budgetCons_bound (P : PaidScoredRecordUpdate.Constants) (C : ℕ)
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (r s t : ℕ) (b : Bool) (tail out : Bits) {q : ℕ}
 (ho : out.length ≤ recordWidth
  (PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)).length q) :
 let n:=(PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)).length
 PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out (updateTime P C n q)
  ≤ sourceSize P C n q := by
 let n:=(PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)).length
 change out.length ≤ recordWidth n q at ho
 have hl:=PellScoredScanBounds.component_lengths Aword k u x r s t b tail
 have hnorm : (framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
  PaidPellTokenInput.input r s t b tail).length=n := by
  simp only [n,PaidPellScoredScanStep.input,PaidPellScanStateInput.input,
   PaidScoredRecordInput.input,List.append_assoc]
 rw [hnorm] at hl
 obtain ⟨ha,hk,hr,htoken,htail,hrst⟩:=hl
 have hux : u.length+(RedundantGridTable.encode x).length ≤ n := by
  simp only [framed,List.length_append] at hr
  omega
 have hc : ((PaidPellScoredScanStep.recordWord u x)++
  PaidPellScoredScanStep.currentInput Aword k r s t b).length ≤childWidth n := by
  have h:=PellScoredScanBounds.child_input_length Aword k u x r s t b tail
  rw [hnorm] at h
  simpa only [PaidPellScoredScanStep.recordWord,PaidPellScoredScanStep.currentInput,
   PaidIndexedScoreInputPack.outputWord,childWidth,List.append_assoc] using h
 have hc_parts : (PaidPellScoredScanStep.recordWord u x).length ≤childWidth n ∧
  (PaidPellScoredScanStep.currentInput Aword k r s t b).length ≤childWidth n := by
  simp only [List.length_append] at hc
  omega
 have hf : PaidPellScanStateInput.budget Aword k u x (PaidPellTokenInput.input r s t b tail)=
  200000*(1+n)^3 := rfl
 have hp : PaidFramedPairPack.budget u (RedundantGridTable.encode x) ≤100000*(1+n)^3 := by
  unfold PaidFramedPairPack.budget
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
 have hbridge : 40*(1+(PaidPellTokenInput.input r s t b tail).length)^2 ≤40*(1+n)^2 := by gcongr
 have htokenfee : PaidPellTokenInput.budget r s t b tail ≤50000*(1+n)^2 := by
  exact (PaidPellTokenInput.budget_bound r s t b tail).trans (by gcongr)
 have hcopyA : PaidWordCopy.budget Aword ≤100*(1+n)^2 :=
  (PaidWordCopy.budget_bound Aword).trans (by gcongr)
 have hcopyK : PaidWordCopy.budget (natBits k) ≤100*(1+n)^2 :=
  (PaidWordCopy.budget_bound (natBits k)).trans (by gcongr)
 have hinput : PaidIndexedScoreInputPack.budget Aword (natBits k)
  (PaidPellTokenInput.rstWord r s t) [b] ≤3200*(1+n)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_singleton]
  have hsum : 1+Aword.length+(natBits k).length+
   (PaidPellTokenInput.rstWord r s t).length+1 ≤4*(1+n) := by omega
  calc
   _ ≤200*(4*(1+n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)
   _ =3200*(1+n)^2 := by ring
 have hhand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (PaidPellScoredScanStep.recordWord u x).reverse
  (PaidPellScoredScanStep.currentInput Aword k r s t b).reverse
  (by simpa only [List.length_reverse] using hc_parts.1)
  (by simpa only [List.length_reverse] using hc_parts.2)
 have hraw : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  ((PaidPellScoredScanStep.recordWord u x).length+
   (PaidPellScoredScanStep.currentInput Aword k r s t b).length)
  (updateTime P C n q) ≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (childWidth n) (updateTime P C n q) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  have hlen : (PaidPellScoredScanStep.recordWord u x).length+
      (PaidPellScoredScanStep.currentInput Aword k r s t b).length ≤ childWidth n := by
    simpa only [List.length_append] using hc
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_left hlen 1) _
 have hwidth : 1+childWidth n ≤11*(1+n) := by unfold childWidth;omega
 have hhand_small : 100*(1+childWidth n)^2 ≤12100*(1+n)^2 := by
  calc
   _ ≤100*(11*(1+n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 2)
   _ =12100*(1+n)^2 := by ring
 have hcall : PaidBinaryMachineCall.budget (PaidPellScoredScanStep.recordWord u x)
  (PaidPellScoredScanStep.currentInput Aword k r s t b) (updateTime P C n q) ≤
  12100*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (childWidth n) (updateTime P C n q)+1 := by
  unfold PaidBinaryMachineCall.budget
  omega
 have hpack : PaidPellScanStatePack.budget Aword (natBits k) out tail
  ≤100000*(1+outputWidth n q)^3 := by
  unfold PaidPellScanStatePack.budget PaidPellScanStatePack.sizeBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold outputWidth
  omega
 have h23 : (1+n)^2 ≤ (1+n)^3 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 1 ≤ (1+n)^3 := Nat.one_le_pow 3 _ (by omega)
 change PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out
  (updateTime P C n q) ≤ sourceSize P C n q
 unfold PaidPellScoredScanStep.budgetCons
 rw [hf]
 change _ ≤10000000*(1+n)^3+1000000*(1+outputWidth n q)^3+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (childWidth n) (updateTime P C n q)
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanCost
