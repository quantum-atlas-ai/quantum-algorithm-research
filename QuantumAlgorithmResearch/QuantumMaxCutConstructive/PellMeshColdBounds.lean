import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAddIteration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! All cold address-state fees in the original k/r input length and numerical
Pell denominator/count. Preparing the coefficient and frame is charged before
running the actual modular-add loop. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdBounds
structure Constants where
 coefficient : PellMeshCoefficientBounds.Constants
 coefficientCoef : ℕ
 prepareCoef : ℕ
 loop : PellModularAddBounds.Constants
 bodyCoef : ℕ
 loopCoef : ℕ

abbrev width := PellMeshCoefficientBounds.width
def input (k r : ℕ) := natBits k++natBits r
def coefficientWord (k : ℕ) := natBits (PellGateParameters.denominator k)++natBits (PellMeshAddressRecurrence.coefficient k)
def tripleWord (k : ℕ) := natBits (PellGateParameters.denominator k)++
 (natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)
def prepWord (k r : ℕ) := natBits r++coefficientWord k
def loopWord (k r : ℕ) := natBits r++framed (tripleWord k)
def output (k r : ℕ) := natBits (PellGateParameters.denominator k)++
 (natBits (PellMeshAddressRecurrence.coefficient k)++natBits (PellGateParameters.meshIndex k r))
def coefficientTime (P : Constants) (q : ℕ) := P.coefficientCoef*PellMeshCoefficientBounds.sizeBudget P.coefficient q
def prepareTime (P : Constants) (n q : ℕ) := P.prepareCoef*(1+n+2*width q)^3
def loopTime (P : Constants) (q r : ℕ) := P.loopCoef*
 PaidPellModularAddIteration.sizeBudget P.loop P.bodyCoef (1+2*width q) r
def sourceSize (P : Constants) (n q r : ℕ) := 1000*(1+n)^2+20+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coefficientTime P q)+200*(1+n+2*width q)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (n+2*width q) (prepareTime P n q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (n+6*width q+4) (loopTime P q r)+1
def sizeBudget (P : Constants) (n q r : ℕ) :=
 (1+n)^2+sourceSize P n q r+(1+3*width q)^2

theorem original_components (k r : ℕ) :
 (natBits k).length ≤ (input k r).length ∧ (natBits r).length ≤ (input k r).length := by
 simp only [input,List.length_append]
 omega

theorem coefficient_length (k : ℕ) : (coefficientWord k).length ≤ 2*width (PellGateParameters.denominator k) :=
 PellMeshCoefficientBounds.output_length k

theorem triple_length (k : ℕ) : (tripleWord k).length ≤ 1+2*width (PellGateParameters.denominator k) := by
 have h:=coefficient_length k
 have hz:(natBits 0).length=1:=by decide
 simp only [tripleWord,coefficientWord,List.length_append,hz] at *
 omega

theorem prep_length (k r : ℕ) : (prepWord k r).length ≤ (input k r).length+2*width (PellGateParameters.denominator k) := by
 have h:=coefficient_length k
 have hr:=(original_components k r).2
 simp only [prepWord,List.length_append]
 omega

theorem loop_length (k r : ℕ) : (loopWord k r).length ≤ (input k r).length+6*width (PellGateParameters.denominator k)+4 := by
 have ht:=triple_length k
 have hr:=(original_components k r).2
 have hf:=PaidFramedPairPack.framed_length_bound (tripleWord k)
 simp only [loopWord,List.length_append]
 omega

theorem output_length (k r : ℕ) : (output k r).length ≤ 3*width (PellGateParameters.denominator k) := by
 obtain ⟨_,_,_,hq,_,hc⟩:=PellMeshCoefficientBounds.component_widths k
 change (natBits (PellGateParameters.denominator k)).length ≤ width (PellGateParameters.denominator k) at hq
 change (natBits (PellMeshAddressRecurrence.coefficient k)).length ≤ width (PellGateParameters.denominator k) at hc
 have hm:=PellGateParameters.meshIndex_lt k r
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (PellGateParameters.meshIndex k r)
 have hi:(natBits (PellGateParameters.meshIndex k r)).length ≤ width (PellGateParameters.denominator k) := by
  simp only [natBits_length,PellMeshCoefficientBounds.width]
  omega
 simp only [output,List.length_append]
 omega

theorem loop_size_mono (P : PellModularAddBounds.Constants) (C r : ℕ)
 {m n : ℕ} (h:m ≤ n) :
 PaidPellModularAddIteration.sizeBudget P C m r ≤ PaidPellModularAddIteration.sizeBudget P C n r := by
 have hw:=PellModularAddBounds.sizeBudget_mono P (Nat.mul_le_mul_left 3 h)
 unfold PaidPellModularAddIteration.sizeBudget PaidPellModularAddIteration.budgetBase PaidPellModularAddIteration.cap
 gcongr


def sourceBudget (k r tC tF tL : ℕ) := PaidPellPrecisionParity.budget k (natBits r)+20+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tC+
 PaidIndexedScoreInputPack.budget (natBits r) (coefficientWord k) [] []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (prepWord k r).length tF+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (loopWord k r).length tL+1

theorem sourceBudget_bound (P : Constants) (k r : ℕ) :
 sourceBudget k r (coefficientTime P (PellGateParameters.denominator k))
  (prepareTime P (input k r).length (PellGateParameters.denominator k))
  (loopTime P (PellGateParameters.denominator k) r) ≤
 sourceSize P (input k r).length (PellGateParameters.denominator k) r := by
 let n:=(input k r).length
 let q:=PellGateParameters.denominator k
 obtain ⟨hk,hr⟩:=original_components k r
 have hw:=coefficient_length k
 have hprep:=prep_length k r
 have hloop:=loop_length k r
 have hpar:=PaidPellPrecisionParity.budget_bound k (natBits r)
 change PaidPellPrecisionParity.budget k (natBits r) ≤ 1000*(1+n)^2 at hpar
 have hC:=PellMeshCoefficientBounds.raw_budget_mono hk (le_refl (coefficientTime P q))
 have hF:=PellMeshCoefficientBounds.raw_budget_mono hprep (le_refl (prepareTime P n q))
 have hL:=PellMeshCoefficientBounds.raw_budget_mono hloop (le_refl (loopTime P q r))
 have hpack:PaidIndexedScoreInputPack.budget (natBits r) (coefficientWord k) [] [] ≤
  200*(1+n+2*width q)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  dsimp only [n,q] at *
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
 unfold sourceBudget sourceSize
 dsimp only [n,q] at *
 omega

theorem compiler_fee_bound (P : Constants) (k r clock : ℕ)
 (hc:clock ≤ sourceSize P (input k r).length (PellGateParameters.denominator k) r) :
 (1+(input k r).length)^2+clock+(1+(output k r).length)^2 ≤
 sizeBudget P (input k r).length (PellGateParameters.denominator k) r := by
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length k r) 1) 2
 unfold sizeBudget
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdBounds
