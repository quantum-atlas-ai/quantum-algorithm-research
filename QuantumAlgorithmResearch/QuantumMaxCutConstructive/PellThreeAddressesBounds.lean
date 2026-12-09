import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! All costs of the three actual mesh calls in original Z(t),Y(s),Z(r) order.
The parameter m is the numerical sum of input coordinates; no logarithmic
runtime claim is made for the repeated modular-add loops. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesBounds
structure Constants where
 address : PellMeshColdBounds.Constants
 addressCoef : ℕ

def tailWord (r s t : ℕ) := natBits r++(natBits s++natBits t)
def input (k r s t : ℕ) := natBits k++tailWord r s t
def output (k r s t : ℕ) := natBits (PellGateParameters.meshIndex k t)++
 (natBits (PellGateParameters.meshIndex k s)++natBits (PellGateParameters.meshIndex k r))
abbrev width := PellMeshColdBounds.width

theorem address_budget_mono (P : PellMeshColdBounds.Constants) (q : ℕ)
 {n N a b : ℕ} (hn:n ≤ N) (ha:a ≤ b) :
 PellMeshAddressResources.budget P n q a ≤ PellMeshAddressResources.budget P N q b := by
 have hl : PaidPellModularAddIteration.sizeBudget P.loop P.bodyCoef (1+2*width q) a ≤
  PaidPellModularAddIteration.sizeBudget P.loop P.bodyCoef (1+2*width q) b := by
  unfold PaidPellModularAddIteration.sizeBudget PaidPellModularAddIteration.budgetBase
  gcongr
 unfold PellMeshAddressResources.budget PellMeshColdBounds.sizeBudget PellMeshColdBounds.sourceSize
  PellMeshColdBounds.prepareTime PellMeshColdBounds.loopTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

def addressTime (P : Constants) (n q m : ℕ) := P.addressCoef*PellMeshAddressResources.budget P.address n q m
def binarySize (n time : ℕ) := 100*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*n) time+1
def sourceSize (P : Constants) (n q m : ℕ) := 10000*(1+n)^2+
 3*binarySize n (addressTime P n q m)+200*(1+3*width q)^2+100
def sizeBudget (P : Constants) (n q m : ℕ) :=
 (1+n)^2+sourceSize P n q m+(1+3*width q)^2

theorem input_components (k r s t : ℕ) :
 (natBits k).length ≤ (input k r s t).length ∧
 (tailWord r s t).length ≤ (input k r s t).length ∧
 (natBits r).length ≤ (input k r s t).length ∧
 (natBits s).length ≤ (input k r s t).length ∧
 (natBits t).length ≤ (input k r s t).length ∧
 (natBits k++natBits r).length ≤ (input k r s t).length ∧
 (natBits k++natBits s).length ≤ (input k r s t).length ∧
 (natBits k++natBits t).length ≤ (input k r s t).length := by
 simp only [input,tailWord,List.length_append]
 omega

theorem address_width (k x : ℕ) : (natBits (PellGateParameters.meshIndex k x)).length ≤
 width (PellGateParameters.denominator k) := by
 have hm:=PellGateParameters.meshIndex_lt k x
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (PellGateParameters.meshIndex k x)
 simp only [natBits_length,width,PellMeshCoefficientBounds.width]
 omega

theorem output_length (k r s t : ℕ) : (output k r s t).length ≤ 3*width (PellGateParameters.denominator k) := by
 have hr:=address_width k r
 have hs:=address_width k s
 have ht:=address_width k t
 simp only [output,List.length_append]
 omega

theorem binary_budget_bound (n time : ℕ) (left right : Bits) (hl:left.length ≤ n) (hr:right.length ≤ n) :
 PaidBinaryMachineCall.budget left right time ≤ binarySize n time := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa using hl) (by simpa using hr)
 have hc:=PellMeshCoefficientBounds.raw_budget_mono (by omega : left.length+right.length ≤ 2*n) (le_refl time)
 unfold PaidBinaryMachineCall.budget binarySize
 exact Nat.add_le_add_right (Nat.add_le_add hh hc) 1

def sourceBudget (k r s t tR tS tT : ℕ) :=
 PaidPellPrecisionParity.budget k (tailWord r s t)+20+PaidNaturalTripleInput.budget r s t+
 3*PaidWordCopy.budget (natBits k)+
 PaidBinaryMachineCall.budget (natBits k) (natBits r) tR+
 PaidBinaryMachineCall.budget (natBits k) (natBits s) tS+
 PaidBinaryMachineCall.budget (natBits k) (natBits t) tT+
 ((natBits k).length^2+3*(natBits k).length+3)+
 PaidIndexedScoreInputPack.budget (natBits (PellGateParameters.meshIndex k t))
  (natBits (PellGateParameters.meshIndex k s)) (natBits (PellGateParameters.meshIndex k r)) []+1

theorem sourceBudget_bound (P : Constants) (k r s t : ℕ) :
 let n:=(input k r s t).length
 let q:=PellGateParameters.denominator k
 let m:=r+s+t
 sourceBudget k r s t (addressTime P n q m) (addressTime P n q m) (addressTime P n q m) ≤ sourceSize P n q m := by
 let n:=(input k r s t).length
 let q:=PellGateParameters.denominator k
 let m:=r+s+t
 obtain ⟨hk,htail,hr,hs,ht,_,_,_⟩:=input_components k r s t
 change _ ≤ n at hk htail hr hs ht
 have hp:=PaidPellPrecisionParity.budget_bound k (tailWord r s t)
 change PaidPellPrecisionParity.budget k (tailWord r s t) ≤ 1000*(1+n)^2 at hp
 have htr:=PaidNaturalTripleInput.budget_bound r s t
 have htr2:=Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left (Nat.add_le_add_left htail 1) 2)
 have hcopy:PaidWordCopy.budget (natBits k) ≤ 100*(1+n)^2 :=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2))
 have hR:=binary_budget_bound n (addressTime P n q m) (natBits k) (natBits r) hk hr
 have hS:=binary_budget_bound n (addressTime P n q m) (natBits k) (natBits s) hk hs
 have hT:=binary_budget_bound n (addressTime P n q m) (natBits k) (natBits t) hk ht
 have hd2:=Nat.pow_le_pow_left hk 2
 have hd:(natBits k).length^2+3*(natBits k).length+3 ≤ 100*(1+n)^2:=by
  nlinarith only [hk,hd2,Nat.zero_le n]
 have ha:=address_width k t
 have hb:=address_width k s
 have hc:=address_width k r
 have hpack:PaidIndexedScoreInputPack.budget (natBits (PellGateParameters.meshIndex k t))
   (natBits (PellGateParameters.meshIndex k s)) (natBits (PellGateParameters.meshIndex k r)) [] ≤ 200*(1+3*width q)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  dsimp only [q] at *
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
 unfold sourceBudget sourceSize
 change _ ≤ 10000*(1+n)^2+3*binarySize n (addressTime P n q m)+200*(1+3*width q)^2+100
 change PaidNaturalTripleInput.budget r s t ≤ 2000*(1+(tailWord r s t).length)^2 at htr
 dsimp only [n,q,m] at *
 omega

theorem compiler_fee_bound (P : Constants) (k r s t clock : ℕ)
 (hc:clock ≤ sourceSize P (input k r s t).length (PellGateParameters.denominator k) (r+s+t)) :
 (1+(input k r s t).length)^2+clock+(1+(output k r s t).length)^2 ≤
 sizeBudget P (input k r s t).length (PellGateParameters.denominator k) (r+s+t) := by
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length k r s t) 1) 2
 unfold sizeBudget
 omega

theorem sizeBudget_mono (P : Constants) (q : ℕ) {n N a b : ℕ} (hn:n ≤ N) (ha:a ≤ b) :
 sizeBudget P n q a ≤ sizeBudget P N q b := by
 have hA:addressTime P n q a ≤ addressTime P N q b:=
  Nat.mul_le_mul_left P.addressCoef (address_budget_mono P.address q hn ha)
 unfold sizeBudget sourceSize binarySize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesBounds
