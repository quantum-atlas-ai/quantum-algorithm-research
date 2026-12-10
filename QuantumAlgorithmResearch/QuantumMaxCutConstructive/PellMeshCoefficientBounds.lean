import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Pure numerical-denominator bounds for computing the original Pell mesh
coefficient. All constants are naturals and all raw simulations remain paid.
The budget is polynomial in the numerical denominator, not its bit length. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientBounds
structure Constants where
 H : ℕ
 pair : ℕ
 first : ℕ
 second : ℕ
 add : ℕ
 subtract : ℕ

def width (q : ℕ) := 20*(1+q)
def pairTime (P : Constants) (q : ℕ) := P.pair*(PellRuntimeData.sizeBase P.H q)^2
def projectionTime (C q : ℕ) := C*(1+width q)^2
def arithmeticTime (C q : ℕ) := C*(1+2*width q)^2
def rawSize (C q : ℕ) := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width q) (projectionTime C q)
def binarySize (C q : ℕ) := 100*(1+width q)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width q) (arithmeticTime C q)+1
def sourceSize (P : Constants) (q : ℕ) := 10000*(1+width q)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width q) (pairTime P q)+rawSize P.first q+rawSize P.second q+
 binarySize P.add q+binarySize P.subtract q+binarySize P.subtract q+
 200*(1+2*width q)^2+100
def sizeBudget (P : Constants) (q : ℕ) :=
 (1+width q)^2+sourceSize P q+(1+2*width q)^2

abbrev numerator := PellGateParameters.numerator
abbrev denominator := PellGateParameters.denominator
abbrev coefficient := PellMeshAddressRecurrence.coefficient

theorem index_le_denominator (k : ℕ) : k ≤ denominator k := by
 have h:=PellGateParameters.denominator_ge_index k
 change k+1 ≤ denominator k at h
 omega

theorem sizeBase_mono (H : ℕ) {m n : ℕ} (h:m ≤ n) :
 PellRuntimeData.sizeBase H m ≤ PellRuntimeData.sizeBase H n := by
 dsimp only [PellRuntimeData.sizeBase,PellRuntimeData.width]
 gcongr

theorem pair_time_bound (P : Constants) (k : ℕ) :
 P.pair*(PellRuntimeData.sizeBase P.H k)^2 ≤ pairTime P (denominator k) :=
 Nat.mul_le_mul_left P.pair (Nat.pow_le_pow_left (sizeBase_mono P.H (index_le_denominator k)) 2)

theorem component_widths (k : ℕ) :
 (natBits k).length ≤ width (denominator k) ∧
 (natBits (numerator k)++natBits (denominator k)).length ≤ width (denominator k) ∧
 (natBits (numerator k)).length ≤ width (denominator k) ∧
 (natBits (denominator k)).length ≤ width (denominator k) ∧
 (natBits (2*denominator k)).length ≤ width (denominator k) ∧
 (natBits (coefficient k)).length ≤ width (denominator k) := by
 have hk:=index_le_denominator k
 have hr:=PellGateParameters.positive_and_range k
 have hc:=PellMeshAddressRecurrence.coefficient_le_denominator k
 change 0<denominator k ∧ denominator k ≤ numerator k ∧ numerator k<2*denominator k at hr
 change coefficient k ≤ denominator k at hc
 have hb0:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le k
 have hb1:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (numerator k)
 have hb2:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (denominator k)
 have hb3:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (2*denominator k)
 have hb4:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (coefficient k)
 have hp:=PellRuntimeData.encode_pair_length k
 change (natBits (numerator k)++natBits (denominator k)).length ≤ 8*k+6 at hp
 simp only [natBits_length,List.length_append] at hp ⊢
 unfold width
 omega

theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem projection_time_bound (C q : ℕ) (word : Bits) (h:word.length ≤ width q) :
 C*(1+word.length)^2 ≤ projectionTime C q :=
 Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2)

theorem arithmetic_time_bound (C q : ℕ) (left right : Bits)
 (hl:left.length ≤ width q) (hr:right.length ≤ width q) :
 C*(1+(left++right).length)^2 ≤ arithmeticTime C q := by
 simp only [List.length_append]
 exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by unfold width at *; omega) 2)

theorem copy_bound (q : ℕ) (word : Bits) (h:word.length ≤ width q) :
 PaidWordCopy.budget word ≤ 100*(1+width q)^2 :=
 (PaidWordCopy.budget_bound word).trans
  (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2))

theorem binary_budget_bound (C q : ℕ) (left right : Bits)
 (hl:left.length ≤ width q) (hr:right.length ≤ width q) :
 PaidBinaryMachineCall.budget left right (arithmeticTime C q) ≤ binarySize C q := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa using hl) (by simpa using hr)
 have hlen:left.length+right.length ≤ 2*width q:=by omega
 have hc:=raw_budget_mono hlen (le_refl (arithmeticTime C q))
 unfold PaidBinaryMachineCall.budget binarySize
 exact Nat.add_le_add_right (Nat.add_le_add hh hc) 1

theorem output_length (k : ℕ) :
 (natBits (denominator k)++natBits (coefficient k)).length ≤ 2*width (denominator k) := by
 obtain ⟨_,_,_,hq,_,hc⟩:=component_widths k
 simp only [List.length_append]
 omega


def sourceBudget (k tPair tFirst tSecond tAdd tSE tSO : ℕ) :=
 PaidPellPrecisionParity.budget k []+
 PaidWordCopy.budget (natBits (numerator k)++natBits (denominator k))+
 3*PaidWordCopy.budget (natBits (denominator k))+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tPair+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (numerator k)++natBits (denominator k)).length tFirst+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (numerator k)++natBits (denominator k)).length tSecond+
 PaidBinaryMachineCall.budget (natBits (denominator k)) (natBits (denominator k)) tAdd+
 PaidBinaryMachineCall.budget (natBits (2*denominator k)) (natBits (numerator k)) tSE+
 PaidBinaryMachineCall.budget (natBits (numerator k)) (natBits (denominator k)) tSO+20+
 PaidIndexedScoreInputPack.budget (natBits (denominator k)) (natBits (coefficient k)) [] []+1

theorem sourceBudget_bound (P : Constants) (k : ℕ) :
 sourceBudget k (pairTime P (denominator k))
  (projectionTime P.first (denominator k)) (projectionTime P.second (denominator k))
  (arithmeticTime P.add (denominator k)) (arithmeticTime P.subtract (denominator k))
  (arithmeticTime P.subtract (denominator k)) ≤ sourceSize P (denominator k) := by
 let q:=denominator k
 obtain ⟨hk,hpair,hp,hq,h2q,hc⟩:=component_widths k
 change _ ≤ width q at hk hpair hp hq h2q hc
 have hpar:=PaidPellPrecisionParity.budget_bound k []
 simp only [PaidPellPrecisionParity.input,List.append_nil] at hpar
 have hpar2:=Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2)
 have hcopy:=copy_bound q (natBits (numerator k)++natBits q) hpair
 have hcopyq:=copy_bound q (natBits q) hq
 have hP:=raw_budget_mono hk (le_refl (pairTime P q))
 have hF:=raw_budget_mono hpair (le_refl (projectionTime P.first q))
 have hQ:=raw_budget_mono hpair (le_refl (projectionTime P.second q))
 have hA:=binary_budget_bound P.add q (natBits q) (natBits q) hq hq
 have hSE:=binary_budget_bound P.subtract q (natBits (2*q)) (natBits (numerator k)) h2q hp
 have hSO:=binary_budget_bound P.subtract q (natBits (numerator k)) (natBits q) hp hq
 have hpack:PaidIndexedScoreInputPack.budget (natBits q) (natBits (coefficient k)) [] [] ≤
  200*(1+2*width q)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  dsimp only [q] at hq hc ⊢
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget _ _ ≤ rawSize P.first q at hF
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget _ _ ≤ rawSize P.second q at hQ
 unfold sourceBudget sourceSize
 change _ ≤ 10000*(1+width q)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width q) (pairTime P q)+
  rawSize P.first q+rawSize P.second q+binarySize P.add q+binarySize P.subtract q+
  binarySize P.subtract q+200*(1+2*width q)^2+100
 dsimp only [q] at *
 omega

theorem compiler_fee_bound (P : Constants) (k clock : ℕ)
 (hc:clock ≤ sourceSize P (denominator k)) :
 (1+(natBits k).length)^2+clock+
 (1+(natBits (denominator k)++natBits (coefficient k)).length)^2 ≤ sizeBudget P (denominator k) := by
 have hk:=(component_widths k).1
 have ho:=output_length k
 have hi2:=Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 unfold sizeBudget
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 unfold sizeBudget sourceSize rawSize binarySize pairTime projectionTime arithmeticTime width Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 have hb:=sizeBase_mono P.H h
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientBounds
