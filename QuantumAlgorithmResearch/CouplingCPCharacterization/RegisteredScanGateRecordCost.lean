import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecordMachine
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A uniform polynomial sweep-charge bound for the same finite-stack gate
prefix transducer. This consumes its actual execution theorem. It does not
assert raw-TM0 serialization, controller execution or source-word generation.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecordCost
set_option autoImplicit false


open RegisteredScanGateRecordMachine

private theorem read_le (n : ℕ) (tail out : Bits) (D : ℕ)
    (h : 1+(natBits n++tail).length+out.length ≤ D) : readFee n tail out ≤ 500*D^2 := by
  exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left h 2)

private theorem transfer_le (n D : ℕ) (h : n.bits.length+1 ≤ D) :
    transferFee n ≤ 10*D^2 := by
  have hD : 1 ≤ D := by omega
  have hn : n.bits.length ≤ D := by omega
  have hs := Nat.pow_le_pow_left hn 2
  have hd : D ≤ D^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left D hD
  unfold transferFee
  nlinarith

private theorem tag_le (n D : ℕ) (h : n.bits.length+1 ≤ D) : tagFee n ≤ 30*D^2 := by
  unfold tagFee
  exact Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (by omega : 1+n.bits.length ≤ D) 2)

private theorem drain_le (n D : ℕ) (h : n.bits.length+1 ≤ D) : drainFee n ≤ 7*D^2 := by
  have hD : 1 ≤ D := by omega
  have hn : n.bits.length ≤ D := by omega
  have hs := Nat.pow_le_pow_left hn 2
  have hd : D ≤ D^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left D hD
  unfold drainFee
  nlinarith

private theorem unary_le (n a : ℕ) (tail out : Bits) :
    unaryBudget n a tail out ≤ 2000*(1+(natBits n++natBits a).length+tail.length+out.length)^2 := by
  let D := 1+(natBits n++natBits a).length+tail.length+out.length
  have hN : n.bits.length+1 ≤ D := by
    dsimp only [D]
    simp only [List.length_append,natBits_length]
    omega
  have hA : a.bits.length+1 ≤ D := by
    dsimp only [D]
    simp only [List.length_append,natBits_length]
    omega
  have hr0 : readFee n (natBits a++tail) out ≤ 500*D^2 := by
    apply read_le
    dsimp only [D]
    simp only [List.length_append]
    omega
  have hr1 : readFee a tail ((natBits n).reverse++out) ≤ 500*D^2 := by
    apply read_le
    dsimp only [D]
    simp only [List.length_append,List.length_reverse]
    omega
  have ht := transfer_le n D hN
  have hc := tag_le n D hN
  have hd := drain_le a D hA
  have hD : 1 ≤ D := by omega
  have hsq : 1 ≤ D^2 := by nlinarith
  change unaryBudget n a tail out ≤ 2000*D^2
  unfold unaryBudget tagBudget fieldBudget
  omega

private theorem binary_le (a d : ℕ) (tail out : Bits) :
    binaryBudget a d tail out ≤
      2000*(1+(natBits 4++natBits a++natBits d).length+tail.length+out.length)^2 := by
  let D := 1+(natBits 4++natBits a++natBits d).length+tail.length+out.length
  have hN : (4 : ℕ).bits.length+1 ≤ D := by
    dsimp only [D]
    simp only [List.length_append,natBits_length]
    omega
  have hA : a.bits.length+1 ≤ D := by
    dsimp only [D]
    simp only [List.length_append,natBits_length]
    omega
  have hB : d.bits.length+1 ≤ D := by
    dsimp only [D]
    simp only [List.length_append,natBits_length]
    omega
  have hr0 : readFee 4 (natBits a++natBits d++tail) out ≤ 500*D^2 := by
    apply read_le
    dsimp only [D]
    simp only [List.length_append]
    omega
  have hr1 : readFee a (natBits d++tail) ((natBits 4).reverse++out) ≤ 500*D^2 := by
    apply read_le
    dsimp only [D]
    simp only [List.length_append,List.length_reverse]
    omega
  have hr2 : readFee d tail ((natBits a).reverse++((natBits 4).reverse++out)) ≤ 500*D^2 := by
    apply read_le
    dsimp only [D]
    simp only [List.length_append,List.length_reverse]
    omega
  have ht := transfer_le 4 D hN
  have hc := tag_le 4 D hN
  have hd0 := drain_le a D hA
  have hd1 := drain_le d D hB
  have hD : 1 ≤ D := by omega
  have hsq : 1 ≤ D^2 := by nlinarith
  change binaryBudget a d tail out ≤ 2000*D^2
  unfold binaryBudget tagBudget fieldBudget
  omega

/-- Uniform bound for the very budget charged by the actual stack execution. -/
theorem prefixBudget_le (g : FiniteGateCode) (tail out : Bits) :
    prefixBudget g tail out ≤ 2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length+out.length)^2 := by
  cases g with
  | h a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget] using unary_le 0 a tail out
  | x a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget] using unary_le 1 a tail out
  | t a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget] using unary_le 2 a tail out
  | tdg a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget] using unary_le 3 a tail out
  | cx a d => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using binary_le a d tail out

/-- Same real machine and same remaining/output banks, with the uniform bound.
This is a stack sweep charge, not a raw input/output tape decoder. -/
theorem prefix_complete_poly (g : FiniteGateCode) (tail out : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .tagReady (.read .unary)),v,store (RegisteredScanGateRecord.bits g++tail) [] [] out⟩
      ⟨none,last,store tail [] [] ((RegisteredScanGateRecord.bits g).reverse++out)⟩
      (2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length+out.length)^2) ∧
        last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,he,ht⟩ := prefix_complete g tail out v
  exact ⟨last,he.mono (prefixBudget_le g tail out),ht⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecordCost
