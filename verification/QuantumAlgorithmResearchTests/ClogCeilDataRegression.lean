import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.ClogCeilDataRegression

-- The magnitude allowance concerns original fields, including signed and
-- canceling denominators. It is not a size claim about a reduced host codec.
example {n : ℕ} {q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound n q) : |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q| ≤ (2:ℚ)^n := ClogCeilData.abs_value_bound h
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ (2:ℚ)^(RedundantGridTable.encode q).length := ClogCeilData.value_bound q
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)) ≤ (RedundantGridTable.encode q).length :=
 ClogCeilData.target_le_length q
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) : Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)) ≤ k ↔ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ (2:ℚ)^k :=
 ClogCeilData.target_le_iff q k
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : ℕ×ℕ) : ClogCeilData.guard q s=RedundantOrder.lt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat s.2) q := ClogCeilData.guard_lt q s
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) : ClogCeilData.guard q (k,2^k)=true ↔ k<ClogCeilData.target q :=
 ClogCeilData.guard_power_iff q k

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : ClogCeilData.trajectory q j=
 (min j (Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q))),2^(min j (Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q))))) :=
 ClogCeilData.trajectory_eq q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (ClogCeilData.trajectory q j).2=2^((ClogCeilData.trajectory q j).1) ∧ 0<(ClogCeilData.trajectory q j).2 :=
 ⟨ClogCeilData.trajectory_power q j,ClogCeilData.trajectory_power_pos q j⟩

-- The actual seed codec's runtime length is a sufficient count; no target or
-- prepared trajectory is supplied in order to justify this stopping bound.
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (ClogCeilData.trajectory q (ClogCeilData.encode q ClogCeilData.seed).length).1=
 Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)) := by
 apply ClogCeilData.terminal_count
 have h:=ClogCeilData.target_le_length q
 rw [ClogCeilData.seed_length]
 omega
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (ClogCeilData.encode q (ClogCeilData.trajectory q j)).length ≤
 (RedundantGridTable.encode q).length+4*j+4 := ClogCeilData.encode_length q j
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ClogCeilData.encode q ClogCeilData.seed=
 RedundantGridTable.encode q++(natBits 0++natBits 1) := ClogCeilData.seed_codecfixed q
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (ClogCeilData.encode q ClogCeilData.seed).length=(RedundantGridTable.encode q).length+4 :=
 ClogCeilData.seed_length q

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (ClogCeilData.encode q (ClogCeilData.step q (k,p))).length ≤
 10000*(1+(RedundantGridTable.encode q++(natBits k++natBits p)).length) := ClogCeilData.step_output_length q k p
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (natBits (k+1)).length ≤ ClogCeilData.width (ClogCeilData.encode q (k,p)).length ∧
 (natBits (2*p)).length ≤ ClogCeilData.width (ClogCeilData.encode q (k,p)).length ∧
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat p)).length ≤ ClogCeilData.width (ClogCeilData.encode q (k,p)).length ∧
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat p)++RedundantGridTable.encode q).length ≤ ClogCeilData.width (ClogCeilData.encode q (k,p)).length :=
 ⟨ClogCeilData.increment_length q k p,ClogCeilData.double_length q k p,
  ClogCeilData.natural_fraction_length q k p,ClogCeilData.compare_input_length q k p⟩

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(0,2),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def positiveNegativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,17),(0,2),by decide⟩

example : ClogCeilData.target cancelled=0 := by
 apply ClogCeilData.target_nonpos
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]
example : ClogCeilData.target negativeDen=0 := by
 apply ClogCeilData.target_nonpos
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,negativeDen]
example : ClogCeilData.target (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=0 := by norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.target (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)=0 := by norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.target (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)=3 := by norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,Nat.clog_pow]
example : ClogCeilData.target positiveNegativeDen=4 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value positiveNegativeDen=(17:ℚ)/2:=by
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,positiveNegativeDen]
 norm_num [ClogCeilData.target,h]
 decide +kernel

example : ClogCeilData.guard (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) (3,8)=false := by norm_num [ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) 5=(3,8) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ 0) (j : ℕ) : ClogCeilData.trajectory q j=(0,1) := by
 rw [ClogCeilData.trajectory_eq,ClogCeilData.target_nonpos q h]
 simp

-- Arbitrary states with p=0 are valid byte inputs, but are not asserted to
-- have the trajectory's nonzero-power invariant.
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (4,0)=(5,0) := by
 norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

end QuantumAlgorithmResearchTests.ClogCeilDataRegression
