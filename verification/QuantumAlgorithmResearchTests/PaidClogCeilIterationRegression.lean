import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidClogCeilIterationRegression

-- A single actual machine precedes both the original fraction and the runtime
-- count. The seed and its outer frame are real input here, not free preparation.
example :
 ∃ (states : ℕ) (P : ClogCeilStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
  Runs M (natBits j++framed (RedundantGridTable.encode q++(natBits 0++natBits 1)))
   (RedundantGridTable.encode q++
    (natBits (ClogCeilData.trajectory q j).1++natBits (ClogCeilData.trajectory q j).2))
   (coef*PaidClogCeilIteration.sizeBudget P C
    (RedundantGridTable.encode q++(natBits 0++natBits 1)).length j)
   (coef*PaidClogCeilIteration.sizeBudget P C
    (RedundantGridTable.encode q++(natBits 0++natBits 1)).length j) :=
 PaidClogCeilIteration.raw_seed_loop

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j t : ℕ) (ht:t ≤ j) :
 (PaidClogCeilIteration.encode
  ((PaidClogCeilIteration.step^[t]) (PaidClogCeilIteration.item q ClogCeilData.seed))).length ≤
 (ClogCeilData.encode q ClogCeilData.seed).length+4*j+4 :=
 PaidClogCeilIteration.width_bound q j t ht

example (P : ClogCeilStepResources.Constants) (C : ℕ) {n N j J : ℕ}
 (hn:n ≤ N) (hj:j ≤ J) :
 PaidClogCeilIteration.sizeBudget P C n j ≤PaidClogCeilIteration.sizeBudget P C N J :=
 PaidClogCeilIteration.sizeBudget_mono_count P C hn hj

example (P : ClogCeilStepResources.Constants) (C n j : ℕ) :
 PaidClogCeilIteration.sizeBudget P C n j=
  (10*(1+n+j+(n+4*j+4))+j*(C*ClogCeilStepResources.sizeBudget P (n+4*j+4))+j*(n+4*j+4))^2 := rfl

-- The actual loop also handles zero iterations; no positivity premise is used.
example :
 ∃ (states : ℕ) (P : ClogCeilStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
  Runs M (natBits 0++framed (ClogCeilData.encode q ClogCeilData.seed))
   (ClogCeilData.encode q ClogCeilData.seed)
   (coef*PaidClogCeilIteration.sizeBudget P C (ClogCeilData.encode q ClogCeilData.seed).length 0)
   (coef*PaidClogCeilIteration.sizeBudget P C (ClogCeilData.encode q ClogCeilData.seed).length 0) := by
 obtain ⟨states,P,C,coef,M,hC,hcoef,hM⟩:=PaidClogCeilIteration.raw_seed_loop
 exact ⟨states,P,C,coef,M,hC,hcoef,fun q=>hM q 0⟩

-- A sufficient actual runtime count reaches the exact original ceil/log target.
-- Its natural codec and seed frame remain explicit input, not free producers.
example :
 ∃ (states : ℕ) (P : ClogCeilStepResources.Constants) (C coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
  Runs M (natBits (RedundantGridTable.encode q).length++framed (ClogCeilData.encode q ClogCeilData.seed))
   (RedundantGridTable.encode q++(natBits (ClogCeilData.target q)++natBits (2^ClogCeilData.target q)))
   (coef*PaidClogCeilIteration.sizeBudget P C (ClogCeilData.encode q ClogCeilData.seed).length (RedundantGridTable.encode q).length)
   (coef*PaidClogCeilIteration.sizeBudget P C (ClogCeilData.encode q ClogCeilData.seed).length (RedundantGridTable.encode q).length) := by
 obtain ⟨states,P,C,coef,M,hC,hcoef,hM⟩:=PaidClogCeilIteration.raw_seed_loop
 refine ⟨states,P,C,coef,M,hC,hcoef,?_⟩
 intro q
 have h:=hM q (RedundantGridTable.encode q).length
 rw [ClogCeilData.trajectory_eq,Nat.min_eq_right (ClogCeilData.target_le_length q)] at h
 exact h

-- Saturation keeps the real loop body active while leaving crossed states fixed.
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 3=(0,1) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) 3=(0,1) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) 5=(1,2) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) 1=(1,2) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) 5=(2,4) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.trajectory ⟨(1,0),(4,0),by decide⟩ 5=(0,1) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 decide +kernel
example : ClogCeilData.trajectory ⟨(6,0),(0,2),by decide⟩ 5=(0,1) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 decide +kernel
example : ClogCeilData.trajectory ⟨(5,5),(2,7),by decide⟩ 5=(0,1) := by
 rw [ClogCeilData.trajectory_eq]
 norm_num [ClogCeilData.target,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]

end QuantumAlgorithmResearchTests.PaidClogCeilIterationRegression
