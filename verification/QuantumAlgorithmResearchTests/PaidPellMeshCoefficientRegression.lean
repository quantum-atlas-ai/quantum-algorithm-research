import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshCoefficient
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only the original k field is a physical input. These premises belong to
-- five fixed actual children, not to externally supplied pair/flag/banks.
example {qP qF qQ qA qS : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (k tP tF tQ tA tSE tSO : ℕ)
 (hP:Runs P (natBits k) (PaidPellMeshCoefficient.pairWord k) tP tP)
 (hF:Runs F (PaidPellMeshCoefficient.pairWord k) (natBits (PellGateParameters.numerator k)) tF tF)
 (hQ:Runs Q (PaidPellMeshCoefficient.pairWord k) (natBits (PellGateParameters.denominator k)) tQ tQ)
 (hA:Runs A (natBits (PellGateParameters.denominator k)++natBits (PellGateParameters.denominator k))
  (natBits (2*PellGateParameters.denominator k)) tA tA)
 (hSE:Runs S (natBits (2*PellGateParameters.denominator k)++natBits (PellGateParameters.numerator k))
  (natBits (2*PellGateParameters.denominator k-PellGateParameters.numerator k)) tSE tSE)
 (hSO:Runs S (natBits (PellGateParameters.numerator k)++natBits (PellGateParameters.denominator k))
  (natBits (PellGateParameters.numerator k-PellGateParameters.denominator k)) tSO tSO) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellMeshCoefficient.program P F Q A S)
  (TM2.init PaidPellMeshCoefficient.rawSlot (natBits k).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellMeshCoefficient.outputSlot
   (natBits (PellGateParameters.denominator k)++
    natBits (if Even k then 2*PellGateParameters.denominator k-PellGateParameters.numerator k
     else PellGateParameters.numerator k-PellGateParameters.denominator k)).reverse⟩
  (PaidPellMeshCoefficient.budget k tP tF tQ tA tSE tSO) :=
 PaidPellMeshCoefficient.source_exec P F Q A S k tP tF tQ tA tSE tSO hP hF hQ hA hSE hSO

-- The empty binary k=0 value still produces even=true, q=c=1.
example {qP qF qQ qA qS : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (tP tF tQ tA tSE tSO : ℕ)
 (hP:Runs P (natBits 0) (natBits 1++natBits 1) tP tP)
 (hF:Runs F (natBits 1++natBits 1) (natBits 1) tF tF)
 (hQ:Runs Q (natBits 1++natBits 1) (natBits 1) tQ tQ)
 (hA:Runs A (natBits 1++natBits 1) (natBits 2) tA tA)
 (hSE:Runs S (natBits 2++natBits 1) (natBits 1) tSE tSE)
 (hSO:Runs S (natBits 1++natBits 1) (natBits 0) tSO tSO) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellMeshCoefficient.program P F Q A S) (PaidPellMeshCoefficient.initial 0)
  ⟨none,default,PaidPellMeshCoefficient.finalState (natBits 1++natBits 1)⟩
  (PaidPellMeshCoefficient.budget 0 tP tF tQ tA tSE tSO) := by
 have h:=PaidPellMeshCoefficient.source_exec P F Q A S 0 tP tF tQ tA tSE tSO hP hF hQ hA hSE hSO
 have ho:PaidPellMeshCoefficient.output 0=natBits 1++natBits 1:=by
  norm_num [PaidPellMeshCoefficient.output,PellMeshAddressRecurrence.coefficient,
   PellGateParameters.denominator,PellGateParameters.numerator,PellGateParameters.pair]
 rw [ho] at h
 exact h

example (word : Bits) : PaidPellMeshCoefficient.finalState word PaidPellMeshCoefficient.rawSlot=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot,PaidPellMeshCoefficient.rawSlot]
example (word : Bits) : PaidPellMeshCoefficient.finalState word .pair=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot]
example (word : Bits) : PaidPellMeshCoefficient.finalState word .numerator=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot]
example (word : Bits) : PaidPellMeshCoefficient.finalState word .denominator=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot]
example (word : Bits) : PaidPellMeshCoefficient.finalState word .twice=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot]
example (word : Bits) : PaidPellMeshCoefficient.finalState word .coefficient=[] := by
 simp [PaidPellMeshCoefficient.finalState,PaidPellMeshCoefficient.outputSlot]
example : Fintype PaidPellMeshCoefficient.Local := inferInstance
example (qP qF qQ qA qS : ℕ) : Fintype (PaidPellMeshCoefficient.Label qP qF qQ qA qS) := inferInstance
