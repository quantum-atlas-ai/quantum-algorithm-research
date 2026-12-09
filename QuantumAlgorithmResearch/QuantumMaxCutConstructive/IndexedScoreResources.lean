import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedSignedMatrix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScoreResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! One actual original candidate score from a target word and original index.
The indexed candidate, runtime sign, both parsers, actual score arithmetic and
complete residual cleanup are paid in the same fixed-machine execution.
The allowance is an explicit fixed-degree polynomial expression in the target
input length and numerical Pell denominator. It is not a bit-length claim in q.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
abbrev Constants := PaidIndexedSignedMatrix.Constants
abbrev Matrix := MatrixCodec.Matrix

def candidate (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) : Matrix :=
  RedundantPellSelection.signed b (RedundantGridTable.certifiedTable k i)
def input (A : Matrix) (b : Bool) (k r s t : ℕ) : Bits :=
  MatrixCodec.encode A++PaidIndexedSignedMatrix.input b k r s t

def matrixWidth (q : ℕ) : ℕ := 64*RedundantGridTable.gridPolynomial q+96
def outputWidth (L q : ℕ) : ℕ := 128*L+128*RedundantGridTable.gridPolynomial q+444

def sourceSize (P : Constants) (CIS L q : ℕ) : ℕ :=
  50020*(1+L)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (CIS*PaidIndexedSignedMatrix.qBudget P q)+
    50000*(1+matrixWidth q)^2+
    PaidSquaredScoreResources.inputBudget L (RedundantGridTable.gridPolynomial q)+1

def sizeBudget (P : Constants) (CIS L q : ℕ) : ℕ :=
  (1+L)^2+sourceSize P CIS L q+41*(1+outputWidth L q)^2+
    Fintype.card PaidIndexedScoreSource.Slot *
      ((L+sourceSize P CIS L q)^2+3*(L+sourceSize P CIS L q)+3)+2

theorem target_bound (A : Matrix) (tail : Bits) :
    RedundantPellSelection.MatrixBound (PaidIndexedScoreSource.input A tail).length A := by
  intro u v
  have h:=MatrixCodec.encode_bound A u v
  have hl : (MatrixCodec.encode A).length ≤ (PaidIndexedScoreSource.input A tail).length := by
    simp only [PaidIndexedScoreSource.input,List.length_append];omega
  exact ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.1 hl,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.2 hl⟩

theorem candidate_bound (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) :
    RedundantPellSelection.MatrixBound (RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))
      (candidate k i b) :=
  RedundantPellSelection.signed_bound (fun u v=>RedundantGridTable.certified_bound k i u v) b

theorem source_budget_bound (P : Constants) (CIS : ℕ) (A : Matrix) (k : ℕ)
    (i : PellRationalSelection.Triple k) (b : Bool) :
    PaidIndexedScoreSource.budget A (candidate k i b) (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2)
      (CIS*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k))  ≤
      sourceSize P CIS (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k) := by
  let tail:=PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2
  let B:=candidate k i b
  let L:=(input A b k i.1 i.2.1 i.2.2).length
  let q:=PellGateParameters.denominator k
  have ht : tail.length ≤ L := by dsimp [tail,L,input];simp only [List.length_append];omega
  have hB:=candidate_bound k i b
  have hm : (MatrixCodec.encode B).length ≤  matrixWidth q := MatrixCodec.encode_length hB
  have hscore : PaidSquaredScore.budget A B ≤
      PaidSquaredScoreResources.inputBudget L (RedundantGridTable.gridPolynomial q) :=
    PaidSquaredScoreResources.budget_bound (target_bound A tail) hB
  have htransfer:=Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
  have hcall : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget tail.length (CIS*PaidIndexedSignedMatrix.qBudget P q) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (CIS*PaidIndexedSignedMatrix.qBudget P q) := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
  have hprefix:=Nat.mul_le_mul_left 50000 (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 2)
  change PaidMatrixPrefixInput.budget A tail+20*(1+tail.length)^2+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget tail.length (CIS*PaidIndexedSignedMatrix.qBudget P q)+
    PaidMatrixPrefixInput.budget B []+PaidSquaredScore.budget A B+1 ≤ sourceSize P CIS L q
  have ha : PaidMatrixPrefixInput.budget A tail=50000*(1+L)^2 := rfl
  have hb : PaidMatrixPrefixInput.budget B []=50000*(1+(MatrixCodec.encode B).length)^2 := by
    simp only [PaidMatrixPrefixInput.budget,PaidMatrixPrefixInput.input,
      PaidMatrixPrefixInput.budgetCoefficient,List.append_nil]
  rw [ha,hb]
  dsimp only [sourceSize]
  nlinarith only [htransfer,hcall,hprefix,hscore]

theorem raw_budget_bound (P : Constants) (CIS : ℕ) (A : Matrix) (k : ℕ)
    (i : PellRationalSelection.Triple k) (b : Bool) :
    PaidResidualCompiler.rawBudget (K:=PaidIndexedScoreSource.Slot)
      (input A b k i.1 i.2.1 i.2.2)
      (RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b)))
      (PaidIndexedScoreSource.budget A (candidate k i b) (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2)
        (CIS*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k)))  ≤
      sizeBudget P CIS (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k) := by
  have hs:=source_budget_bound P CIS A k i b
  have ho:=PaidSquaredScoreResources.output_length_bound
    (target_bound A (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2)) (candidate_bound k i b)
  rw [PaidSquaredScore.output,List.length_reverse] at ho
  let n:=(input A b k i.1 i.2.1 i.2.2).length
  let q:=PellGateParameters.denominator k
  let B0:=PaidIndexedScoreSource.budget A (candidate k i b) (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2)
    (CIS*PaidIndexedSignedMatrix.qBudget P q)
  let o:=(RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b))).length
  have ho' : o ≤ outputWidth n q := ho
  dsimp only [PaidResidualCompiler.rawBudget,PaidResidualCompiler.sourceBudget,sizeBudget]
  calc
    _ = (1+n)^2+B0+41*(1+o)^2+
      Fintype.card PaidIndexedScoreSource.Slot*((n+B0)^2+3*(n+B0)+3)+2 := by ring
    _  ≤  _ := by gcongr

/-- No supplied candidate matrix, sign result, initialized banks or Runs.
The fixed machine and fixed polynomial coefficients precede every original
index and every original target word. -/
theorem raw_indexed_score :
    ∃ (states : ℕ) (P : Constants) (CIS coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : Matrix),
        Runs M (input A b k i.1 i.2.1 i.2.2)
          (RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b)))
          (coef*sizeBudget P CIS (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k))
          (coef*sizeBudget P CIS (input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k)) := by
  obtain ⟨qI,P,CIS,I,hCIS,hI⟩:=PaidIndexedSignedMatrix.raw_signed_matrix
  obtain ⟨q,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
    (PaidIndexedScoreSource.program I) PaidIndexedScoreSource.rawSlot PaidIndexedScoreSource.outputSlot
  refine ⟨q,P,CIS,C,M,hCIS,hC,?_⟩
  intro k i b A
  have he:=PaidIndexedScoreSource.source_exec I A (candidate k i b)
    (PaidIndexedSignedMatrix.input b k i.1 i.2.1 i.2.2)
    (CIS*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k))
    (CIS*PaidIndexedSignedMatrix.qBudget P (PellGateParameters.denominator k)) (hI k i b)
  have h:=hM (input A b k i.1 i.2.1 i.2.2)
    (RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b))) _ default _ he
    (PaidIndexedScoreSource.output A (candidate k i b) _)
  exact runs_mono h (Nat.mul_le_mul_left C (raw_budget_bound P CIS A k i b))
    (Nat.mul_le_mul_left C (raw_budget_bound P CIS A k i b))

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
