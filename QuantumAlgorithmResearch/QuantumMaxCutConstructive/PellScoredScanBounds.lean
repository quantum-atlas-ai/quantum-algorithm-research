import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordUpdate
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Resource bridges for the actual pending-token body. These concern literal
encoded input lengths and the existing update cache; they do not construct a
scan initializer, runtime iteration count, or a new score producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanBounds

theorem current_width_mono (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
 PaidScoredRecordUpdate.currentWidth m q ≤ PaidScoredRecordUpdate.currentWidth n q := by
 unfold PaidScoredRecordUpdate.currentWidth PaidRetainedIndexedScore.outputWidth
  IndexedScoreResources.outputWidth
 omega

theorem combo_width_mono (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
 PaidScoredRecordUpdate.comboWidth m q ≤ PaidScoredRecordUpdate.comboWidth n q := by
 exact Nat.add_le_add hmn (current_width_mono q hmn)

theorem update_budget_mono (P : PaidScoredRecordUpdate.Constants) (q : ℕ)
 {m n : ℕ} (hmn : m ≤ n) :
 PaidScoredRecordUpdate.sizeBudget P m q ≤ PaidScoredRecordUpdate.sizeBudget P n q := by
 have hc:=combo_width_mono q hmn
 have hr : PaidScoredRecordUpdate.retTime P m q ≤ PaidScoredRecordUpdate.retTime P n q :=
  Nat.mul_le_mul_left P.RetCoef
   (PaidScoredRecordUpdate.retained_budget_mono P.indexed P.CIS P.ScoreCoef q hmn)
 have hs : PaidScoredRecordUpdate.selTime P m q ≤ PaidScoredRecordUpdate.selTime P n q := by
  unfold PaidScoredRecordUpdate.selTime
  gcongr
 unfold PaidScoredRecordUpdate.sizeBudget PaidScoredRecordUpdate.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem component_lengths (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (r s t : ℕ) (b : Bool) (tail : Bits) :
 let n:=(framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
  PaidPellTokenInput.input r s t b tail).length
 Aword.length ≤ n ∧ (natBits k).length ≤ n ∧
 (framed u++RedundantGridTable.encode x).length ≤ n ∧
 (PaidPellTokenInput.input r s t b tail).length ≤ n ∧ tail.length ≤ n ∧
 (PaidPellTokenInput.rstWord r s t).length ≤ n := by
 simp only [framed,PaidPellTokenInput.input,PaidPellTokenInput.rstWord,List.length_append]
 omega

theorem child_input_length (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (r s t : ℕ) (b : Bool) (tail : Bits) :
 let n:=(framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
  PaidPellTokenInput.input r s t b tail).length
 ((framed u++RedundantGridTable.encode x)++
  (Aword++[b]++natBits k++PaidPellTokenInput.rstWord r s t)).length ≤ 10*(1+n) := by
 have h:=component_lengths Aword k u x r s t b tail
 dsimp only at h ⊢
 simp only [List.length_append,List.length_singleton] at h ⊢
 omega

theorem output_record_length (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ)
 (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix) {W : ℕ}
 (h : (PaidScoredRecordUpdate.input u x (PaidScoredRecordUpdate.currentInput k i b A)).length ≤ W) :
 (PaidScoredRecordUpdate.outputWord u x k i b A).length ≤
  PaidScoredRecordUpdate.comboWidth W (PellGateParameters.denominator k) :=
 (PaidScoredRecordUpdate.output_length u x k i b A).trans
  (combo_width_mono (PellGateParameters.denominator k) h)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanBounds
