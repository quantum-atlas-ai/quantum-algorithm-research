import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixSquaredScore
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScoreResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Whole-run paid score from two original matrix codecs.
The bounds include physical parsing, all four coordinate entries, all three
additions, raw I/O, and real erasure of the entire retained workspace.
The final sixth-power bound is in the total original input-word length.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixSquaredScoreResources

def sourceSize (n : ℕ) : ℕ := PaidMatrixPairInput.budgetCoefficient * (1+n)^2 +
  PaidSquaredScoreResources.inputBudget n n + 1

def sizeBudget (n : ℕ) : ℕ :=
  (1+n)^2 + sourceSize n + 41*(1+(256*n+444))^2 +
    Fintype.card PaidMatrixSquaredScore.Slot *
      ((n+sourceSize n)^2 + 3*(n+sourceSize n) + 3) + 2

def sourceCoefficient : ℕ :=
  PaidMatrixPairInput.budgetCoefficient + PaidSquaredScoreResources.inputBudget 1 1 + 1

def polynomialCoefficient : ℕ :=
  1 + sourceCoefficient + 41*701^2 +
    Fintype.card PaidMatrixSquaredScore.Slot *
      ((1+sourceCoefficient)^2 + 3*(1+sourceCoefficient) + 3) + 2

theorem scoreBudget_polynomial (n : ℕ) : PaidSquaredScoreResources.inputBudget n n ≤
    PaidSquaredScoreResources.inputBudget 1 1 * (1+n)^3 := by
  unfold PaidSquaredScoreResources.inputBudget PaidSquaredScoreResources.entryBound
    PaidSquaredScoreResources.partialBound PaidEntryFromCoordinates.inputBudget
    PaidFractionSubtraction.inputBudget PaidEntryFromDifferences.inputBudget
    PaidFractionAdditionFromCodecs.inputBudget
  ring_nf
  omega

theorem sourceSize_polynomial (n : ℕ) : sourceSize n ≤ sourceCoefficient*(1+n)^3 := by
  have hp := scoreBudget_polynomial n
  have h23 : (1+n)^2 ≤ (1+n)^3 := Nat.pow_le_pow_right (by omega) (by decide : 2≤3)
  have h1 : 1 ≤ (1+n)^3 := Nat.one_le_pow 3 _ (by omega)
  have hs := Nat.mul_le_mul_left PaidMatrixPairInput.budgetCoefficient h23
  dsimp only [sourceSize,sourceCoefficient]
  nlinarith only [hp,hs,h1]

theorem sizeBudget_polynomial (n : ℕ) : sizeBudget n ≤ polynomialCoefficient*(1+n)^6 := by
  let u := 1+n
  have hu : 1≤u := by dsimp [u]; omega
  have h26 : u^2≤u^6 := Nat.pow_le_pow_right hu (by decide : 2≤6)
  have h36 : u^3≤u^6 := Nat.pow_le_pow_right hu (by decide : 3≤6)
  have h16 : 1≤u^6 := Nat.one_le_pow 6 _ hu
  have hn : n≤u^3 := (by dsimp [u]; omega : n≤u).trans (Nat.le_pow (by decide))
  have hs : sourceSize n ≤ sourceCoefficient*u^3 := sourceSize_polynomial n
  have hns : n+sourceSize n ≤ (1+sourceCoefficient)*u^3 := by nlinarith only [hn,hs]
  have hns2 : (n+sourceSize n)^2 ≤ (1+sourceCoefficient)^2*u^6 := by
    calc
      _ ≤ ((1+sourceCoefficient)*u^3)^2 := Nat.pow_le_pow_left hns 2
      _ = _ := by ring
  have hns6 := hns.trans (Nat.mul_le_mul_left (1+sourceCoefficient) h36)
  have ho : 1+(256*n+444)≤701*u := by dsimp [u]; omega
  have ho2 : (1+(256*n+444))^2≤701^2*u^6 := by
    calc
      _ ≤ (701*u)^2 := Nat.pow_le_pow_left ho 2
      _ = 701^2*u^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left (701^2) h26
  have hclean : (n+sourceSize n)^2+3*(n+sourceSize n)+3 ≤
      ((1+sourceCoefficient)^2+3*(1+sourceCoefficient)+3)*u^6 := by
    nlinarith only [hns2,hns6,h16]
  have hc := Nat.mul_le_mul_left (Fintype.card PaidMatrixSquaredScore.Slot) hclean
  have hs6 := hs.trans (Nat.mul_le_mul_left sourceCoefficient h36)
  dsimp only [sizeBudget,polynomialCoefficient]
  change u^2 + sourceSize n + 41*(1+(256*n+444))^2 +
    Fintype.card PaidMatrixSquaredScore.Slot*((n+sourceSize n)^2+3*(n+sourceSize n)+3)+2 ≤
    (1+sourceCoefficient+41*701^2+Fintype.card PaidMatrixSquaredScore.Slot*
      ((1+sourceCoefficient)^2+3*(1+sourceCoefficient)+3)+2)*u^6
  nlinarith only [h26,hs6,ho2,hc,h16]

theorem pair_bound_left (A B : MatrixCodec.Matrix) :
    RedundantPellSelection.MatrixBound (MatrixCodec.pairInput A B).length A := by
  intro i j
  have h := MatrixCodec.encode_bound A i j
  have hl : (MatrixCodec.encode A).length≤(MatrixCodec.pairInput A B).length := by
    simp only [MatrixCodec.pairInput,List.length_append]; omega
  exact ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.1 hl,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.2 hl⟩

theorem pair_bound_right (A B : MatrixCodec.Matrix) :
    RedundantPellSelection.MatrixBound (MatrixCodec.pairInput A B).length B := by
  intro i j
  have h := MatrixCodec.encode_bound B i j
  have hl : (MatrixCodec.encode B).length≤(MatrixCodec.pairInput A B).length := by
    simp only [MatrixCodec.pairInput,List.length_append]; omega
  exact ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.1 hl,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.2 hl⟩

theorem source_budget_bound (A B : MatrixCodec.Matrix) :
    PaidMatrixSquaredScore.budget A B ≤ sourceSize (MatrixCodec.pairInput A B).length := by
  have h := PaidSquaredScoreResources.budget_bound (pair_bound_left A B) (pair_bound_right A B)
  dsimp only [PaidMatrixSquaredScore.budget,sourceSize,PaidMatrixPairInput.budget,
    PaidMatrixPairInput.input]
  omega

theorem raw_budget_bound (A B : MatrixCodec.Matrix) :
    PaidResidualCompiler.rawBudget (K:=PaidMatrixSquaredScore.Slot)
      (MatrixCodec.pairInput A B) (RedundantGridTable.encode (RedundantPellSelection.squared A B))
      (PaidMatrixSquaredScore.budget A B) ≤ sizeBudget (MatrixCodec.pairInput A B).length := by
  have hs := source_budget_bound A B
  have ho := PaidSquaredScoreResources.output_length_bound (pair_bound_left A B) (pair_bound_right A B)
  rw [PaidSquaredScore.output,List.length_reverse] at ho
  let n := (MatrixCodec.pairInput A B).length
  let o := (RedundantGridTable.encode (RedundantPellSelection.squared A B)).length
  let B0 := PaidMatrixSquaredScore.budget A B
  have ho' : o ≤ 256*n+444 := by dsimp [o,n]; omega
  dsimp only [PaidResidualCompiler.rawBudget,PaidResidualCompiler.sourceBudget,sizeBudget]
  calc
    _ = (1+n)^2+B0+41*(1+o)^2+
      Fintype.card PaidMatrixSquaredScore.Slot*((n+B0)^2+3*(n+B0)+3)+2 := by ring
    _ ≤ _ := by gcongr

theorem raw_score :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
      ∀ A B : MatrixCodec.Matrix,
        Runs M (MatrixCodec.pairInput A B)
          (RedundantGridTable.encode (RedundantPellSelection.squared A B))
          (coef*sizeBudget (MatrixCodec.pairInput A B).length)
          (coef*sizeBudget (MatrixCodec.pairInput A B).length) := by
  obtain ⟨q,M,C,hC,hM⟩ := PaidResidualCompiler.raw_residual_compiler
    PaidMatrixSquaredScore.program PaidMatrixSquaredScore.rawSlot PaidMatrixSquaredScore.outputSlot
  refine ⟨q,C,M,hC,?_⟩
  intro A B
  have h := hM (MatrixCodec.pairInput A B)
    (RedundantGridTable.encode (RedundantPellSelection.squared A B))
    (PaidMatrixSquaredScore.budget A B) default (PaidMatrixSquaredScore.finalState A B)
    (PaidMatrixSquaredScore.source_exec A B) (PaidMatrixSquaredScore.output A B)
  exact runs_mono h (Nat.mul_le_mul_left C (raw_budget_bound A B))
    (Nat.mul_le_mul_left C (raw_budget_bound A B))

theorem raw_score_polynomial :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
      ∀ A B : MatrixCodec.Matrix,
        Runs M (MatrixCodec.pairInput A B)
          (RedundantGridTable.encode (RedundantPellSelection.squared A B))
          (coef*(1+(MatrixCodec.pairInput A B).length)^6)
          (coef*(1+(MatrixCodec.pairInput A B).length)^6) := by
  obtain ⟨q,C,M,hC,hM⟩ := raw_score
  refine ⟨q,C*polynomialCoefficient,M,Nat.mul_pos hC (by unfold polynomialCoefficient; omega),?_⟩
  intro A B
  have h := Nat.mul_le_mul_left C (sizeBudget_polynomial (MatrixCodec.pairInput A B).length)
  rw [←Nat.mul_assoc] at h
  exact runs_mono (hM A B) h h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixSquaredScoreResources
