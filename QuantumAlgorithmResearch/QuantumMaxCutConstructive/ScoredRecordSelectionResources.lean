import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordSelection
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Paid selection of two original scored records. The comparator is obtained
internally; its real input is copied from the two parsed original score words.
Complete residual cleanup includes the unselected payload and score. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScoredRecordSelectionResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev S := PaidScoredRecordSelection.Slot
def sourceSize (c n : ℕ) : ℕ :=
 300000*(1+n)^3+320*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c*(1+n)^6)+11
def sizeBudget (c n : ℕ) : ℕ :=
 42*(1+n)^2+sourceSize c n+
 Fintype.card S*((n+sourceSize c n)^2+3*(n+sourceSize c n)+3)+2
def sourceCoefficient (c : ℕ) : ℕ := 300331+10050*(1+c)^2
def resourceCoefficient (c : ℕ) : ℕ :=
 42+sourceCoefficient c+Fintype.card S*
 ((1+sourceCoefficient c)^2+3*(1+sourceCoefficient c)+3)+2

theorem input_lengths (u v : Bits) (x y : Frac) :
 let n:=(PaidScoredRecordSelection.input u v x y).length
 (PaidScoredRecordSelection.record u x).length ≤ n ∧
 (PaidScoredRecordSelection.record v y).length ≤ n ∧
 (RedundantGridTable.encode x).length ≤ n ∧ (RedundantGridTable.encode y).length ≤ n ∧
 (RedundantGridTable.encode y++RedundantGridTable.encode x).length ≤ n ∧
 u.length+(RedundantGridTable.encode x).length ≤ n ∧
 v.length+(RedundantGridTable.encode y).length ≤ n := by
 simp only [PaidScoredRecordSelection.input,PaidScoredRecordSelection.record,framed,List.length_append]
 omega

theorem selected_length (u v : Bits) (x y : Frac) (b : Bool) :
 (PaidScoredRecordSelection.selected b u v x y).length ≤
 (PaidScoredRecordSelection.input u v x y).length := by
 have h:=input_lengths u v x y
 cases b
 · exact h.1
 · exact h.2.1

theorem source_budget_bound (c : ℕ) (u v : Bits) (x y : Frac) :
 PaidScoredRecordSelection.budget u v x y
  (c*(1+(RedundantGridTable.encode y++RedundantGridTable.encode x).length)^6)
  ≤  sourceSize c (PaidScoredRecordSelection.input u v x y).length := by
 let n:=(PaidScoredRecordSelection.input u v x y).length
 obtain ⟨hu,hv,hx,hy,hxy,hux,hvy⟩:=input_lengths u v x y
 have h0 : PaidScoredRecordInput.budget u x (PaidScoredRecordSelection.record v y)=100000*(1+n)^3 := by
  simp only [PaidScoredRecordInput.budget,PaidScoredRecordInput.input,n,
   PaidScoredRecordSelection.input,PaidScoredRecordSelection.record,List.append_assoc]
 have h1 : PaidScoredRecordInput.budget v y [] ≤ 100000*(1+n)^3 := by
  unfold PaidScoredRecordInput.budget PaidScoredRecordInput.input
  simp only [List.append_nil]
  change 100000*(1+(PaidScoredRecordSelection.record v y).length)^3 ≤ _
  gcongr
 have h2 : 20*(1+(PaidScoredRecordSelection.record v y).length)^2 ≤ 20*(1+n)^2 := by gcongr
 have h3 : PaidWordCopy.budget (RedundantGridTable.encode x) ≤ 100*(1+n)^2 := by
  exact (PaidWordCopy.budget_bound _).trans (by gcongr)
 have h4 : PaidWordCopy.budget (RedundantGridTable.encode y) ≤ 100*(1+n)^2 := by
  exact (PaidWordCopy.budget_bound _).trans (by gcongr)
 have h5:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode y).reverse (RedundantGridTable.encode x).reverse
  (by simpa only [List.length_reverse] using hy) (by simpa only [List.length_reverse] using hx)
 change PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (RedundantGridTable.encode y).reverse (RedundantGridTable.encode x).reverse ≤100*(1+n)^2 at h5
 have h6 : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  (RedundantGridTable.encode y++RedundantGridTable.encode x).length
  (c*(1+(RedundantGridTable.encode y++RedundantGridTable.encode x).length)^6)
   ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c*(1+n)^6) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have h7 : PaidFramedPairPack.budget
  (if decide (value y<value x) then v else u)
  (RedundantGridTable.encode (if decide (value y<value x) then y else x)) ≤ 100000*(1+n)^3 := by
  by_cases h:value y<value x
  · have hp:=Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left
      (show 1+v.length+(RedundantGridTable.encode y).length ≤1+n by omega) 3)
    simpa [h,PaidFramedPairPack.budget] using hp
  · have hp:=Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left
      (show 1+u.length+(RedundantGridTable.encode x).length ≤1+n by omega) 3)
    simpa [h,PaidFramedPairPack.budget] using hp
 unfold PaidScoredRecordSelection.budget
 rw [h0]
 change _ ≤ 300000*(1+n)^3+320*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c*(1+n)^6)+11
 omega

theorem sourceSize_bound (c n : ℕ) :
 sourceSize c n ≤ sourceCoefficient c*(1+n)^12 := by
 have h16 : 1+n ≤ (1+n)^6 := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 1+n) (by decide : 1 ≤ 6)
 have h2 : (1+n)^2 ≤ (1+n)^12 := Nat.pow_le_pow_right (by omega) (by decide)
 have h3 : (1+n)^3 ≤ (1+n)^12 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 0<(1+n)^12 := by positivity
 have hinter : 1+n+c*(1+n)^6 ≤ (1+c)*(1+n)^6 := by nlinarith only [h16]
 have hcall : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c*(1+n)^6) ≤ 10050*(1+c)^2*(1+n)^12 := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  calc
   _ ≤ 10050*((1+c)*(1+n)^6)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinter 2)
   _=10050*(1+c)^2*(1+n)^12 := by ring
 unfold sourceSize sourceCoefficient
 nlinarith only [h2,h3,hpos,hcall]

theorem resourceCoefficient_pos (c : ℕ) : 0<resourceCoefficient c := by
 unfold resourceCoefficient
 positivity
theorem sizeBudget_bound (c n : ℕ) : sizeBudget c n ≤ resourceCoefficient c*(1+n)^24 := by
 have hc:=sourceSize_bound c n
 have hn12 : n ≤ (1+n)^12 := by
  have h : 1+n ≤ (1+n)^12 := by
   simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 1+n) (by decide : 1 ≤ 12)
  exact (show n ≤ 1+n from by omega).trans h
 have ht224 : (1+n)^2 ≤ (1+n)^24 := Nat.pow_le_pow_right (by omega) (by decide)
 have ht1224 : (1+n)^12 ≤ (1+n)^24 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 0<(1+n)^24 := by positivity
 have hm:=hc.trans (Nat.mul_le_mul_left (sourceCoefficient c) ht1224)
 have hsum : n+sourceSize c n ≤ (1+sourceCoefficient c)*(1+n)^12 := by nlinarith only [hc,hn12]
 have hsum24:=hsum.trans (Nat.mul_le_mul_left (1+sourceCoefficient c) ht1224)
 have hsquare : (n+sourceSize c n)^2 ≤ (1+sourceCoefficient c)^2*(1+n)^24 := by
  calc
   _ ≤ ((1+sourceCoefficient c)*(1+n)^12)^2 := Nat.pow_le_pow_left hsum 2
   _=(1+sourceCoefficient c)^2*(1+n)^24 := by ring
 calc
  sizeBudget c n ≤ 42*(1+n)^24+sourceCoefficient c*(1+n)^24+
   Fintype.card S*((1+sourceCoefficient c)^2*(1+n)^24+
    3*((1+sourceCoefficient c)*(1+n)^24)+3*(1+n)^24)+2*(1+n)^24 := by
     unfold sizeBudget
     gcongr
     all_goals omega
  _=resourceCoefficient c*(1+n)^24 := by unfold resourceCoefficient; ring

theorem raw_budget_bound (c : ℕ) (u v : Bits) (x y : Frac) :
 let n:=(PaidScoredRecordSelection.input u v x y).length
 PaidResidualCompiler.rawBudget (K:=S) (PaidScoredRecordSelection.input u v x y)
  (PaidScoredRecordSelection.selected (decide (value y<value x)) u v x y)
  (PaidScoredRecordSelection.budget u v x y
   (c*(1+(RedundantGridTable.encode y++RedundantGridTable.encode x).length)^6)) ≤ sizeBudget c n := by
 dsimp only
 let n:=(PaidScoredRecordSelection.input u v x y).length
 let B:=PaidScoredRecordSelection.budget u v x y
   (c*(1+(RedundantGridTable.encode y++RedundantGridTable.encode x).length)^6)
 have hb : B ≤ sourceSize c n:=source_budget_bound c u v x y
 have hout:=selected_length u v x y (decide (value y<value x))
 have hio:=Nat.pow_le_pow_left (by omega :
  1+(PaidScoredRecordSelection.selected (decide (value y<value x)) u v x y).length ≤ 1+n) 2
 have hsum : n+B ≤ n+sourceSize c n := by omega
 have hp:=Nat.pow_le_pow_left hsum 2
 have hclean : Fintype.card S*((n+B)^2+3*(n+B)+3) ≤
   Fintype.card S*((n+sourceSize c n)^2+3*(n+sourceSize c n)+3) := by gcongr
 change (1+n)^2+(B+40*(1+(PaidScoredRecordSelection.selected (decide (value y<value x)) u v x y).length)^2+
  Fintype.card S*((n+B)^2+3*(n+B)+3)+2)+
  (1+(PaidScoredRecordSelection.selected (decide (value y<value x)) u v x y).length)^2 ≤ _
 unfold sizeBudget
 change _ ≤ 42*(1+n)^2+sourceSize c n+
  Fintype.card S*((n+sourceSize c n)^2+3*(n+sourceSize c n)+3)+2
 omega

theorem raw_select :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (u v : Bits) (x y : Frac),
  Runs M ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
   (if decide (value y<value x) then framed v++RedundantGridTable.encode y
    else framed u++RedundantGridTable.encode x)
   (coef*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24)
   (coef*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24) := by
 obtain ⟨qC,c,Cmp,hc,hCmp⟩:=PaidFractionStrictComparison.raw_compare
 obtain ⟨q,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  (PaidScoredRecordSelection.program Cmp) PaidScoredRecordSelection.rawSlot PaidScoredRecordSelection.outputSlot
 refine ⟨q,C*resourceCoefficient c,M,Nat.mul_pos hC (resourceCoefficient_pos c),?_⟩
 intro u v x y
 have he:=PaidScoredRecordSelection.source_exec Cmp u v x y _ _ (hCmp y x)
 have h:=hM (PaidScoredRecordSelection.input u v x y)
  (PaidScoredRecordSelection.selected (decide (value y<value x)) u v x y) _ default _ he
  (PaidScoredRecordSelection.output u v x y)
 have hh:=(raw_budget_bound c u v x y).trans
   (sizeBudget_bound c (PaidScoredRecordSelection.input u v x y).length)
 have hm:=Nat.mul_le_mul_left C hh
 rw [←Nat.mul_assoc] at hm
 exact runs_mono h hm hm

/-- The retained record is exactly the original earlier-index scan step. -/
theorem selected_record {α : Type} (payload : α→Bits) (score : α→Frac) (a b : α) :
 PaidScoredRecordSelection.selected (decide (value (score b)<value (score a)))
  (payload a) (payload b) (score a) (score b)=
 PaidScoredRecordSelection.record (payload (RedundantOrder.scanStep score a b))
  (score (RedundantOrder.scanStep score a b)) := by
 unfold RedundantOrder.scanStep
 rw [RedundantOrder.lt_spec]
 by_cases h:value (score b)<value (score a) <;>
   simp [h,PaidScoredRecordSelection.selected]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScoredRecordSelectionResources
