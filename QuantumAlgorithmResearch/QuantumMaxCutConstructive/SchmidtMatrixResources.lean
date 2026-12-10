import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseRoot
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtMatrixAssembly
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! One actual original-input Schmidt matrix. The phase and root are both
computed from the same physically preserved tolerance; the prepared matrix
assembler and all child space, copying and cleanup charges are included. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtMatrixData

structure PreparationConstants where
 phase : SchmidtPhaseResources.Constants
 phaseCoef : ℕ
 root : SchmidtRootUpperResources.Constants
 rootCoef : ℕ

def phaseWidth (n : ℕ) := SchmidtPhaseData.originalWidth n
def rootWidth (n : ℕ) := SchmidtRootUpperData.outputWidth n
def jointWidth (n : ℕ) := phaseWidth n+rootWidth n
def phaseTime (P : PreparationConstants) (n : ℕ) := P.phaseCoef*SchmidtPhaseResources.sizeBudget P.phase n
def rootTime (P : PreparationConstants) (n : ℕ) := P.rootCoef*SchmidtRootUpperResources.sizeBudget P.root n
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 11000*(1+n)^2+100*(1+jointWidth n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (phaseTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (rootTime P n)+100
def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+jointWidth n)^2
def sizeBudget (P : PreparationConstants) (n : ℕ) := preparationSize P n+(1+jointWidth n)^6+1

theorem jointWidth_mono {m n : ℕ} (h:m ≤ n) : jointWidth m ≤ jointWidth n :=
 Nat.add_le_add (SchmidtPhaseData.originalWidth_mono h) (SchmidtRootUpperData.outputWidth_mono h)

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Charges for the exact original words, including the copied tolerance,
reconstruction of the full phase input, both child calls and final handoff. -/
theorem source_budget_bound (P : PreparationConstants) (rho delta : Frac) (x y : SchmidtSpinorData.Vec) :
 PaidSchmidtPhaseRoot.budget rho delta x y (phaseTime P (originalInput rho delta x y).length)
  (rootTime P (originalInput rho delta x y).length) ≤ sourceSize P (originalInput rho delta x y).length := by
 let n:=(originalInput rho delta x y).length
 let H:=jointWidth n
 change PaidSchmidtPhaseRoot.budget rho delta x y (phaseTime P n) (rootTime P n) ≤ sourceSize P n
 have hi:=PaidSchmidtPhaseRoot.input_eq rho delta x y
 have hd:(RedundantGridTable.encode delta).length ≤ n:=SchmidtSpinorData.delta_length rho delta x y
 have ht:(PaidSchmidtPhaseRoot.tailWord x y).length ≤ n:=by
  change (PaidSchmidtPhaseRoot.tailWord x y).length ≤ (PaidSchmidtPhaseRoot.input rho delta x y).length
  rw [hi]
  simp only [List.length_append]
  omega
 have hpLen:(SchmidtPhaseData.originalOutput rho delta x y).length ≤ H:=by
  have h:(SchmidtPhaseData.originalOutput rho delta x y).length ≤ phaseWidth n:=
   SchmidtPhaseData.originalOutput_length rho delta x y
  unfold H jointWidth
  omega
 have hrLen:(SchmidtRootUpperData.output delta).length ≤ H:=by
  have h:(SchmidtRootUpperData.output delta).length ≤ rootWidth n:=
   (SchmidtRootUpperData.output_length delta).trans (SchmidtRootUpperData.outputWidth_mono hd)
  unfold H jointWidth
  omega
 have hPrefix:GaussianPrefixInput.budget (rho,delta) (PaidSchmidtPhaseRoot.tailWord x y) ≤ 10000*(1+n)^2:=by
  unfold GaussianPrefixInput.budget GaussianPrefixInput.input
  rw [←hi]
  rfl
 have hTransfer:20*(1+(PaidSchmidtPhaseRoot.tailWord x y).length)^2 ≤ 20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 have hCopy:PaidWordCopy.budget (RedundantGridTable.encode delta) ≤ 100*(1+n)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 2))
 have hPack:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode delta) (PaidSchmidtPhaseRoot.tailWord x y) [] ≤ 200*(1+n)^2:=by
  have hl:1+(RedundantGridTable.encode rho).length+(RedundantGridTable.encode delta).length+
   (PaidSchmidtPhaseRoot.tailWord x y).length ≤ 1+n:=by
   have hh:=congrArg List.length hi
   simp only [GaussianCodec.encode,List.length_append] at hh
   change n=(RedundantGridTable.encode rho).length+(RedundantGridTable.encode delta).length+
    (PaidSchmidtPhaseRoot.tailWord x y).length at hh
   omega
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hl 2)
 have hRoot:=raw_budget_mono hd (le_refl (rootTime P n))
 have hHand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (SchmidtPhaseData.originalOutput rho delta x y).reverse (SchmidtRootUpperData.output delta).reverse
  (by simpa only [List.length_reverse] using hpLen) (by simpa only [List.length_reverse] using hrLen)
 unfold PaidSchmidtPhaseRoot.budget sourceSize
 change _ ≤ 11000*(1+n)^2+100*(1+H)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (phaseTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (rootTime P n)+100
 have hIn:(PaidSchmidtPhaseRoot.input rho delta x y).length=n:=rfl
 rw [hIn]
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 preparationSize P m ≤ preparationSize P n := by
 have hp:=SchmidtPhaseResources.sizeBudget_mono P.phase h
 have hr:=SchmidtRootUpperResources.sizeBudget_mono P.root h
 have hw:=jointWidth_mono h
 unfold preparationSize sourceSize phaseTime rootTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem sizeBudget_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 sizeBudget P m ≤ sizeBudget P n := by
 have hp:=preparationSize_mono P h
 have hw:=jointWidth_mono h
 unfold sizeBudget
 gcongr

/-- The prepared matrix assembler runs the actual inverse, three products,
negation, repeated-entry assembly and paid residual cleanup. -/
theorem raw_prepared_matrix :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z : RedundantCayley.Gaussian) (s : Frac),Runs M (input z s) (output z s)
  (coef*(1+(input z s).length)^6) (coef*(1+(input z s).length)^6) := by
 obtain ⟨states,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  PaidSchmidtMatrixAssembly.program PaidSchmidtMatrixAssembly.inputSlot PaidSchmidtMatrixAssembly.outputSlot
 let D:=PaidSchmidtMatrixAssembly.sourceCoefficient
 let R:=Fintype.card PaidSchmidtMatrixAssembly.Slot
 let H:=GaussianProductResources.rawCoefficient R D
 refine ⟨states,C*H,M,Nat.mul_pos hC (by dsimp only [H,GaussianProductResources.rawCoefficient];omega),?_⟩
 intro z s
 have e:=PaidSchmidtMatrixAssembly.source_exec z s
 have hr:=hM (input z s) (output z s) (PaidSchmidtMatrixAssembly.budget z s)
  default (PaidSchmidtMatrixAssembly.finalState z s) e (PaidSchmidtMatrixAssembly.output_correct z s)
 have ho:(output z s).length ≤ 160*(input z s).length+200:=by
  have h:=output_length z s
  unfold SchmidtMatrixData.outputWidth at h
  omega
 have hf:=Nat.mul_le_mul_left C (GaussianProductResources.residual_budget_bound (K:=PaidSchmidtMatrixAssembly.Slot)
  (input z s) (output z s) (PaidSchmidtMatrixAssembly.budget z s) D ho
  (PaidSchmidtMatrixAssembly.budget_cubic z s))
 have he:C*(H*(1+(input z s).length)^6)=C*H*(1+(input z s).length)^6:=by ring
 exact runs_mono hr (hf.trans_eq he) (hf.trans_eq he)

/-- Both complete children and the compiler are fixed before the original
fractions. The tolerance is physically copied and reused. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (preparedInput rho delta x y)
  (coef*preparationSize P (originalInput rho delta x y).length)
  (coef*preparationSize P (originalInput rho delta x y).length) := by
 obtain ⟨qP,PP,CP,P,hCP,hP⟩:=SchmidtPhaseResources.raw_original_phase
 obtain ⟨qR,PR,CR,R,hCR,hR⟩:=SchmidtRootUpperResources.raw_upper
 let K:PreparationConstants:=⟨PP,CP,PR,CR⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidSchmidtPhaseRoot.program P R)
  PaidSchmidtPhaseRoot.rawSlot PaidSchmidtPhaseRoot.outputSlot
 refine ⟨states,K,coef,M,hcoef,?_⟩
 intro rho delta x y
 let n:=(originalInput rho delta x y).length
 let tP:=phaseTime K n
 let tR:=rootTime K n
 have hp:Runs P (originalInput rho delta x y) (SchmidtPhaseData.originalOutput rho delta x y) tP tP:=hP rho delta x y
 have hrFee:=Nat.mul_le_mul_left CR (SchmidtRootUpperResources.sizeBudget_mono PR (SchmidtSpinorData.delta_length rho delta x y))
 have hr:Runs R (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta) tR tR:=
  runs_mono (hR delta) hrFee hrFee
 obtain ⟨ticks,hrun,hclock⟩:=PaidSchmidtPhaseRoot.source_exec P R rho delta x y tP tP tR tR hp hr
 have hh:=hM (originalInput rho delta x y) (preparedInput rho delta x y) ticks default hrun
 have hb:=source_budget_bound K rho delta x y
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSchmidtPhaseRoot.program P R) ticks
  (TM2.init PaidSchmidtPhaseRoot.rawSlot (originalInput rho delta x y).reverse) ≤
  PaidSchmidtPhaseRoot.budget rho delta x y tP tR at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (preparedInput_length rho delta x y) 1) 2
 have hfRaw:(1+(originalInput rho delta x y).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSchmidtPhaseRoot.program P R) ticks
   (TM2.init PaidSchmidtPhaseRoot.rawSlot (originalInput rho delta x y).reverse)+
  (1+(preparedInput rho delta x y).length)^2 ≤ preparationSize K n:=by
  unfold preparationSize
  dsimp only [n,tP,tR] at hclock ⊢
  change (1+(preparedInput rho delta x y).length)^2 ≤ (1+jointWidth (originalInput rho delta x y).length)^2 at ho
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hfRaw) (Nat.mul_le_mul_left coef hfRaw)

/-- One fixed machine computes and assembles the original Schmidt data from
the eight original fractions, with both child computations paid. -/
theorem raw_data :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) := by
 obtain ⟨qP,PP,CP,P,hCP,hP⟩:=raw_prepare
 obtain ⟨qA,CA,A,hCA,hA⟩:=raw_prepared_matrix
 let coef:=CP+CA+1
 refine ⟨(qP+1)+qA,PP,coef,@composeMachine qP qA P A,by dsimp only [coef];omega,?_⟩
 intro rho delta x y
 let n:=(originalInput rho delta x y).length
 let U:=preparationSize PP n
 let V:=(1+jointWidth n)^6
 let B:=sizeBudget PP n
 have hp:Runs P (originalInput rho delta x y) (preparedInput rho delta x y) (CP*U) (CP*U):=hP rho delta x y
 have hl:(input (phase rho delta x y) (root delta)).length ≤ jointWidth n:=preparedInput_length rho delta x y
 have haFee:=Nat.mul_le_mul_left CA (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 6)
 have ha:Runs A (preparedInput rho delta x y) (originalOutput rho delta x y) (CA*V) (CA*V):=
  runs_mono (hA (phase rho delta x y) (root delta)) haFee haFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CP*U+CA*V+1 ≤ coef*B:=by
  calc
   _ ≤ CP*B+CA*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CP hu) (Nat.mul_le_mul_left CA hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsP:CP*U ≤ coef*B:=by omega
 have hsA:CA*V ≤ coef*B:=by omega
 exact compose_runs P A _ _ _ _ _ _ _ _ _ hp ha ht hsP hsA

/-- The same produced matrix has the original total value and the original
conditional entrywise approximation to the Schmidt gate. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (originalInput rho delta x y) (originalOutput rho delta x y)
  (coef*sizeBudget P (originalInput rho delta x y).length)
  (coef*sizeBudget P (originalInput rho delta x y).length) ∧
 valuesMatrix (phase rho delta x y) (root delta)=RationalSchmidtCoordinates.data
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (value rho) (value delta) ∧
 (0<value rho → 0<value delta → value delta ≤ 1 →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  PellRationalSelection.Approximates (valuesMatrix (phase rho delta x y) (root delta))
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))
   (value delta:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_data
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 exact ⟨hM rho delta x y,original_valuesMatrix rho delta x y,original_accuracy rho delta x y⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixResources
