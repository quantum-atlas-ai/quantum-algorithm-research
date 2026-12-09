import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalSchmidtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05WireWord
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual reciprocal-accuracy Schmidt gate words from the original N/rho/two vectors.
Precision, matrix, candidate generation, scores, complete selection and word
emission are computed internally. The arbitrary wire is physically preserved;
its ambient dimension is semantic, not another supplied word. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtReciprocalData
structure PreparationConstants where
 indexCoef : ℕ
 precisionH : ℕ
 precisionCoef : ℕ
 frame : SchmidtMatrixResources.PreparationConstants
 frameCoef : ℕ
structure Constants where
 preparation : PreparationConstants
 word : PellSelectedR05Word.Constants
structure WireConstants where
 preparation : PreparationConstants
 preparationCoef : ℕ
 word : PellSelectedR05WireWord.Constants

def indexTime (P : PreparationConstants) (N : ℕ) := P.indexCoef*PaidReciprocalPellIndex.sizeBudget N
def precisionTime (P : PreparationConstants) (N : ℕ) :=
 P.precisionCoef*PellCoordinatePrecisionResources.sizeBudget P.precisionH (indexBound N)
def matrixTime (P : PreparationConstants) (n N : ℕ) :=
 P.frameCoef*SchmidtMatrixResources.sizeBudget P.frame (dataInputWidth n N)
def sourceSize (P : PreparationConstants) (n N : ℕ) :=
 11120*(1+n)^2+100*(1+indexWidth N)^2+2000*(1+dataInputWidth n N)^2+
 100*(1+selectorWidth n N)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (indexTime P N)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (indexWidth N) (precisionTime P N)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (dataInputWidth n N) (matrixTime P n N)+100

def preparationSize (P : PreparationConstants) (n N : ℕ) :=
 (1+n)^2+sourceSize P n N+(1+selectorWidth n N)^2
def sizeBudget (P : Constants) (n N : ℕ) := preparationSize P.preparation n N+
 PellSelectedR05Word.budget P.word (selectorWidth n N) (qCap N)+1
def wireTime (P : WireConstants) (n N : ℕ) := P.preparationCoef*preparationSize P.preparation n N
def wireStageBudget (P : WireConstants) (n N : ℕ) :=
 PaidNaturalPrefixCall.sizeBudget n (selectorWidth n N) (wireTime P n N)
def wireBudget (P : WireConstants) (n N : ℕ) := wireStageBudget P n N+
 PellSelectedR05WireWord.budget P.word (n+selectorWidth n N) (qCap N)+1

def word {d : ℕ} (w : Fin d) (N : ℕ) (rho : Frac) (x y : Vec) :=
 FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (codes N rho x y))
def wireInput (w N : ℕ) (rho : Frac) (x y : Vec) := natBits w++input N rho x y

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- All charges are on the actual words produced from the original input,
including the two real handoffs and the preserved index copy. -/
theorem source_budget_bound (P : PreparationConstants) (N : ℕ) (rho : Frac) (x y : Vec) :
 PaidReciprocalSchmidtInput.budget N rho x y (indexTime P N) (precisionTime P N)
  (matrixTime P (input N rho x y).length N) ≤ sourceSize P (input N rho x y).length N := by
 let n:=(input N rho x y).length
 let K:=indexWidth N
 let F:=dataInputWidth n N
 let O:=selectorWidth n N
 let rest:=RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)++VectorNormRadiusData.encode y
 obtain ⟨hN,hr,hx,hy⟩:=input_components N rho x y
 have hbody:(RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)).length ≤ n:=rho_vectors_length N rho x y
 have hprefix:(GaussianCodec.encode (rho,x 0)++rest).length ≤ n:=by
  simp only [GaussianCodec.encode,VectorNormRadiusData.encode,List.length_append,rest] at hbody ⊢
  omega
 have hrest:rest.length ≤ n:=by
  simp only [VectorNormRadiusData.encode,List.length_append,rest] at hbody ⊢
  omega
 have hx0:(RedundantGridTable.encode (x 0)).length ≤ n:=
  (VectorNormRadiusData.coordinate_length x 0).trans hx
 have hk:(natBits (index N)).length ≤ K:=index_length N
 have hframe:(matrixInput N rho x y).length ≤ F:=matrixInput_length N rho x y
 have hm:(matrixWord N rho x y).length ≤ O:=by
  have h:(matrixWord N rho x y).length ≤ matrixWidth n N:=matrixWord_length N rho x y
  unfold O selectorWidth
  omega
 have hkO:(natBits (index N)).length ≤ O:=by unfold O selectorWidth;omega
 have hParity:PaidPellPrecisionParity.budget N (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) ≤ 1000*(1+n)^2:=
  PaidPellPrecisionParity.budget_bound _ _
 have hPrefix:GaussianPrefixInput.budget (rho,x 0) rest ≤ 10000*(1+n)^2:=
  (GaussianPrefixInput.budget_bound _ _).trans
   (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (Nat.add_le_add_left hprefix 1) 2))
 have hTransfer:20*(1+rest.length)^2 ≤ 20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hrest 1) 2)
 have hVecHand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode (x 0)).reverse rest.reverse
  (by simpa only [List.length_reverse] using hx0) (by simpa only [List.length_reverse] using hrest)
 have hCopy:PaidWordCopy.budget (natBits (index N)) ≤ 100*(1+K)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2))
 have hI:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length (indexTime P N) ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (indexTime P N):=
  raw_budget_mono hN (le_refl _)
 have hD:=raw_budget_mono hk (le_refl (precisionTime P N))
 have hF:=raw_budget_mono hframe (le_refl (matrixTime P n N))
 have hPack:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (precision N)) (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) [] ≤ 200*(1+F)^2:=by
  have hl:1+(RedundantGridTable.encode rho).length+(RedundantGridTable.encode (precision N)).length+
   (VectorNormRadiusData.encode x).length+(VectorNormRadiusData.encode y).length ≤ 1+F:=by
   rw [PaidReciprocalSchmidtInput.matrixInput_eq] at hframe
   simp only [List.length_append] at hframe
   omega
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,List.length_append,Nat.add_zero]
  simpa only [Nat.add_assoc] using Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hl 2)
 have hFinal:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (matrixWord N rho x y).reverse (natBits (index N)).reverse
  (by simpa only [List.length_reverse] using hm) (by simpa only [List.length_reverse] using hkO)
 unfold PaidReciprocalSchmidtInput.budget sourceSize
 change PaidPellPrecisionParity.budget N (RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))+20+
  GaussianPrefixInput.budget (rho,x 0) rest+20*(1+rest.length)^2+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (x 0)).reverse rest.reverse+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length (indexTime P N)+PaidWordCopy.budget (natBits (index N))+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (index N)).length (precisionTime P N)+
  PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho) (RedundantGridTable.encode (precision N))
   (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) []+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (matrixInput N rho x y).length (matrixTime P n N)+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (matrixWord N rho x y).reverse (natBits (index N)).reverse+1 ≤
  11120*(1+n)^2+100*(1+K)^2+2000*(1+F)^2+100*(1+O)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (indexTime P N)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget K (precisionTime P N)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget F (matrixTime P n N)+100
 omega

theorem preparationSize_mono (P : PreparationConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) :
 preparationSize P n N ≤ preparationSize P m M := by
 have hi:PaidReciprocalPellIndex.sizeBudget N ≤ PaidReciprocalPellIndex.sizeBudget M:=by
  unfold PaidReciprocalPellIndex.sizeBudget
  gcongr
 have hk:=indexWidth_mono hN
 have hd:=PellCoordinatePrecisionResources.sizeBudget_mono P.precisionH (indexBound_mono hN)
 have hfw:=dataInputWidth_mono hn hN
 have hf:=SchmidtMatrixResources.sizeBudget_mono P.frame hfw
 have ho:=selectorWidth_mono hn hN
 unfold preparationSize sourceSize indexTime precisionTime matrixTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The actual index, actual coordinate precision and complete original data
machine are chosen internally before any original N, rho or two vectors. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Frac) (x y : Vec),Runs M (input N rho x y) (selectorInput N rho x y)
  (coef*preparationSize P (input N rho x y).length N)
  (coef*preparationSize P (input N rho x y).length N) := by
 obtain ⟨qI,CI,I,hCI,hI⟩:=PaidReciprocalPellIndex.raw_index
 obtain ⟨qD,H,CD,D,hH,hCD,hD⟩:=PellCoordinatePrecisionResources.raw_precision
 obtain ⟨qF,PF,CF,F,hCF,hF⟩:=SchmidtMatrixResources.raw_data
 let P:PreparationConstants:=⟨CI,H,CD,PF,CF⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidReciprocalSchmidtInput.program I D F)
  PaidReciprocalSchmidtInput.rawSlot PaidReciprocalSchmidtInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro N rho x y
 let n:=(input N rho x y).length
 let tI:=indexTime P N
 let tD:=precisionTime P N
 let tF:=matrixTime P n N
 have hi:Runs I (natBits N) (natBits (index N)) tI tI:=hI N
 have hdFee:=Nat.mul_le_mul_left CD (PellCoordinatePrecisionResources.sizeBudget_mono H (index_le N))
 have hd:Runs D (natBits (index N)) (RedundantGridTable.encode (precision N)) tD tD:=
  runs_mono (hD (index N)) hdFee hdFee
 have hfFee:=Nat.mul_le_mul_left CF (SchmidtMatrixResources.sizeBudget_mono PF (matrixInput_length N rho x y))
 have hf:Runs F (matrixInput N rho x y) (matrixWord N rho x y) tF tF:=
  runs_mono (hF rho (precision N) x y) hfFee hfFee
 obtain ⟨ticks,hrun,hclock⟩:=PaidReciprocalSchmidtInput.source_exec I D F N rho x y tI tI tD tD tF tF hi hd hf
 have hh:=hM (input N rho x y) (selectorInput N rho x y) ticks default hrun
 have hb:=source_budget_bound P N rho x y
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidReciprocalSchmidtInput.program I D F) ticks
  (TM2.init PaidReciprocalSchmidtInput.rawSlot (input N rho x y).reverse) ≤ PaidReciprocalSchmidtInput.budget N rho x y tI tD tF at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (selectorInput_length N rho x y) 1) 2
 have hfRaw:(1+(input N rho x y).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidReciprocalSchmidtInput.program I D F) ticks
  (TM2.init PaidReciprocalSchmidtInput.rawSlot (input N rho x y).reverse)+(1+(selectorInput N rho x y).length)^2 ≤ preparationSize P n N:=by
  unfold preparationSize
  dsimp only [n,tI,tD,tF] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hfRaw) (Nat.mul_le_mul_left coef hfRaw)

theorem sizeBudget_mono (P : Constants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : sizeBudget P n N ≤ sizeBudget P m M :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation hn hN)
  (PellSelectedR05BudgetMonotonicity.budget_mono P.word (selectorWidth_mono hn hN) (qCap_mono hN))) 1

/-- All actual matrix and selection work is included; the output is the exact
original reciprocal-precision Schmidt code word on one qubit. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (N : ℕ) (rho : Frac) (x y : Vec),Runs M (input N rho x y) (word (0:Fin 1) N rho x y)
  (coef*sizeBudget P (input N rho x y).length N)
  (coef*sizeBudget P (input N rho x y).length N) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellSelectedR05Word.raw_selected_word
 let P:Constants:=⟨PI,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp only [coef];omega,?_⟩
 intro N rho x y
 let n:=(input N rho x y).length
 let U:=preparationSize PI n N
 let V:=PellSelectedR05Word.budget PW (selectorWidth n N) (qCap N)
 let B:=sizeBudget P n N
 have hi:Runs I (input N rho x y) (selectorInput N rho x y) (CI*U) (CI*U):=hI N rho x y
 have hSelector:(MatrixCodec.encode (matrix N rho x y)++natBits (index N)).length ≤ selectorWidth n N:=by
  rw [←selectorInput_eq]
  exact selectorInput_length N rho x y
 have hwFee:=Nat.mul_le_mul_left CW (PellSelectedR05BudgetMonotonicity.budget_mono PW
  hSelector (denominator_bound N))
 have hw:Runs W (selectorInput N rho x y) (word (0:Fin 1) N rho x y) (CW*V) (CW*V):=by
  rw [selectorInput_eq]
  exact runs_mono (hW (index N) (matrix N rho x y)) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CI*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CI*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CW hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsI:CI*U ≤ coef*B:=by omega
 have hsW:CW*V ≤ coef*B:=by omega
 exact compose_runs I W _ _ _ _ _ _ _ _ _ hi hw ht hsI hsW

theorem wireBudget_mono (P : WireConstants) {n m N M : ℕ} (hn:n ≤ m) (hN:N ≤ M) : wireBudget P n N ≤ wireBudget P m M := by
 have hp:=preparationSize_mono P.preparation hn hN
 have ho:=selectorWidth_mono hn hN
 have htime:wireTime P n N ≤ wireTime P m M:=Nat.mul_le_mul_left P.preparationCoef hp
 have hl:=PaidNaturalPrefixCall.sizeBudget_mono hn ho htime
 have hw:=PellSelectedR05WireWord.budget_mono P.word (Nat.add_le_add hn ho) (qCap_mono hN)
 exact Nat.add_le_add_right (Nat.add_le_add hl hw) 1

/-- A fixed machine before every ambient dimension, legal wire and original
N/rho/two vectors. Preserving the runtime wire is an actual paid prefix call. -/
theorem raw_wire_word :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ) (rho : Frac) (x y : Vec),
 Runs M (wireInput w.val N rho x y) (word w N rho x y)
  (coef*wireBudget P (wireInput w.val N rho x y).length N)
  (coef*wireBudget P (wireInput w.val N rho x y).length N) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellSelectedR05WireWord.raw_word
 let P:WireConstants:=⟨PI,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp only [coef];omega,?_⟩
 intro d w N rho x y
 let n:=(wireInput w.val N rho x y).length
 let body:=input N rho x y
 let out:=selectorInput N rho x y
 let time:=wireTime P n N
 let U:=wireStageBudget P n N
 let V:=PellSelectedR05WireWord.budget PW (n+selectorWidth n N) (qCap N)
 let B:=wireBudget P n N
 have hb:body.length ≤ n:=by dsimp only [body,n,wireInput];simp only [List.length_append];omega
 have hPFee:=Nat.mul_le_mul_left CI (preparationSize_mono PI hb (le_refl N))
 have hp:Runs I body out time time:=runs_mono (hI N rho x y) hPFee hPFee
 have hout:out.length ≤ selectorWidth n N:=
  (selectorInput_length N rho x y).trans (selectorWidth_mono hb (le_refl N))
 have liftFee:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hout (le_refl time))
 have hl:Runs L (wireInput w.val N rho x y) (natBits w.val++out) (CL*U) (CL*U):=
  runs_mono (hL w.val body out time time hp) liftFee liftFee
 have hWordInput:(PellSelectedR05WireWord.input w.val (matrix N rho x y) (index N)).length ≤ n+selectorWidth n N:=by
  have hWire:(natBits w.val).length ≤ n:=by
   dsimp only [n,wireInput];simp only [List.length_append];omega
  rw [PellSelectedR05WireWord.input,←selectorInput_eq]
  change (natBits w.val++out).length ≤ _
  simp only [List.length_append]
  omega
 have hwFee:=Nat.mul_le_mul_left CW (PellSelectedR05WireWord.budget_mono PW hWordInput (denominator_bound N))
 have hw:Runs W (natBits w.val++out) (word w N rho x y) (CW*V) (CW*V):=by
  dsimp only [out]
  rw [selectorInput_eq]
  exact runs_mono (hW d w (index N) (matrix N rho x y)) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hpos:1 ≤ B:=by omega
 have ht:CL*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CL*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CW hv)) hpos
   _=coef*B:=by dsimp only [coef];ring
 have hsL:CL*U ≤ coef*B:=by omega
 have hsW:CW*V ≤ coef*B:=by omega
 exact compose_runs L W _ _ _ _ _ _ _ _ _ hl hw ht hsL hsW

/-- The very same produced wire word has the original Schmidt guarantees.
The machine is independent of the wire, data, and normalized input state. -/
theorem raw_wire_certified :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (N : ℕ) (rho : Frac) (x y : Vec),
 Runs M (wireInput w.val N rho x y) (word w N rho x y)
  (coef*wireBudget P (wireInput w.val N rho x y).length N)
  (coef*wireBudget P (wireInput w.val N rho x y).length N) ∧
 FiniteAlgorithmContract.decodeWord d (word w N rho x y)=
  some (LocalMacroCompiler.onWire w (codes N rho x y)) ∧
 (0<N→0<value rho→
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)→
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)→
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))→
  ‖phase N rho x y‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes N rho x y)-phase N rho x y •
   UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<1/(N:ℝ) ∧
  (codes N rho x y).length<288*N ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ→
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
     (LocalMacroCompiler.onWire w (codes N rho x y))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
      (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm<2/(N:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w N rho x y
 refine ⟨hM d w N rho x y,FiniteAlgorithmContract.decodeWord_wordBits _,?_⟩
 intro hN hρ hx hy hg
 obtain ⟨hp,he,hl⟩:=SchmidtReciprocalData.compile_schmidt N rho x y hN hρ hx hy hg
 exact ⟨hp,he,hl,fun ψ hψ=>SchmidtReciprocalData.compile_wire_density w N rho x y hN hρ hx hy hg ψ hψ⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
