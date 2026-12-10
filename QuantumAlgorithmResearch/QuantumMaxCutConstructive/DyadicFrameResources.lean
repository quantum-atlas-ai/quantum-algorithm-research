import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameResources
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

/-! Actual frame words from stored rational accuracy and the original vector.
The same dyadic input program processes the actual single-vector tail. The
wire is physically retained and no denominator or child run is supplied. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicFrameData

structure PreparationConstants where
 accuracy : ClogCeilResources.Constants
 accuracyCoef : ℕ
structure Constants where
 preparation : PreparationConstants
 word : ReciprocalFrameResources.Constants
structure WireConstants where
 preparation : PreparationConstants
 preparationCoef : ℕ
 word : ReciprocalFrameResources.WireConstants

def accuracyTime (P : PreparationConstants) (n : ℕ) :=
 P.accuracyCoef*DyadicAccuracyResources.sizeBudget P.accuracy n
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 10120*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (accuracyTime P n)+
 100*(1+preparedWidth n)^2+1
def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+preparedWidth n)^2
def sizeBudget (P : Constants) (n : ℕ) (z : Frac) :=
 preparationSize P.preparation n+ReciprocalFrameResources.sizeBudget P.word (preparedWidth n) (N z)+1
def wireTime (P : WireConstants) (n : ℕ) := P.preparationCoef*preparationSize P.preparation n
def wireStageBudget (P : WireConstants) (n : ℕ) :=
 PaidNaturalPrefixCall.sizeBudget n (preparedWidth n) (wireTime P n)
def wireBudget (P : WireConstants) (n : ℕ) (z : Frac) := wireStageBudget P n+
 ReciprocalFrameResources.wireBudget P.word (n+preparedWidth n) (N z)+1

def word {d : ℕ} (w : Fin d) (z rho : Frac) (x : Vec) :=
 ReciprocalFrameResources.word w (N z) rho x
def wireInput (w : ℕ) (z rho : Frac) (x : Vec) := natBits w++input z rho x

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Both handoffs and the accuracy child are charged on the actual words. -/
theorem source_budget_bound (P : PreparationConstants) (z rho : Frac) (x : Vec) :
 PaidDyadicSchmidtInput.budgetTail z rho (VectorNormRadiusData.encode x)
  (accuracyTime P (input z rho x).length) ≤ sourceSize P (input z rho x).length := by
 let n:=(input z rho x).length
 let W:=preparedWidth n
 let tail:=VectorNormRadiusData.encode x
 have hparts:(RedundantGridTable.encode z).length+(RedundantGridTable.encode rho).length+tail.length=n:=by
  simp [n,input,GaussianCodec.encode,tail,List.length_append,Nat.add_assoc]
 have hz:(RedundantGridTable.encode z).length ≤ n:=by omega
 have hr:(RedundantGridTable.encode rho).length ≤ n:=by omega
 have ht:tail.length ≤ n:=by omega
 have hb:(body rho x).length ≤ W:=by
  change (RedundantGridTable.encode rho++tail).length ≤ W
  simp only [List.length_append]
  unfold W preparedWidth
  omega
 have hn:(natBits (N z)).length ≤ W:=by
  have h:=DyadicAccuracyResources.output_length z
  change (natBits (N z)).length ≤ 2*(RedundantGridTable.encode z).length+9 at h
  unfold W preparedWidth
  omega
 have hp:GaussianPrefixInput.budget (z,rho) tail ≤ 10000*(1+n)^2:=by
  have h:=GaussianPrefixInput.budget_bound (z,rho) tail
  have hi:(GaussianPrefixInput.input (z,rho) tail).length=n:=by
   simp [n,input,GaussianPrefixInput.input,tail]
  unfold GaussianPrefixInput.input at hi
  simpa only [hi] using h
 have htfee:20*(1+tail.length)^2 ≤ 20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 have hbody:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode rho).reverse tail.reverse
  (by simpa only [List.length_reverse] using hr) (by simpa only [List.length_reverse] using ht)
 have hcall:=raw_budget_mono hz (le_refl (accuracyTime P n))
 have hfinish:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (natBits (N z)).reverse (body rho x).reverse
  (by simpa only [List.length_reverse] using hn) (by simpa only [List.length_reverse] using hb)
 unfold PaidDyadicSchmidtInput.budgetTail sourceSize
 simp only [body,N,DyadicSchmidtData.N] at hfinish ⊢
 dsimp only [n,W,tail] at *
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 preparationSize P m ≤ preparationSize P n := by
 have hp:=DyadicAccuracyResources.sizeBudget_mono P.accuracy h
 have hw:=preparedWidth_mono h
 unfold preparationSize sourceSize accuracyTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The same actual stack program constructs the frame input with one tail. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (x : Vec), Runs M (input z rho x) (prepared z rho x)
  (coef*preparationSize P (input z rho x).length)
  (coef*preparationSize P (input z rho x).length) := by
 obtain ⟨qD,PD,CD,D,hCD,hD⟩:=DyadicAccuracyResources.raw_denominator
 let P:PreparationConstants:=⟨PD,CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidDyadicSchmidtInput.program D)
  PaidDyadicSchmidtInput.rawSlot PaidDyadicSchmidtInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho x
 let n:=(input z rho x).length
 let t:=accuracyTime P n
 have hz:(RedundantGridTable.encode z).length ≤ n:=by
  simp [n,input,GaussianCodec.encode,List.length_append]
 have hf:=Nat.mul_le_mul_left CD (DyadicAccuracyResources.sizeBudget_mono PD hz)
 have hd:Runs D (RedundantGridTable.encode z) (natBits (N z)) t t:=
  runs_mono (hD z) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidDyadicSchmidtInput.source_exec_tail D z rho (VectorNormRadiusData.encode x) t t hd
 have hh:=hM (input z rho x) (prepared z rho x) ticks default hrun
 have hb:=source_budget_bound P z rho x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSchmidtInput.program D) ticks
  (TM2.init PaidDyadicSchmidtInput.rawSlot (input z rho x).reverse) ≤
  PaidDyadicSchmidtInput.budgetTail z rho (VectorNormRadiusData.encode x) t at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (prepared_length z rho x) 1) 2
 have hraw:(1+(input z rho x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSchmidtInput.program D) ticks
  (TM2.init PaidDyadicSchmidtInput.rawSlot (input z rho x).reverse)+(1+(prepared z rho x).length)^2 ≤
  preparationSize P n:=by
  unfold preparationSize
  dsimp only [n,t] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hraw) (Nat.mul_le_mul_left coef hraw)

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) (z : Frac) : sizeBudget P m z ≤ sizeBudget P n z :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation h)
  (ReciprocalFrameResources.sizeBudget_mono P.word (preparedWidth_mono h) (le_refl (N z)))) 1

/-- From original rational accuracy and vector to the actual wire-0 word. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (x : Vec), Runs M (input z rho x) (word (0:Fin 1) z rho x)
  (coef*sizeBudget P (input z rho x).length z)
  (coef*sizeBudget P (input z rho x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=ReciprocalFrameResources.raw_word
 let P:Constants:=⟨PI,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp [coef];omega,?_⟩
 intro z rho x
 let n:=(input z rho x).length
 let U:=preparationSize PI n
 let V:=ReciprocalFrameResources.sizeBudget PW (preparedWidth n) (N z)
 let B:=sizeBudget P n z
 have hi:Runs I (input z rho x) (prepared z rho x) (CI*U) (CI*U):=hI z rho x
 have hwFee:=Nat.mul_le_mul_left CW (ReciprocalFrameResources.sizeBudget_mono PW
  (prepared_length z rho x) (le_refl (N z)))
 have hw:Runs W (prepared z rho x) (word (0:Fin 1) z rho x) (CW*V) (CW*V):=
  runs_mono (hW (N z) rho x) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CI*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CI*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CW hv)) hb
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qI qW I W) (input z rho x) (word (0:Fin 1) z rho x) (coef*B) (coef*B)
 exact compose_runs I W _ _ _ _ _ _ _ _ _ hi hw ht (by omega) (by omega)

theorem wireBudget_mono (P : WireConstants) {m n : ℕ} (h:m ≤ n) (z : Frac) :
 wireBudget P m z ≤ wireBudget P n z := by
 have hp:=preparationSize_mono P.preparation h
 have ho:=preparedWidth_mono h
 have htime:wireTime P m ≤ wireTime P n:=Nat.mul_le_mul_left P.preparationCoef hp
 have hl:=PaidNaturalPrefixCall.sizeBudget_mono h ho htime
 have hw:=ReciprocalFrameResources.wireBudget_mono P.word (Nat.add_le_add h ho) (le_refl (N z))
 exact Nat.add_le_add_right (Nat.add_le_add hl hw) 1

/-- Wire indices are retained by the paid prefix-lift. -/
theorem raw_wire_word :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (x : Vec),
 Runs M (wireInput w.val z rho x) (word w z rho x)
  (coef*wireBudget P (wireInput w.val z rho x).length z)
  (coef*wireBudget P (wireInput w.val z rho x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=ReciprocalFrameResources.raw_wire_word
 let P:WireConstants:=⟨PI,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp [coef];omega,?_⟩
 intro d w z rho x
 let n:=(wireInput w.val z rho x).length
 let body:=input z rho x
 let out:=prepared z rho x
 let time:=wireTime P n
 let U:=wireStageBudget P n
 let V:=ReciprocalFrameResources.wireBudget PW (n+preparedWidth n) (N z)
 let B:=wireBudget P n z
 have hb:body.length ≤ n:=by dsimp [body,n,wireInput];simp only [List.length_append];omega
 have hPFee:=Nat.mul_le_mul_left CI (preparationSize_mono PI hb)
 have hp:Runs I body out time time:=runs_mono (hI z rho x) hPFee hPFee
 have hout:out.length ≤ preparedWidth n:=
  (prepared_length z rho x).trans (preparedWidth_mono hb)
 have liftFee:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hout (le_refl time))
 have hl:Runs L (wireInput w.val z rho x) (natBits w.val++out) (CL*U) (CL*U):=
  runs_mono (hL w.val body out time time hp) liftFee liftFee
 have hwlen:(ReciprocalFrameResources.wireInput w.val (N z) rho x).length ≤ n+preparedWidth n:=by
  have hWire:(natBits w.val).length ≤ n:=by dsimp [n,wireInput];simp only [List.length_append];omega
  change (natBits w.val++out).length ≤ _
  simp only [List.length_append]
  omega
 have hwFee:=Nat.mul_le_mul_left CW (ReciprocalFrameResources.wireBudget_mono PW hwlen (le_refl (N z)))
 have hw:Runs W (natBits w.val++out) (word w z rho x) (CW*V) (CW*V):=
  runs_mono (hW d w (N z) rho x) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hpos:1 ≤ B:=by omega
 have ht:CL*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CL*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CW hv)) hpos
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qL qW L W) (wireInput w.val z rho x) (word w z rho x) (coef*B) (coef*B)
 exact compose_runs L W _ _ _ _ _ _ _ _ _ hl hw ht (by omega) (by omega)

/-- The same bytes decode to the finer-accuracy word and meet the original
requested error under the original positive-radius and norm hypotheses. -/
theorem raw_wire_certified :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (x : Vec),
 Runs M (wireInput w.val z rho x) (word w z rho x)
  (coef*wireBudget P (wireInput w.val z rho x).length z)
  (coef*wireBudget P (wireInput w.val z rho x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (word w z rho x)=
  some (LocalMacroCompiler.onWire w (codes z rho x)) ∧
 (0<value z → value z≤1 → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho x)-phase z rho x •
   spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖<(value z:ℝ) ∧
  ((codes z rho x).length:ℚ)<1152/value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))) ψ)).traceNorm < 2*(value z:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho x
 refine ⟨hM d w z rho x,FiniteAlgorithmContract.decodeWord_wordBits _,?_⟩
 intro hz hz1 hρ hx
 obtain ⟨hp,he,hl⟩:=DyadicFrameData.compile_frame z rho x hz hz1 hρ hx
 exact ⟨hp,he,hl,fun ψ hψ=>DyadicFrameData.compile_wire_density w z rho x hz hρ hx ψ hψ⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameResources
