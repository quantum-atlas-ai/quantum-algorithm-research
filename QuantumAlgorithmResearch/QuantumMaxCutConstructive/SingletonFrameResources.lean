import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonSignedVector
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicFrameResources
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

/-! Actual singleton frame words from original stored accuracy, radius,
runtime branch bit and vector. The signed-vector child and frame-word machine
are both executed, and an arbitrary wire is retained by a paid prefix lift. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonFrameData

structure PreparationConstants where
 signedCoef : ℕ
structure Constants where
 preparation : PreparationConstants
 word : DyadicFrameResources.Constants
structure WireConstants where
 preparation : PreparationConstants
 preparationCoef : ℕ
 word : DyadicFrameResources.WireConstants

def signedTime (P : PreparationConstants) (n : ℕ) := P.signedCoef*(1+n)^2
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 10220*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (signedTime P n)+1
def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+preparedWidth n)^2
def sizeBudget (P : Constants) (n : ℕ) (z : Frac) :=
 preparationSize P.preparation n+DyadicFrameResources.sizeBudget P.word (preparedWidth n) z+1
def wireTime (P : WireConstants) (n : ℕ) := P.preparationCoef*preparationSize P.preparation n
def wireStageBudget (P : WireConstants) (n : ℕ) :=
 PaidNaturalPrefixCall.sizeBudget n (preparedWidth n) (wireTime P n)
def wireBudget (P : WireConstants) (n : ℕ) (z : Frac) := wireStageBudget P n+
 DyadicFrameResources.wireBudget P.word (n+preparedWidth n) z+1

def word {d : ℕ} (w : Fin d) (z rho : Frac) (b : Bool) (x : Vec) :=
 DyadicFrameResources.word w z rho (signed b x)
def wireInput (w : ℕ) (z rho : Frac) (b : Bool) (x : Vec) := natBits w++input z rho b x

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Prefix parsing, the signed child, transfers and both handoffs are paid. -/
theorem source_budget_bound (P : PreparationConstants) (z rho : Frac) (b : Bool) (x : Vec) :
 PaidSingletonFrameInput.budget z rho b x (signedTime P (input z rho b x).length) ≤
 sourceSize P (input z rho b x).length := by
 let n:=(input z rho b x).length
 let tail:=SingletonSignedVectorData.input b x
 have hparts:(RedundantGridTable.encode z).length+(RedundantGridTable.encode rho).length+tail.length=n:=by
  simp [n,input,GaussianCodec.encode,tail,List.length_append,Nat.add_assoc]
 have hz:(RedundantGridTable.encode z).length ≤ n:=by omega
 have hr:(RedundantGridTable.encode rho).length ≤ n:=by omega
 have ht:tail.length ≤ n:=by omega
 have hg:(GaussianCodec.encode (z,rho)).length ≤ n:=by
  simp only [GaussianCodec.encode,List.length_append]
  omega
 have hs:(SingletonSignedVectorData.output b x).length ≤ n:=by
  have h:=SingletonSignedVectorData.input_length b x
  dsimp only [tail] at ht
  omega
 have hp:GaussianPrefixInput.budget (z,rho) tail ≤ 10000*(1+n)^2:=by
  have h:=GaussianPrefixInput.budget_bound (z,rho) tail
  have hi:(GaussianPrefixInput.input (z,rho) tail).length=n:=by
   simp [n,input,GaussianPrefixInput.input,tail]
  unfold GaussianPrefixInput.input at hi
  simpa only [hi] using h
 have htfee:20*(1+tail.length)^2 ≤ 20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 have hfirst:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode z).reverse (RedundantGridTable.encode rho).reverse
  (by simpa only [List.length_reverse] using hz) (by simpa only [List.length_reverse] using hr)
 have hcall:=raw_budget_mono ht (le_refl (signedTime P n))
 have hfinish:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (GaussianCodec.encode (z,rho)).reverse (SingletonSignedVectorData.output b x).reverse
  (by simpa only [List.length_reverse] using hg) (by simpa only [List.length_reverse] using hs)
 unfold PaidSingletonFrameInput.budget sourceSize
 simp only [PaidSingletonFrameInput.signInput,PaidSingletonFrameInput.signOutput]
 dsimp only [n,tail] at *
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 preparationSize P m ≤ preparationSize P n := by
 have hw:=preparedWidth_mono h
 unfold preparationSize sourceSize signedTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- A fixed raw machine converts the original runtime bit into signed input. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (b : Bool) (x : Vec), Runs M (input z rho b x) (prepared z rho b x)
  (coef*preparationSize P (input z rho b x).length)
  (coef*preparationSize P (input z rho b x).length) := by
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidSingletonSignedVector.raw_signed
 let P:PreparationConstants:=⟨CS⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidSingletonFrameInput.program S)
  PaidSingletonFrameInput.rawSlot PaidSingletonFrameInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho b x
 let n:=(input z rho b x).length
 let t:=signedTime P n
 have hs:(SingletonSignedVectorData.input b x).length ≤ n:=(input_components z rho b x).2.2
 have hf:=Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (Nat.add_le_add_left hs 1) 2)
 have hd:Runs S (SingletonSignedVectorData.input b x) (SingletonSignedVectorData.output b x) t t:=
  runs_mono (hS b x) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidSingletonFrameInput.source_exec S z rho b x t t hd
 have hh:=hM (input z rho b x) (prepared z rho b x) ticks default hrun
 have hb:=source_budget_bound P z rho b x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonFrameInput.program S) ticks
  (TM2.init PaidSingletonFrameInput.rawSlot (input z rho b x).reverse) ≤
  PaidSingletonFrameInput.budget z rho b x t at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (prepared_length z rho b x) 1) 2
 have hraw:(1+(input z rho b x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonFrameInput.program S) ticks
  (TM2.init PaidSingletonFrameInput.rawSlot (input z rho b x).reverse)+(1+(prepared z rho b x).length)^2 ≤
  preparationSize P n:=by
  unfold preparationSize
  dsimp only [n,t] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hraw) (Nat.mul_le_mul_left coef hraw)

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) (z : Frac) : sizeBudget P m z ≤ sizeBudget P n z :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation h)
  (DyadicFrameResources.sizeBudget_mono P.word (preparedWidth_mono h) z)) 1

/-- Actual wire-0 singleton word, with neither branch nor signed vector supplied. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (b : Bool) (x : Vec), Runs M (input z rho b x) (word (0:Fin 1) z rho b x)
  (coef*sizeBudget P (input z rho b x).length z)
  (coef*sizeBudget P (input z rho b x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=DyadicFrameResources.raw_word
 let P:Constants:=⟨PI,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp [coef];omega,?_⟩
 intro z rho b x
 let n:=(input z rho b x).length
 let U:=preparationSize PI n
 let V:=DyadicFrameResources.sizeBudget PW (preparedWidth n) z
 let B:=sizeBudget P n z
 have hi:Runs I (input z rho b x) (prepared z rho b x) (CI*U) (CI*U):=hI z rho b x
 have hwFee:=Nat.mul_le_mul_left CW (DyadicFrameResources.sizeBudget_mono PW (prepared_length z rho b x) z)
 have hw:Runs W (prepared z rho b x) (word (0:Fin 1) z rho b x) (CW*V) (CW*V):=
  runs_mono (hW z rho (signed b x)) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CI*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CI*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CW hv)) hb
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qI qW I W) (input z rho b x) (word (0:Fin 1) z rho b x) (coef*B) (coef*B)
 exact compose_runs I W _ _ _ _ _ _ _ _ _ hi hw ht (by omega) (by omega)

theorem wireBudget_mono (P : WireConstants) {m n : ℕ} (h:m ≤ n) (z : Frac) :
 wireBudget P m z ≤ wireBudget P n z := by
 have hp:=preparationSize_mono P.preparation h
 have ho:=preparedWidth_mono h
 have htime:wireTime P m ≤ wireTime P n:=Nat.mul_le_mul_left P.preparationCoef hp
 have hl:=PaidNaturalPrefixCall.sizeBudget_mono h ho htime
 have hw:=DyadicFrameResources.wireBudget_mono P.word (Nat.add_le_add h ho) z
 exact Nat.add_le_add_right (Nat.add_le_add hl hw) 1

/-- The actual wire prefix is retained by a paid lift. -/
theorem raw_wire_word :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (b : Bool) (x : Vec),
 Runs M (wireInput w.val z rho b x) (word w z rho b x)
  (coef*wireBudget P (wireInput w.val z rho b x).length z)
  (coef*wireBudget P (wireInput w.val z rho b x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=DyadicFrameResources.raw_wire_word
 let P:WireConstants:=⟨PI,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp [coef];omega,?_⟩
 intro d w z rho b x
 let n:=(wireInput w.val z rho b x).length
 let body:=input z rho b x
 let out:=prepared z rho b x
 let time:=wireTime P n
 let U:=wireStageBudget P n
 let V:=DyadicFrameResources.wireBudget PW (n+preparedWidth n) z
 let B:=wireBudget P n z
 have hb:body.length ≤ n:=by dsimp [body,n,wireInput];simp only [List.length_append];omega
 have hPFee:=Nat.mul_le_mul_left CI (preparationSize_mono PI hb)
 have hp:Runs I body out time time:=runs_mono (hI z rho b x) hPFee hPFee
 have hout:out.length ≤ preparedWidth n:=
  (prepared_length z rho b x).trans (preparedWidth_mono hb)
 have liftFee:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hout (le_refl time))
 have hl:Runs L (wireInput w.val z rho b x) (natBits w.val++out) (CL*U) (CL*U):=
  runs_mono (hL w.val body out time time hp) liftFee liftFee
 have hwlen:(DyadicFrameResources.wireInput w.val z rho (signed b x)).length ≤ n+preparedWidth n:=by
  have hWire:(natBits w.val).length ≤ n:=by dsimp [n,wireInput];simp only [List.length_append];omega
  change (natBits w.val++out).length ≤ _
  simp only [List.length_append]
  omega
 have hwFee:=Nat.mul_le_mul_left CW (DyadicFrameResources.wireBudget_mono PW hwlen z)
 have hw:Runs W (natBits w.val++out) (word w z rho b x) (CW*V) (CW*V):=
  runs_mono (hW d w z rho (signed b x)) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hpos:1 ≤ B:=by omega
 have ht:CL*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CL*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CW hv)) hpos
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qL qW L W) (wireInput w.val z rho b x) (word w z rho b x) (coef*B) (coef*B)
 exact compose_runs L W _ _ _ _ _ _ _ _ _ hl hw ht (by omega) (by omega)

/-- The same actual output decodes and has the original singleton target
and requested accuracy under the original radius and norm hypotheses. -/
theorem raw_wire_certified :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (b : Bool) (x : Vec),
 Runs M (wireInput w.val z rho b x) (word w z rho b x)
  (coef*wireBudget P (wireInput w.val z rho b x).length z)
  (coef*wireBudget P (wireInput w.val z rho b x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (word w z rho b x)=
  some (LocalMacroCompiler.onWire w (codes z rho b x)) ∧
 (0<value z → value z≤1 → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho b x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho b x)-phase z rho b x •
   UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b)‖<(value z:ℝ) ∧
  ((codes z rho b x).length:ℚ)<1152/value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho b x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b))) ψ)).traceNorm < 2*(value z:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho b x
 refine ⟨hM d w z rho b x,FiniteAlgorithmContract.decodeWord_wordBits _,?_⟩
 intro hz hz1 hρ hx
 obtain ⟨hp,he,hl⟩:=SingletonFrameData.compile_singleton z rho b x hz hz1 hρ hx
 exact ⟨hp,he,hl,fun ψ hψ=>SingletonFrameData.compile_wire_density w z rho b x hz hρ hx ψ hψ⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameResources
