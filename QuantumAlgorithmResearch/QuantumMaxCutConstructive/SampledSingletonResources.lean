import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameResources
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

/-! One original MSB fair block is physically decoded and its actual bit
enters the complete singleton wire-word machine. No bit, signed vector or
precomputed child execution is supplied as input. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SampledSingletonData

structure PreparationConstants where
 coinCoef : ℕ
structure Constants where
 preparation : PreparationConstants
 word : SingletonFrameResources.Constants
structure WireConstants where
 preparation : PreparationConstants
 preparationCoef : ℕ
 word : SingletonFrameResources.WireConstants

def coinTime (P : PreparationConstants) (n : ℕ) := P.coinCoef*(1+n)^4
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 10220*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coinTime P n)+1
def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+n)^2
def sizeBudget (P : Constants) (n : ℕ) (z : Frac) :=
 preparationSize P.preparation n+SingletonFrameResources.sizeBudget P.word n z+1
def wireTime (P : WireConstants) (n : ℕ) := P.preparationCoef*preparationSize P.preparation n
def wireStageBudget (P : WireConstants) (n : ℕ) := PaidNaturalPrefixCall.sizeBudget n n (wireTime P n)
def wireBudget (P : WireConstants) (n : ℕ) (z : Frac) := wireStageBudget P n+
 SingletonFrameResources.wireBudget P.word (n+n) z+1
def word {d : ℕ} (w : Fin d) (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 SingletonFrameResources.word w z rho (bit a bits) x
def wireInput (w : ℕ) (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec) :=
 natBits w++input z rho a bits x

private theorem raw_budget_mono {m n t u : ℕ} (hm:m≤n) (ht:t≤u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Actual coin decoding, transfer, both handoffs and the child raw-call
simulation are bounded in the real original-input length. -/
theorem source_budget_bound (P : PreparationConstants) (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec) :
 PaidSingletonFrameInput.budgetTail z rho (SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x))
  (SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x))
  (coinTime P (input z rho a bits x).length) ≤ sourceSize P (input z rho a bits x).length := by
 let n:=(input z rho a bits x).length
 let tail:=SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x)
 let out:=SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x)
 have hparts:(RedundantGridTable.encode z).length+(RedundantGridTable.encode rho).length+tail.length=n:=by
  simp [n,input,GaussianCodec.encode,tail,List.length_append,Nat.add_assoc]
 have hz:(RedundantGridTable.encode z).length≤n:=by omega
 have hr:(RedundantGridTable.encode rho).length≤n:=by omega
 have ht:tail.length≤n:=by omega
 have hg:(GaussianCodec.encode (z,rho)).length≤n:=by
  simp only [GaussianCodec.encode,List.length_append]
  omega
 have ho:out.length≤n:=(SingletonCoinPrefixData.output_length_le a bits _).trans ht
 have hp:GaussianPrefixInput.budget (z,rho) tail≤10000*(1+n)^2:=by
  have h:=GaussianPrefixInput.budget_bound (z,rho) tail
  have hi:(GaussianPrefixInput.input (z,rho) tail).length=n:=by
   simp [n,input,GaussianPrefixInput.input,tail]
  unfold GaussianPrefixInput.input at hi
  simpa only [hi] using h
 have htransfer:20*(1+tail.length)^2≤20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 have hcall:=raw_budget_mono ht (le_refl (coinTime P n))
 have hfirst:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode z).reverse (RedundantGridTable.encode rho).reverse
  (by simpa only [List.length_reverse] using hz) (by simpa only [List.length_reverse] using hr)
 have hlast:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (GaussianCodec.encode (z,rho)).reverse out.reverse
  (by simpa only [List.length_reverse] using hg) (by simpa only [List.length_reverse] using ho)
 unfold PaidSingletonFrameInput.budgetTail sourceSize
 change GaussianPrefixInput.budget (z,rho) tail+20*(1+tail.length)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget tail.length (coinTime P n)+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode z).reverse (RedundantGridTable.encode rho).reverse+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (GaussianCodec.encode (z,rho)).reverse out.reverse+1 ≤
  10220*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coinTime P n)+1
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m≤n) :
 preparationSize P m ≤ preparationSize P n := by
 unfold preparationSize sourceSize coinTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The quadratic simulation charge is retained when an already quartic
coin-prefix child is called; a uniform eighth-degree preparation bound follows. -/
def preparationCoef (P : PreparationConstants) := 10223+10050*(1+P.coinCoef)^2

theorem preparationSize_eighth (P : PreparationConstants) (n : ℕ) :
 preparationSize P n ≤ preparationCoef P*(1+n)^8 := by
 let B:=1+n
 have hB:1≤B:=by dsimp [B];omega
 have h14:B≤B^4:=Nat.le_self_pow (by decide) _
 have h28:B^2≤B^8:=Nat.pow_le_pow_right hB (by decide)
 have h8:1≤B^8:=Nat.one_le_pow 8 B hB
 have hi:B+P.coinCoef*B^4≤(1+P.coinCoef)*B^4:=by nlinarith only [h14]
 have hc:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coinTime P n)≤10050*(1+P.coinCoef)^2*B^8:=by
  calc
   _=10050*(B+P.coinCoef*B^4)^2:=rfl
   _≤10050*((1+P.coinCoef)*B^4)^2:=Nat.mul_le_mul_left 10050 (Nat.pow_le_pow_left hi 2)
   _=10050*(1+P.coinCoef)^2*B^8:=by ring
 have hq:=Nat.mul_le_mul_left 10222 h28
 have hh:B^2+(10220*B^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coinTime P n)+1)+B^2 ≤
  10222*B^2+10050*(1+P.coinCoef)^2*B^8+1:=by omega
 change B^2+(10220*B^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (coinTime P n)+1)+B^2 ≤
  (10223+10050*(1+P.coinCoef)^2)*B^8
 calc
  _≤10222*B^2+10050*(1+P.coinCoef)^2*B^8+1:=hh
  _≤10222*B^8+10050*(1+P.coinCoef)^2*B^8+B^8:=by omega
  _=(10223+10050*(1+P.coinCoef)^2)*B^8:=by ring

/-- The fixed preparation machine generates the real coin bit from the block
and retains the original accuracy, radius and vector for the frame machine. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec), Runs M (input z rho a bits x) (prepared z rho a bits x)
  (coef*preparationSize P (input z rho a bits x).length)
  (coef*preparationSize P (input z rho a bits x).length) := by
 obtain ⟨qD,CD,D,hCD,hD⟩:=SingletonCoinPrefixResources.raw_prefix_polynomial
 let P:PreparationConstants:=⟨CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidSingletonFrameInput.program D)
  PaidSingletonFrameInput.rawSlot PaidSingletonFrameInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho a bits x
 let n:=(input z rho a bits x).length
 let tail:=SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x)
 let out:=SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x)
 let t:=coinTime P n
 have ht:tail.length≤n:=by
  dsimp only [tail,n,input,GaussianCodec.encode]
  simp only [List.length_append]
  omega
 have hf:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 4)
 have hd:Runs D tail out t t:=runs_mono (hD a bits (VectorNormRadiusData.encode x)) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidSingletonFrameInput.source_exec_tail D z rho tail out t t hd
 have hh:=hM (input z rho a bits x) (prepared z rho a bits x) ticks default hrun
 have hb:=source_budget_bound P z rho a bits x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonFrameInput.program D) ticks
  (TM2.init PaidSingletonFrameInput.rawSlot (input z rho a bits x).reverse) ≤
  PaidSingletonFrameInput.budgetTail z rho tail out t at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (prepared_length z rho a bits x) 1) 2
 change (1+(prepared z rho a bits x).length)^2 ≤ (1+(input z rho a bits x).length)^2 at ho
 have hraw:(1+(input z rho a bits x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonFrameInput.program D) ticks
  (TM2.init PaidSingletonFrameInput.rawSlot (input z rho a bits x).reverse)+(1+(prepared z rho a bits x).length)^2 ≤
  preparationSize P n:=by
  unfold preparationSize
  dsimp only [n,t,tail,out] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hraw) (Nat.mul_le_mul_left coef hraw)

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) (z : Frac) : sizeBudget P m z ≤ sizeBudget P n z :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation h)
  (SingletonFrameResources.sizeBudget_mono P.word h z)) 1

/-- Actual wire-0 singleton word from the original fair block. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec), Runs M (input z rho a bits x) (word (0:Fin 1) z rho a bits x)
  (coef*sizeBudget P (input z rho a bits x).length z)
  (coef*sizeBudget P (input z rho a bits x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=SingletonFrameResources.raw_word
 let P:Constants:=⟨PI,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp [coef];omega,?_⟩
 intro z rho a bits x
 let n:=(input z rho a bits x).length
 let U:=preparationSize PI n
 let V:=SingletonFrameResources.sizeBudget PW n z
 let B:=sizeBudget P n z
 have hi:Runs I (input z rho a bits x) (prepared z rho a bits x) (CI*U) (CI*U):=hI z rho a bits x
 have hwFee:=Nat.mul_le_mul_left CW (SingletonFrameResources.sizeBudget_mono PW (prepared_length z rho a bits x) z)
 have hw:Runs W (prepared z rho a bits x) (word (0:Fin 1) z rho a bits x) (CW*V) (CW*V):=
  runs_mono (hW z rho (bit a bits) x) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U≤B:=by omega
 have hv:V≤B:=by omega
 have hp:1≤B:=by omega
 have ht:CI*U+CW*V+1≤coef*B:=by
  calc
   _≤CI*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CW hv)) hp
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qI qW I W) (input z rho a bits x) (word (0:Fin 1) z rho a bits x) (coef*B) (coef*B)
 exact compose_runs I W _ _ _ _ _ _ _ _ _ hi hw ht (by omega) (by omega)

theorem wireBudget_mono (P : WireConstants) {m n : ℕ} (h:m≤n) (z : Frac) : wireBudget P m z ≤ wireBudget P n z := by
 have hp:=preparationSize_mono P.preparation h
 have htime:wireTime P m≤wireTime P n:=Nat.mul_le_mul_left P.preparationCoef hp
 have hl:=PaidNaturalPrefixCall.sizeBudget_mono h h htime
 have hw:=SingletonFrameResources.wireBudget_mono P.word (Nat.add_le_add h h) z
 exact Nat.add_le_add_right (Nat.add_le_add hl hw) 1

/-- The runtime wire is physically retained through the actual coin call. -/
theorem raw_wire_word :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec),
 Runs M (wireInput w.val z rho a bits x) (word w z rho a bits x)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=SingletonFrameResources.raw_wire_word
 let P:WireConstants:=⟨PI,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp [coef];omega,?_⟩
 intro d w z rho a bits x
 let n:=(wireInput w.val z rho a bits x).length
 let body:=input z rho a bits x
 let out:=prepared z rho a bits x
 let time:=wireTime P n
 let U:=wireStageBudget P n
 let V:=SingletonFrameResources.wireBudget PW (n+n) z
 let B:=wireBudget P n z
 have hb:body.length≤n:=by dsimp [body,n,wireInput];simp only [List.length_append];omega
 have hPFee:=Nat.mul_le_mul_left CI (preparationSize_mono PI hb)
 have hp:Runs I body out time time:=runs_mono (hI z rho a bits x) hPFee hPFee
 have hout:out.length≤n:=(prepared_length z rho a bits x).trans hb
 have liftFee:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hout (le_refl time))
 have hl:Runs L (wireInput w.val z rho a bits x) (natBits w.val++out) (CL*U) (CL*U):=
  runs_mono (hL w.val body out time time hp) liftFee liftFee
 have hwlen:(SingletonFrameResources.wireInput w.val z rho (bit a bits) x).length≤n+n:=by
  have hWire:(natBits w.val).length≤n:=by dsimp [n,wireInput];simp only [List.length_append];omega
  change (natBits w.val++out).length≤_
  simp only [List.length_append]
  omega
 have hwFee:=Nat.mul_le_mul_left CW (SingletonFrameResources.wireBudget_mono PW hwlen z)
 have hw:Runs W (natBits w.val++out) (word w z rho a bits x) (CW*V) (CW*V):=
  runs_mono (hW d w z rho (bit a bits) x) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U≤B:=by omega
 have hv:V≤B:=by omega
 have hpos:1≤B:=by omega
 have ht:CL*U+CW*V+1≤coef*B:=by
  calc
   _≤CL*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CW hv)) hpos
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qL qW L W) (wireInput w.val z rho a bits x) (word w z rho a bits x) (coef*B) (coef*B)
 exact compose_runs L W _ _ _ _ _ _ _ _ _ hl hw ht (by omega) (by omega)

/-- The very same output decodes and carries the original singleton target
and the requested quality for every normalized, possibly entangled input. -/
theorem raw_wire_certified :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (a : ℕ) (bits : Reg a) (x : Vec),
 Runs M (wireInput w.val z rho a bits x) (word w z rho a bits x)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z)
  (coef*wireBudget P (wireInput w.val z rho a bits x).length z) ∧
 FiniteAlgorithmContract.decodeWord d (word w z rho a bits x)=
  some (LocalMacroCompiler.onWire w (codes z rho a bits x)) ∧
 (0<value z → value z≤1 → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  ‖phase z rho a bits x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho a bits x)-phase z rho a bits x •
   UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits)‖<(value z:ℝ) ∧
  ((codes z rho a bits x).length:ℚ)<1152/value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho a bits x))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label a bits))) ψ)).traceNorm < 2*(value z:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho a bits x
 refine ⟨hM d w z rho a bits x,FiniteAlgorithmContract.decodeWord_wordBits _,?_⟩
 intro hz hz1 hρ hx
 obtain ⟨hp,he,hl⟩:=SampledSingletonData.compile_singleton z rho a bits x hz hz1 hρ hx
 exact ⟨hp,he,hl,fun ψ hψ=>SampledSingletonData.compile_wire_density w z rho a bits x hz hρ hx ψ hψ⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SampledSingletonResources
