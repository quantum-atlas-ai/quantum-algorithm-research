import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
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

/-! From the original stored rational accuracy and Schmidt data to actual
gate words at a finer dyadic reciprocal. The runtime wire is physically saved,
and no denominator, matrix, selector output, or child run is supplied. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData

structure PreparationConstants where
 accuracy : ClogCeilResources.Constants
 accuracyCoef : ℕ
structure Constants where
 preparation : PreparationConstants
 word : ReciprocalSchmidtResources.Constants
structure WireConstants where
 preparation : PreparationConstants
 preparationCoef : ℕ
 word : ReciprocalSchmidtResources.WireConstants

def accuracyTime (P : PreparationConstants) (n : ℕ) :=
 P.accuracyCoef*DyadicAccuracyResources.sizeBudget P.accuracy n
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 10120*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (accuracyTime P n)+
 100*(1+preparedWidth n)^2+1
def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+preparedWidth n)^2
def sizeBudget (P : Constants) (n : ℕ) (z : Frac) :=
 preparationSize P.preparation n+ReciprocalSchmidtResources.sizeBudget P.word (preparedWidth n) (N z)+1
def wireTime (P : WireConstants) (n : ℕ) := P.preparationCoef*preparationSize P.preparation n
def wireStageBudget (P : WireConstants) (n : ℕ) :=
 PaidNaturalPrefixCall.sizeBudget n (preparedWidth n) (wireTime P n)
def wireBudget (P : WireConstants) (n : ℕ) (z : Frac) := wireStageBudget P n+
 ReciprocalSchmidtResources.wireBudget P.word (n+preparedWidth n) (N z)+1

def word {d : ℕ} (w : Fin d) (z rho : Frac) (x y : Vec) :=
 ReciprocalSchmidtResources.word w (N z) rho x y
def wireInput (w : ℕ) (z rho : Frac) (x y : Vec) := natBits w++input z rho x y

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Source work pays both handoffs and the child machine on real words. -/
theorem source_budget_bound (P : PreparationConstants) (z rho : Frac) (x y : Vec) :
 PaidDyadicSchmidtInput.budget z rho x y (accuracyTime P (input z rho x y).length) ≤
 sourceSize P (input z rho x y).length := by
 let n:=(input z rho x y).length
 let W:=preparedWidth n
 let tail:=VectorNormRadiusData.encode x++VectorNormRadiusData.encode y
 have hparts:(RedundantGridTable.encode z).length+(RedundantGridTable.encode rho).length+tail.length=n:=by
  simp [n,input,GaussianCodec.encode,tail,List.length_append,Nat.add_assoc]
 have hz:(RedundantGridTable.encode z).length ≤ n:=by omega
 have hr:(RedundantGridTable.encode rho).length ≤ n:=by omega
 have ht:tail.length ≤ n:=by omega
 have hb:(body rho x y).length ≤ W:=by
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
  (natBits (N z)).reverse (body rho x y).reverse
  (by simpa only [List.length_reverse] using hn) (by simpa only [List.length_reverse] using hb)
 unfold PaidDyadicSchmidtInput.budget sourceSize
 simp only [PaidDyadicSchmidtInput.tailWord]
 dsimp only [n,W,tail] at *
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 preparationSize P m ≤ preparationSize P n := by
 have hp:=DyadicAccuracyResources.sizeBudget_mono P.accuracy h
 have hw:=preparedWidth_mono h
 unfold preparationSize sourceSize accuracyTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- One fixed raw machine constructs the exact reciprocal-Schmidt input. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (x y : Vec), Runs M (input z rho x y) (prepared z rho x y)
  (coef*preparationSize P (input z rho x y).length)
  (coef*preparationSize P (input z rho x y).length) := by
 obtain ⟨qD,PD,CD,D,hCD,hD⟩:=DyadicAccuracyResources.raw_denominator
 let P:PreparationConstants:=⟨PD,CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidDyadicSchmidtInput.program D)
  PaidDyadicSchmidtInput.rawSlot PaidDyadicSchmidtInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro z rho x y
 let n:=(input z rho x y).length
 let t:=accuracyTime P n
 have hz:(RedundantGridTable.encode z).length ≤ n:=by
  simp [n,input,GaussianCodec.encode,List.length_append]
 have hf:=Nat.mul_le_mul_left CD (DyadicAccuracyResources.sizeBudget_mono PD hz)
 have hd:Runs D (RedundantGridTable.encode z) (natBits (N z)) t t:=
  runs_mono (hD z) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidDyadicSchmidtInput.source_exec D z rho x y t t hd
 have hh:=hM (input z rho x y) (prepared z rho x y) ticks default hrun
 have hb:=source_budget_bound P z rho x y
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSchmidtInput.program D) ticks
  (TM2.init PaidDyadicSchmidtInput.rawSlot (input z rho x y).reverse) ≤
  PaidDyadicSchmidtInput.budget z rho x y t at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (prepared_length z rho x y) 1) 2
 have hraw:(1+(input z rho x y).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSchmidtInput.program D) ticks
  (TM2.init PaidDyadicSchmidtInput.rawSlot (input z rho x y).reverse)+(1+(prepared z rho x y).length)^2 ≤
  preparationSize P n:=by
  unfold preparationSize
  dsimp only [n,t] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hraw) (Nat.mul_le_mul_left coef hraw)

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) (z : Frac) : sizeBudget P m z ≤ sizeBudget P n z :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation h)
  (ReciprocalSchmidtResources.sizeBudget_mono P.word (preparedWidth_mono h) (le_refl (N z)))) 1

/-- From original rational accuracy and both vectors to the actual wire-0 word. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z rho : Frac) (x y : Vec), Runs M (input z rho x y) (word (0:Fin 1) z rho x y)
  (coef*sizeBudget P (input z rho x y).length z)
  (coef*sizeBudget P (input z rho x y).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=ReciprocalSchmidtResources.raw_word
 let P:Constants:=⟨PI,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp [coef];omega,?_⟩
 intro z rho x y
 let n:=(input z rho x y).length
 let U:=preparationSize PI n
 let V:=ReciprocalSchmidtResources.sizeBudget PW (preparedWidth n) (N z)
 let B:=sizeBudget P n z
 have hi:Runs I (input z rho x y) (prepared z rho x y) (CI*U) (CI*U):=hI z rho x y
 have hwFee:=Nat.mul_le_mul_left CW (ReciprocalSchmidtResources.sizeBudget_mono PW
  (prepared_length z rho x y) (le_refl (N z)))
 have hw:Runs W (prepared z rho x y) (word (0:Fin 1) z rho x y) (CW*V) (CW*V):=
  runs_mono (hW (N z) rho x y) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CI*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CI*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CW hv)) hb
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qI qW I W) (input z rho x y) (word (0:Fin 1) z rho x y) (coef*B) (coef*B)
 exact compose_runs I W _ _ _ _ _ _ _ _ _ hi hw ht (by omega) (by omega)

theorem wireBudget_mono (P : WireConstants) {m n : ℕ} (h:m ≤ n) (z : Frac) :
 wireBudget P m z ≤ wireBudget P n z := by
 have hp:=preparationSize_mono P.preparation h
 have ho:=preparedWidth_mono h
 have htime:wireTime P m ≤ wireTime P n:=Nat.mul_le_mul_left P.preparationCoef hp
 have hl:=PaidNaturalPrefixCall.sizeBudget_mono h ho htime
 have hw:=ReciprocalSchmidtResources.wireBudget_mono P.word (Nat.add_le_add h ho) (le_refl (N z))
 exact Nat.add_le_add_right (Nat.add_le_add hl hw) 1

/-- Wire indices are retained by the paid prefix-lift, not external metadata. -/
theorem raw_wire_word :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (x y : Vec),
 Runs M (wireInput w.val z rho x y) (word w z rho x y)
  (coef*wireBudget P (wireInput w.val z rho x y).length z)
  (coef*wireBudget P (wireInput w.val z rho x y).length z) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=ReciprocalSchmidtResources.raw_wire_word
 let P:WireConstants:=⟨PI,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp [coef];omega,?_⟩
 intro d w z rho x y
 let n:=(wireInput w.val z rho x y).length
 let body:=input z rho x y
 let out:=prepared z rho x y
 let time:=wireTime P n
 let U:=wireStageBudget P n
 let V:=ReciprocalSchmidtResources.wireBudget PW (n+preparedWidth n) (N z)
 let B:=wireBudget P n z
 have hb:body.length ≤ n:=by dsimp [body,n,wireInput];simp only [List.length_append];omega
 have hPFee:=Nat.mul_le_mul_left CI (preparationSize_mono PI hb)
 have hp:Runs I body out time time:=runs_mono (hI z rho x y) hPFee hPFee
 have hout:out.length ≤ preparedWidth n:=
  (prepared_length z rho x y).trans (preparedWidth_mono hb)
 have liftFee:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hout (le_refl time))
 have hl:Runs L (wireInput w.val z rho x y) (natBits w.val++out) (CL*U) (CL*U):=
  runs_mono (hL w.val body out time time hp) liftFee liftFee
 have hwlen:(ReciprocalSchmidtResources.wireInput w.val (N z) rho x y).length ≤ n+preparedWidth n:=by
  have hWire:(natBits w.val).length ≤ n:=by dsimp [n,wireInput];simp only [List.length_append];omega
  change (natBits w.val++out).length ≤ _
  simp only [List.length_append]
  omega
 have hwFee:=Nat.mul_le_mul_left CW (ReciprocalSchmidtResources.wireBudget_mono PW hwlen (le_refl (N z)))
 have hw:Runs W (natBits w.val++out) (word w z rho x y) (CW*V) (CW*V):=
  runs_mono (hW d w (N z) rho x y) hwFee hwFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hpos:1 ≤ B:=by omega
 have ht:CL*U+CW*V+1 ≤ coef*B:=by
  calc
   _ ≤ CL*B+CW*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hu) (Nat.mul_le_mul_left CW hv)) hpos
   _=coef*B:=by dsimp [coef];ring
 change Runs (@composeMachine qL qW L W) (wireInput w.val z rho x y) (word w z rho x y) (coef*B) (coef*B)
 exact compose_runs L W _ _ _ _ _ _ _ _ _ hl hw ht (by omega) (by omega)

/-- The same emitted bytes decode to the finer-accuracy word and carry the
original requested-error and entangled-state guarantees under the original
positivity, norm and gain hypotheses. -/
theorem raw_wire_certified :
 ∃ (states : ℕ) (P : WireConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (z rho : Frac) (x y : Vec),
 Runs M (wireInput w.val z rho x y) (word w z rho x y)
  (coef*wireBudget P (wireInput w.val z rho x y).length z)
  (coef*wireBudget P (wireInput w.val z rho x y).length z) ∧
 FiniteAlgorithmContract.decodeWord d (word w z rho x y)=
  some (LocalMacroCompiler.onWire w (codes z rho x y)) ∧
 (0<value z → value z≤1 → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  ‖phase z rho x y‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (codes z rho x y)-phase z rho x y •
   UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
    (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<(value z:ℝ) ∧
  ((codes z rho x y).length:ℚ)<1152/value z ∧
  ∀ (ψ : QState (Fin d→Fin 2)),Normalized ψ →
   (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (LocalMacroCompiler.onWire w (codes z rho x y))) ψ)-
    outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w
     (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
      (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))) ψ)).traceNorm < 2*(value z:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d w z rho x y
 refine ⟨hM d w z rho x y,FiniteAlgorithmContract.decodeWord_wordBits _,?_⟩
 intro hz hz1 hρ hx hy hg
 obtain ⟨hp,he,hl⟩:=DyadicSchmidtData.compile_schmidt z rho x y hz hz1 hρ hx hy hg
 exact ⟨hp,he,hl,fun ψ hψ=>DyadicSchmidtData.compile_wire_density w z rho x y hz hρ hx hy hg ψ hψ⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtResources
