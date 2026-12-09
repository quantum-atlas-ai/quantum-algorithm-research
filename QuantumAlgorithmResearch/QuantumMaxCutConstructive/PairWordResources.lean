import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordDensity
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.FiniteLocc.LOCCProgram.Entanglement
open Qatlib.Concepts.FiniteLocc.LOCCProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual production of one complete reciprocal-precision pair word from
independently presented Schmidt and CNOT/frame inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped ComplexOrder Matrix.Norms.L2Operator
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordResources

private theorem raw_budget_mono {n t u : ℕ} (h : t≤u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 exact Nat.mul_le_mul_left 10050 (Nat.pow_le_pow_left (Nat.add_le_add_left h (1+n)) 2)

structure Constants where
 schmidt : ReciprocalSchmidtResources.WireConstants
 schmidtCoef : ℕ
 suffix : CnotFrameSuffixResources.Constants
 suffixCoef : ℕ

def schmidtTime (P : Constants) (input : Bits) (N : ℕ) :=
 P.schmidtCoef*ReciprocalSchmidtResources.wireBudget P.schmidt input.length N
def suffixTime {d : ℕ} (P : Constants) (u v : Fin d) (hne : u ≠ v) (N : ℕ)
 (rho : Frac) (x y : PairWordData.Vec) :=
 P.suffixCoef*CnotFrameSuffixResources.budget P.suffix u v hne N rho x y

/-- All nested child, framing and joining fees, with the actual input and
output words. The two branches contain independently supplied fields. -/
def budget {d : ℕ} (P : Constants) (u v : Fin d) (hne : u ≠ v) (N : ℕ)
 (rho : Frac) (x y : PairWordData.Vec) :=
 let a:=PairWordData.schmidtInput u N rho x y
 let b:=PairWordData.suffixInput u v N rho x y
 let A:=ReciprocalSchmidtResources.word u N rho x y
 let B:=CnotFrameSuffixData.output u v hne N rho x y
 PairProducerResources.joinBudget a b A B (schmidtTime P a N) (suffixTime P u v hne N rho x y)

def quality (N : ℕ) (rho : Frac) (x y : PairWordData.Vec) (ζ : ℝ) : Prop :=
 ‖SchmidtReciprocalData.phase N rho x y‖=1 ∧
 ‖LocalMacroCompiler.oneWordMatrix (SchmidtReciprocalData.codes N rho x y)-
  SchmidtReciprocalData.phase N rho x y • UPMMacroPreparation.schmidtGate
   (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖<ζ ∧
 PairProducerResources.frameQuality N rho x y ζ

/-- A single fixed parent executes both actual child producers, frames their
outputs and joins the complete reciprocal-precision pair word. -/
theorem raw_pair_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac) (x y : PairWordData.Vec),
 Runs M (PairWordData.input u v N rho x y) (PairWordData.output u v hne N rho x y)
  (coef*budget P u v hne N rho x y) (coef*budget P u v hne N rho x y) ∧
 decodeWord d (PairWordData.output u v hne N rho x y)=some (PairWordData.gates u v hne N rho x y) ∧
 (∀ X : Fin d → Fin 3 → ℚ, X u=VectorNormRadiusData.values x → X v=VectorNormRadiusData.values y →
  PairWordData.output u v hne N rho x y =
   QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (ExecutableUPM.pairWord X (1/(N:ℚ)) (value rho) (u,v))) ∧
 ∀ ζ : ℝ, 0<N → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
   (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  1/(N:ℝ)≤ζ → quality N rho x y ζ := by
 obtain ⟨qS,PS,cS,S,_,hS⟩:=ReciprocalSchmidtResources.raw_wire_word
 obtain ⟨qF,PF,cF,F,_,hF⟩:=CnotFrameSuffixResources.raw_suffix
 obtain ⟨states,coef,M,hcoef,hM⟩:=PairProducerResources.raw_gate_pair S F
 let P:Constants:=⟨PS,cS,PF,cF⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y
 let a:=PairWordData.schmidtInput u N rho x y
 let b:=PairWordData.suffixInput u v N rho x y
 let xs:=PairWordData.schmidtGates u N rho x y
 let ys:=CnotFrameSuffixData.gates u v hne N rho x y
 let tS:=schmidtTime P a N
 let tF:=suffixTime P u v hne N rho x y
 have hs:Runs S a (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs) tS tS:=by
  simpa [a,xs,tS,schmidtTime,P,PairWordData.schmidtInput,PairWordData.schmidtGates,
   ReciprocalSchmidtResources.word] using hS d u N rho x y
 have hf:=hF d u v hne N rho x y
 have hr:Runs F b (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys) tF tF:=by
  simpa [b,ys,tF,suffixTime,P,PairWordData.suffixInput,CnotFrameSuffixData.output] using hf.1
 have h:=hM d xs ys a b tS tS tF tF hs hr
 refine ⟨?_,PairWordData.decode_output u v hne N rho x y,?_,?_⟩
 · simpa only [a,b,xs,ys,tS,tF,budget,PairWordData.input,PairWordData.output,PairWordData.gates,
    ReciprocalSchmidtResources.word,PairWordData.schmidtGates,CnotFrameSuffixData.output,
    PaidPairProducer.input] using h.1
 · intro X hXu hXv
   rw [PairWordData.output,PairWordData.executable_pairWord X u v hne N rho x y hXu hXv]
 · intro ζ hN hρ hx hy hg hζ
   have he:=PairWordData.three_frame_errors N rho x y ζ hN hρ hx hy hg hζ
   exact ⟨he.1,he.2.1,⟨⟨he.2.2.1,he.2.2.2.1⟩,⟨he.2.2.2.2.1,he.2.2.2.2.2⟩⟩⟩

def wordWidth (d N : ℕ) := (4*d+19)*(576*N+1)+1

def boundedBudget {d : ℕ} (P : Constants) (u v : Fin d) (N : ℕ)
 (rho : Frac) (x y : PairWordData.Vec) :=
 let a:=PairWordData.schmidtInput u N rho x y
 let L:=(PairWordData.input u v N rho x y).length
 let W:=wordWidth d N
 let ts:=schmidtTime P a N
 let tf:=P.suffixCoef*CnotFrameSuffixResources.boundedBudget P.suffix u v N rho x y
 5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L ts+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tf+
  100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1

/-- Both actual child outputs fit the stated width under the original
nonnegative-gain and norm conditions. -/
theorem child_widths {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac)
 (x y : PairWordData.Vec) (hN : 0<N) (hρ : 0<value rho)
 (hx : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 (ReciprocalSchmidtResources.word u N rho x y).length ≤ wordWidth d N ∧
 (CnotFrameSuffixData.output u v hne N rho x y).length ≤ wordWidth d N := by
 have hs := (PairWordData.schmidt_guarantees N rho x y hN hρ hx hy hg).2.2
 have hgates : (PairWordData.schmidtGates u N rho x y).length ≤ 576*N+1 := by
  simp only [PairWordData.schmidtGates,LocalMacroCompiler.onWire,List.length_map]
  omega
 have hw:=FixedBasisPreparation.wordBits_length_le (PairWordData.schmidtGates u N rho x y)
 have hm:=Nat.add_le_add_right (Nat.mul_le_mul_left (4*d+19) hgates) 1
 have hf:=CnotFrameSuffixData.output_length_le u v hne N rho x y hN hρ hx hy
 exact ⟨hw.trans hm,hf⟩

/-- The complete ledger retains the Schmidt child, the bounded suffix child,
both raw-machine simulations, framing and joining. -/
theorem budget_bound {d : ℕ} (P : Constants) (u v : Fin d) (hne : u ≠ v) (N : ℕ)
 (rho : Frac) (x y : PairWordData.Vec) (hN : 0<N) (hρ : 0<value rho)
 (hx : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
 (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
 budget P u v hne N rho x y ≤ boundedBudget P u v N rho x y := by
 let a:=PairWordData.schmidtInput u N rho x y
 let b:=PairWordData.suffixInput u v N rho x y
 let A:=ReciprocalSchmidtResources.word u N rho x y
 let B:=CnotFrameSuffixData.output u v hne N rho x y
 let W:=wordWidth d N
 let L:=(PairWordData.input u v N rho x y).length
 let tS:=schmidtTime P a N
 let tF:=suffixTime P u v hne N rho x y
 let tF':=P.suffixCoef*CnotFrameSuffixResources.boundedBudget P.suffix u v N rho x y
 have hw:=child_widths u v hne N rho x y hN hρ hx hy hg
 have h:=PairProducerResources.joinBudget_bound_width a b A B tS tF W hw.1 hw.2
 have ht:tF≤tF':=Nat.mul_le_mul_left P.suffixCoef
  (CnotFrameSuffixResources.budget_bound P.suffix u v hne N rho x y hN hρ hx hy)
 have hr:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF':=raw_budget_mono ht
 change budget P u v hne N rho x y ≤
  5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tS+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF+
   100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1 at h
 change budget P u v hne N rho x y ≤
  5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tS+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF'+
   100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1
 omega

/-- The same raw run has a complete bounded ledger, decoder result, exact
original pair-word correspondence and the three projective quality bounds. -/
theorem raw_pair_bounded :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac) (x y : PairWordData.Vec),
 0<N → 0<value rho →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
 Runs M (PairWordData.input u v N rho x y) (PairWordData.output u v hne N rho x y)
  (coef*boundedBudget P u v N rho x y) (coef*boundedBudget P u v N rho x y) ∧
 decodeWord d (PairWordData.output u v hne N rho x y)=some (PairWordData.gates u v hne N rho x y) ∧
 (PairWordData.output u v hne N rho x y).length ≤ (4*d+19)*(864*N+1)+1 ∧
 (∀ X : Fin d → Fin 3 → ℚ, X u=VectorNormRadiusData.values x → X v=VectorNormRadiusData.values y →
  PairWordData.output u v hne N rho x y =
   QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (ExecutableUPM.pairWord X (1/(N:ℚ)) (value rho) (u,v))) ∧
 (∀ ζ : ℝ, 1/(N:ℝ)≤ζ → quality N rho x y ζ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_pair_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y hN hρ hx hy hg
 have h:=hM d u v hne N rho x y
 have hb:=budget_bound P u v hne N rho x y hN hρ hx hy hg
 have hfee:=Nat.mul_le_mul_left coef hb
 exact ⟨runs_mono h.1 hfee hfee,h.2.1,
  PairWordData.output_length_le u v hne N rho x y hN hρ hx hy hg,
  h.2.2.1,fun ζ hζ=>h.2.2.2 ζ hN hρ hx hy hg hζ⟩

/-- The same emitted codes have the two-qubit zero-input density guarantee.
This does not identify a decoded multiwire or entangled-state execution. -/
theorem raw_pair_local_density :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac) (x y : PairWordData.Vec)
 (ζ : ℝ), 0<N → 0<value rho →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
 1/(N:ℝ)≤ζ →
 Runs M (PairWordData.input u v N rho x y) (PairWordData.output u v hne N rho x y)
  (coef*boundedBudget P u v N rho x y) (coef*boundedBudget P u v N rho x y) ∧
 decodeWord d (PairWordData.output u v hne N rho x y)=some (PairWordData.gates u v hne N rho x y) ∧
 (let σ:=UPMDensityError.pairOutput (PairWordDensity.schmidtMatrix N rho x y)
   (PairWordDensity.frameMatrix N rho x) (PairWordDensity.frameMatrix N rho y)
  σ.PosSemidef ∧ Matrix.trace σ=1 ∧
   (σ-outerProduct (matchedPairState (PairWordDensity.direction x) (PairWordDensity.direction y))).traceNorm ≤ 6*ζ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_pair_bounded
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y ζ hN hρ hx hy hg hζ
 have h:=hM d u v hne N rho x y hN hρ hx hy hg
 exact ⟨h.1,h.2.1,PairWordDensity.local_pair_quality N rho x y ζ hN hρ hx hy hg hζ⟩

/-- The very same emitted pair word approximates the original ideal pair
circuit on every normalized ambient input, including spectator entanglement.
The state is used only by the guarantee and never selects the raw machine. -/
theorem raw_pair_global_density :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac) (x y : PairWordData.Vec)
 (ζ : ℝ), 0<N → 0<value rho →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
  (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
 1/(N:ℝ)≤ζ →
 Runs M (PairWordData.input u v N rho x y) (PairWordData.output u v hne N rho x y)
  (coef*boundedBudget P u v N rho x y) (coef*boundedBudget P u v N rho x y) ∧
 decodeWord d (PairWordData.output u v hne N rho x y)=some (PairWordData.gates u v hne N rho x y) ∧
 ∀ (ψ : QState (Fin d → Fin 2)), Normalized ψ →
  (outerProduct (Run 1 (fixedCircuit (PairWordData.gates u v hne N rho x y)) ψ) -
   outerProduct (Run 1 (PairWordDensity.idealCircuit u v hne x y) ψ)).traceNorm ≤ 6*ζ := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_pair_bounded
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y ζ hN hρ hx hy hg hζ
 have h:=hM d u v hne N rho x y hN hρ hx hy hg
 exact ⟨h.1,h.2.1,fun ψ hψ=>PairWordDensity.global_pair_error u v hne N rho x y ζ
  hN hρ hx hy hg hζ ψ hψ⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordResources
