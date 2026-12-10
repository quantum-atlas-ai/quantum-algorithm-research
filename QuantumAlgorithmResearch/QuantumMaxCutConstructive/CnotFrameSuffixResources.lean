import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCnotWord
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairProducerResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual CNOT production and paid composition with the two frame words.
The input supplies the wire and frame records independently. -/
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixResources

structure Constants where
 cnotCoef : ℕ
 frames : PairProducerResources.FrameConstants
 framesCoef : ℕ

def cnotTime (P : Constants) (a : Bits) := P.cnotCoef*(1+a.length)^2
def framesTime {d : ℕ} (P : Constants) (u v : Fin d) (N : ℕ)
 (rho : Frac) (x y : CnotFrameSuffixData.Vec) :=
 P.framesCoef*PairProducerResources.frameBudget P.frames u v N rho x y

/-- The full charged ledger uses actual independently supplied inputs and the
actual produced child words; no duplicate shared field is supplied for free. -/
def budget {d : ℕ} (P : Constants) (u v : Fin d) (hne : u ≠ v) (N : ℕ)
 (rho : Frac) (x y : CnotFrameSuffixData.Vec) :=
 let a:=CnotFrameSuffixData.cnotInput u v
 let b:=PairFrameJoinData.inputs u v N rho x y
 let A:=CnotFrameSuffixData.cnotOutput u v hne
 let B:=PairFrameJoinData.output u v N rho x y
 PairProducerResources.joinBudget a b A B (cnotTime P a) (framesTime P u v N rho x y)

/-- One fixed machine really produces the exact CNOT and the two frame words,
then joins them in the original order. Its field generator is total; the
distinct-wire condition belongs to the original typed gate consumer. -/
theorem raw_suffix :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac)
 (x y : CnotFrameSuffixData.Vec),
 Runs M (CnotFrameSuffixData.inputs u v N rho x y) (CnotFrameSuffixData.output u v hne N rho x y)
  (coef*budget P u v hne N rho x y) (coef*budget P u v hne N rho x y) ∧
 decodeWord d (CnotFrameSuffixData.output u v hne N rho x y)=
  some (CnotFrameSuffixData.gates u v hne N rho x y) ∧
 ∀ ζ : ℝ, 0<N → 0<value rho →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  1/(N:ℝ)≤ζ → PairProducerResources.frameQuality N rho x y ζ := by
 obtain ⟨qC,cC,C,_,hC⟩:=PaidCnotWord.raw_wire_fields
 obtain ⟨qF,PF,cF,F,_,hF⟩:=PairProducerResources.raw_two_frames_certified
 obtain ⟨states,coef,M,hcoef,hM⟩:=PairProducerResources.raw_gate_pair C F
 let P:Constants:=⟨cC,PF,cF⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y
 let a:=CnotFrameSuffixData.cnotInput u v
 let b:=PairFrameJoinData.inputs u v N rho x y
 let xs:=CnotFrameSuffixData.cnotGates u v hne
 let ys:=PairFrameJoinData.gates u v N rho x y
 let tC:=cnotTime P a
 let tF:=framesTime P u v N rho x y
 have hc:Runs C a (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs) tC tC:=by
  simpa [a,xs,tC,cnotTime,P,CnotFrameSuffixData.cnotInput,
   ←CnotFrameSuffixData.cnotOutput_eq u v hne,CnotFrameSuffixData.cnotOutput,List.append_assoc] using
   hC u.val v.val
 have hf:=hF d u v N rho x y
 have hr:Runs F b (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys) tF tF:=by
  simpa [b,ys,tF,framesTime,P,PairFrameJoinData.output] using hf.1
 have h:=hM d xs ys a b tC tC tF tF hc hr
 refine ⟨?_,CnotFrameSuffixData.decode_output u v hne N rho x y,?_⟩
 · simpa only [a,b,xs,ys,tC,tF,budget,CnotFrameSuffixData.inputs,CnotFrameSuffixData.output,
    CnotFrameSuffixData.gates,CnotFrameSuffixData.cnotOutput,PairFrameJoinData.output,
    PaidPairProducer.input] using h.1
 · exact hf.2.2

/-- A width envelope for both intermediate child words. The actual frame
child time still includes its complete numerical-N-dependent budget. -/
def boundedBudget {d : ℕ} (P : Constants) (u v : Fin d) (N : ℕ)
 (rho : Frac) (x y : CnotFrameSuffixData.Vec) :=
 let a:=CnotFrameSuffixData.cnotInput u v
 let b:=PairFrameJoinData.inputs u v N rho x y
 let L:=(framed a++b).length
 let W:=(4*d+19)*(576*N)+4*d+13
 let tc:=cnotTime P a
 let tf:=P.framesCoef*PairProducerResources.explicitFrameBudget P.frames u v N rho x y
 5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tc+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tf+
  100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1

theorem budget_bound {d : ℕ} (P : Constants) (u v : Fin d) (hne : u ≠ v) (N : ℕ)
 (rho : Frac) (x y : CnotFrameSuffixData.Vec) (hN : 0<N) (hρ : 0<value rho)
 (hx : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
 budget P u v hne N rho x y ≤ boundedBudget P u v N rho x y := by
 let a:=CnotFrameSuffixData.cnotInput u v
 let b:=PairFrameJoinData.inputs u v N rho x y
 let A:=CnotFrameSuffixData.cnotOutput u v hne
 let B:=PairFrameJoinData.output u v N rho x y
 let W:=(4*d+19)*(576*N)+4*d+13
 let tC:=cnotTime P a
 let tF:=framesTime P u v N rho x y
 let tF':=P.framesCoef*PairProducerResources.explicitFrameBudget P.frames u v N rho x y
 let L:=(framed a++b).length
 have hA:A.length≤W:=by
  have h:=CnotFrameSuffixData.cnotOutput_length_le u v hne
  dsimp only [A,W] at h ⊢
  omega
 have hB:B.length≤W:=by
  have h:=PairFrameJoinData.output_length_le u v N rho x y hN hρ hx hy
  dsimp only [B,W] at h ⊢
  omega
 have hf:=PairProducerResources.frameBudget_bound P.frames u v N rho x y hN hρ hx hy
 have ht:tF≤tF':=Nat.mul_le_mul_left P.framesCoef hf
 have hr:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF≤Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF':=by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have h:=PairProducerResources.joinBudget_bound_width a b A B tC tF W hA hB
 change budget P u v hne N rho x y ≤
  5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tC+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF+
   100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1 at h
 change budget P u v hne N rho x y ≤
  5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tC+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L tF'+
   100000*(1+2*W)^3+(2+4*W)^2+(2+4*W)^4+1
 omega

/-- Under the original frame hypotheses, the same physical suffix machine
has a fully explicit input/dimension/N ledger and both frame error bounds. -/
theorem raw_suffix_bounded :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Frac)
 (x y : CnotFrameSuffixData.Vec),
 0<N → 0<value rho →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 Runs M (CnotFrameSuffixData.inputs u v N rho x y) (CnotFrameSuffixData.output u v hne N rho x y)
  (coef*boundedBudget P u v N rho x y) (coef*boundedBudget P u v N rho x y) ∧
 decodeWord d (CnotFrameSuffixData.output u v hne N rho x y)=
  some (CnotFrameSuffixData.gates u v hne N rho x y) ∧
 (CnotFrameSuffixData.output u v hne N rho x y).length ≤ (4*d+19)*(576*N+1)+1 ∧
 (∀ ζ : ℝ, 1/(N:ℝ)≤ζ → PairProducerResources.frameQuality N rho x y ζ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_suffix
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v hne N rho x y hN hρ hx hy
 have h:=hM d u v hne N rho x y
 have hb:=budget_bound P u v hne N rho x y hN hρ hx hy
 have hfee:=Nat.mul_le_mul_left coef hb
 exact ⟨runs_mono h.1 hfee hfee,h.2.1,
  CnotFrameSuffixData.output_length_le u v hne N rho x y hN hρ hx hy,
  fun ζ hζ=>h.2.2 ζ hN hρ hx hy hζ⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixResources
