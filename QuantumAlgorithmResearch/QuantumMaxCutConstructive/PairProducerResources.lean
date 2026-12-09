import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProducer
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual charges for running two producers, packing their outputs, and
joining the resulting fixed gate words. -/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairProducerResources

theorem input_lengths (left right : Bits) :
    left.length ≤ (PaidPairProducer.input left right).length ∧
    right.length ≤ (PaidPairProducer.input left right).length := by
  simp only [PaidPairProducer.input, framed, List.length_append]
  omega

private theorem raw_budget_mono {n N t : ℕ} (h : n ≤ N) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget N t := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr

/-- Both actual quadratic child simulations and the real pair pack are
charged independently. -/
theorem source_bound (left right A B : Bits) (t₁ t₂ : ℕ) :
    PaidPairProducer.budget left right A B t₁ t₂ ≤
      5100*(1+(PaidPairProducer.input left right).length)^3 +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidPairProducer.input left right).length t₁ +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidPairProducer.input left right).length t₂ +
      PaidFramedPairPack.budget A B := by
  let n := (PaidPairProducer.input left right).length
  let z := 1+n
  have hz : 1≤z := by dsimp [z]; omega
  have h23 : z^2≤z^3 := Nat.pow_le_pow_right hz (by decide)
  have h3 : 1≤z^3 := Nat.one_le_pow 3 _ hz
  have hl : left.length≤n := (input_lengths left right).1
  have hr : right.length≤n := (input_lengths left right).2
  have hright : 20*(1+right.length)^2 ≤ 20*z^2 := by
    apply Nat.mul_le_mul_left 20
    apply Nat.pow_le_pow_left
    dsimp [z]
    omega
  have hframe : 5000*(left.length+1)*z^2 ≤ 5000*z^3 := by
    calc
      _ ≤ 5000*z*z^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [z]; omega))
      _ = 5000*z^3 := by ring
  have hcall₁ := raw_budget_mono (t := t₁) hl
  have hcall₂ := raw_budget_mono (t := t₂) hr
  change 20*z^2+5000*(left.length+1)*z^2+1+
    20*(1+right.length)^2+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget left.length t₁+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget right.length t₂+
    PaidFramedPairPack.budget A B+1 ≤
    5100*z^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t₁+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t₂+
    PaidFramedPairPack.budget A B
  nlinarith only [h23,h3,hright,hframe,hcall₁,hcall₂]

theorem output_width (A B : Bits) :
    (PaidPairProducer.output A B).length ≤ 3*A.length+B.length+1 := by
  have hf := PaidFramedPairPack.framed_length_bound A
  simp only [PaidPairProducer.output, List.length_append]
  omega

/-- The raw compiler pays for both input and actual framed output widths. -/
theorem compiler_bound (left right A B : Bits) (t₁ t₂ : ℕ) :
    (1+(PaidPairProducer.input left right).length)^2 +
      PaidPairProducer.budget left right A B t₁ t₂ +
      (1+(PaidPairProducer.output A B).length)^2 ≤
      5101*(1+(PaidPairProducer.input left right).length)^3 +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidPairProducer.input left right).length t₁ +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidPairProducer.input left right).length t₂ +
      PaidFramedPairPack.budget A B + (2+3*A.length+B.length)^2 := by
  let n := (PaidPairProducer.input left right).length
  have hn : 1≤1+n := by omega
  have h23 : (1+n)^2≤(1+n)^3 := Nat.pow_le_pow_right hn (by decide)
  have hw : 1+(PaidPairProducer.output A B).length≤2+3*A.length+B.length := by
    have h := output_width A B
    omega
  have hw2 := Nat.pow_le_pow_left hw 2
  have hs := source_bound left right A B t₁ t₂
  change PaidPairProducer.budget left right A B t₁ t₂ ≤
    5100*(1+n)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t₁+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t₂+
    PaidFramedPairPack.budget A B at hs
  change (1+n)^2+PaidPairProducer.budget left right A B t₁ t₂+
    (1+(PaidPairProducer.output A B).length)^2 ≤ _
  nlinarith only [h23,hw2,hs]

def sizeBudget (a b A B : Bits) (t₁ t₂ : ℕ) :=
 (1+(PaidPairProducer.input a b).length)^2 + PaidPairProducer.budget a b A B t₁ t₂ +
 (1+(PaidPairProducer.output A B).length)^2

/-- The fixed raw parent pays for both real child executions, output framing,
all scratch cleanup and raw compilation input/output. -/
theorem raw_pair {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
 (M₂ : TM0.Machine Symbol (Fin (q₂+1))) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a b A B : Bits) (t₁ s₁ t₂ s₂ : ℕ),
 Runs M₁ a A t₁ s₁ → Runs M₂ b B t₂ s₂ →
 Runs M (PaidPairProducer.input a b) (PaidPairProducer.output A B)
  (coef*sizeBudget a b A B t₁ t₂) (coef*sizeBudget a b A B t₁ t₂) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPairProducer.program M₁ M₂)
  PaidPairProducer.rawSlot PaidPairProducer.outputSlot
 refine ⟨states,coef,M,hcoef,?_⟩
 intro a b A B t₁ s₁ t₂ s₂ h₁ h₂
 obtain ⟨ticks,hr,hclock⟩:=PaidPairProducer.source_exec M₁ M₂ a b A B t₁ s₁ t₂ s₂ h₁ h₂
 simp only [PaidPairProducer.initial,PaidPairProducer.finalState] at hr
 have hh:=hM (PaidPairProducer.input a b) (PaidPairProducer.output A B) ticks default hr
 have hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPairProducer.program M₁ M₂) ticks
  (TM2.init PaidPairProducer.rawSlot (PaidPairProducer.input a b).reverse) ≤
   PaidPairProducer.budget a b A B t₁ t₂ := by
  simpa only [PaidPairProducer.initial] using hclock
 have hb : (1+(PaidPairProducer.input a b).length)^2 +
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPairProducer.program M₁ M₂) ticks
   (TM2.init PaidPairProducer.rawSlot (PaidPairProducer.input a b).reverse) +
  (1+(PaidPairProducer.output A B).length)^2 ≤ sizeBudget a b A B t₁ t₂ := by
  unfold sizeBudget
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hb) (Nat.mul_le_mul_left coef hb)

def joinBudget (a b A B : Bits) (t₁ t₂ : ℕ) := sizeBudget a b A B t₁ t₂ +
 (1+(PaidPairProducer.output A B).length)^4+1

/-- Two actual child results are physically packed and then passed to the
same fixed gate-word joining machine. The children are fixed before all
input words and time/space witnesses. -/
theorem raw_gate_pair {q₁ q₂ : ℕ} (M₁ : TM0.Machine Symbol (Fin (q₁+1)))
 (M₂ : TM0.Machine Symbol (Fin (q₂+1))) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (xs ys : List (FixedGateExecution.LocalGate d))
 (a b : Bits) (t₁ s₁ t₂ s₂ : ℕ),
 Runs M₁ a (FiniteAlgorithmContract.wordBits xs) t₁ s₁ →
 Runs M₂ b (FiniteAlgorithmContract.wordBits ys) t₂ s₂ →
 let A:=FiniteAlgorithmContract.wordBits xs
 let B:=FiniteAlgorithmContract.wordBits ys
 Runs M (PaidPairProducer.input a b) (FiniteAlgorithmContract.wordBits (xs++ys))
  (coef*joinBudget a b A B t₁ t₂) (coef*joinBudget a b A B t₁ t₂) ∧
 FiniteAlgorithmContract.decodeWord d (FiniteAlgorithmContract.wordBits (xs++ys))=some (xs++ys) := by
 obtain ⟨qP,cP,P,hcP,hP⟩:=raw_pair M₁ M₂
 obtain ⟨qJ,cJ,J,hcJ,hJ⟩:=WordJoinResources.raw_gate_words
 let coef:=cP+cJ+1
 refine ⟨(qP+1)+qJ,coef,@composeMachine qP qJ P J,by dsimp [coef];omega,?_⟩
 intro d xs ys a b t₁ s₁ t₂ s₂ h₁ h₂
 let A:=FiniteAlgorithmContract.wordBits xs
 let B:=FiniteAlgorithmContract.wordBits ys
 let U:=sizeBudget a b A B t₁ t₂
 let V:=(1+(PaidPairProducer.output A B).length)^4
 let C:=joinBudget a b A B t₁ t₂
 have hp:Runs P (PaidPairProducer.input a b) (PaidPairProducer.output A B) (cP*U) (cP*U):=
  hP a b A B t₁ s₁ t₂ s₂ h₁ h₂
 have hj:Runs J (PaidPairProducer.output A B) (FiniteAlgorithmContract.wordBits (xs++ys)) (cJ*V) (cJ*V):=by
  simpa only [A,B,V,PaidPairProducer.output] using (hJ d xs ys).1
 have hc:C=U+V+1:=rfl
 have hu:U≤C:=by omega
 have hv:V≤C:=by omega
 have hpos:1≤C:=by omega
 have ht:cP*U+cJ*V+1≤coef*C:=by
  calc
   _≤cP*C+cJ*C+C:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left cP hu) (Nat.mul_le_mul_left cJ hv)) hpos
   _=coef*C:=by dsimp [coef];ring
 refine ⟨?_,FiniteAlgorithmContract.decodeWord_wordBits _⟩
 change Runs (@composeMachine qP qJ P J) (PaidPairProducer.input a b)
  (FiniteAlgorithmContract.wordBits (xs++ys)) (coef*C) (coef*C)
 exact compose_runs P J _ _ _ _ _ _ _ _ _ hp hj ht (by omega) (by omega)

structure FrameConstants where
 frame : ReciprocalFrameResources.WireConstants
 frameCoef : ℕ

def frameTime (P : FrameConstants) (word : Bits) (N : ℕ) :=
 P.frameCoef*ReciprocalFrameResources.wireBudget P.frame word.length N

/-- All input splitting, two actual frame-machine simulations, output framing
and final word joining are charged on the actual inputs and outputs. -/
def frameBudget {d : ℕ} (P : FrameConstants) (u v : Fin d) (N : ℕ)
 (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : PairFrameJoinData.Vec) :=
 let a:=PairFrameJoinData.leftInput u N rho x
 let b:=PairFrameJoinData.rightInput v N rho y
 let A:=ReciprocalFrameResources.word u N rho x
 let B:=ReciprocalFrameResources.word v N rho y
 joinBudget a b A B (frameTime P a N) (frameTime P b N)

theorem reciprocal_frame_word_width {d : ℕ} (w : Fin d) (N : ℕ) (rho : Frac)
 (x : VectorNormRadiusData.Vec) (hN : 0 < N) (hρ : 0 < value rho)
 (hx : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 (ReciprocalFrameResources.word w N rho x).length ≤ (4*d+19)*(288*N)+1 := by
 have hcodes := (ReciprocalFrameData.compile_frame N rho x hN hρ hx).2.2
 have hgates : (onWire w (ReciprocalFrameData.codes N rho x)).length ≤ 288*N := by
  simp only [onWire,List.length_map]
  omega
 have h := FixedBasisPreparation.wordBits_length_le (onWire w (ReciprocalFrameData.codes N rho x))
 change (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (onWire w (ReciprocalFrameData.codes N rho x))).length ≤ _
 exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4*d+19) hgates) 1)

/-- A caller-provided width bound controls the real pack and joining costs;
both simulations still use the actual respective child time bounds. -/
theorem joinBudget_bound_width (a b A B : Bits) (t₁ t₂ W : ℕ)
 (hA : A.length ≤ W) (hB : B.length ≤ W) :
 joinBudget a b A B t₁ t₂ ≤
  5101*(1+(framed a++b).length)^3 +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (framed a++b).length t₁ +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (framed a++b).length t₂ +
  100000*(1+2*W)^3 + (2+4*W)^2 + (2+4*W)^4 + 1 := by
 have hp : 1+A.length+B.length ≤ 1+2*W := by omega
 have hpack : PaidFramedPairPack.budget A B ≤ 100000*(1+2*W)^3 := by
  unfold PaidFramedPairPack.budget
  exact Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left hp 3)
 have ho : 2+3*A.length+B.length ≤ 2+4*W := by omega
 have ho2 := Nat.pow_le_pow_left ho 2
 have hout : 1+(PaidPairProducer.output A B).length ≤ 2+4*W := by
  have hh := output_width A B
  omega
 have ho4 := Nat.pow_le_pow_left hout 4
 have hc := compiler_bound a b A B t₁ t₂
 change sizeBudget a b A B t₁ t₂ ≤
  5101*(1+(framed a++b).length)^3 +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (framed a++b).length t₁ +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (framed a++b).length t₂ +
  PaidFramedPairPack.budget A B + (2+3*A.length+B.length)^2 at hc
 unfold joinBudget
 omega

/-- Under the original frame hypotheses, the ledger is controlled using only
the two actual input lengths, N and the paid child-time functions. -/
theorem frameBudget_bound {d : ℕ} (P : FrameConstants) (u v : Fin d) (N : ℕ)
 (rho : Frac) (x y : PairFrameJoinData.Vec) (hN : 0<N) (hρ : 0<value rho)
 (hx : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
 (hy : value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
 let a:=PairFrameJoinData.leftInput u N rho x
 let b:=PairFrameJoinData.rightInput v N rho y
 let L:=(framed a++b).length
 let W:=(4*d+19)*(288*N)+1
 frameBudget P u v N rho x y ≤
  5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (frameTime P a N)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (frameTime P b N)+100000*(1+2*W)^3+
  (2+4*W)^2+(2+4*W)^4+1 := by
 have ha:=reciprocal_frame_word_width u N rho x hN hρ hx
 have hb:=reciprocal_frame_word_width v N rho y hN hρ hy
 exact joinBudget_bound_width _ _ _ _ _ _ _ ha hb

/-- One fixed machine, on two independently presented original frame inputs,
produces and joins both reciprocal-precision wire words in the original pair
order. No graph input, matching, common parameter copy or CNOT is supplied. -/
theorem raw_two_frames :
 ∃ (states : ℕ) (P : FrameConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (x y : PairFrameJoinData.Vec),
 Runs M (PairFrameJoinData.inputs u v N rho x y) (PairFrameJoinData.output u v N rho x y)
  (coef*frameBudget P u v N rho x y) (coef*frameBudget P u v N rho x y) ∧
 FiniteAlgorithmContract.decodeWord d (PairFrameJoinData.output u v N rho x y)=
  some (PairFrameJoinData.gates u v N rho x y) ∧
 (0<N → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  (PairFrameJoinData.gates u v N rho x y).length ≤ 576*N ∧
  (PairFrameJoinData.output u v N rho x y).length ≤ (4*d+19)*(576*N)+1) := by
 obtain ⟨qF,PF,cF,F,_,hF⟩:=ReciprocalFrameResources.raw_wire_word
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_gate_pair F F
 let P:FrameConstants:=⟨PF,cF⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v N rho x y
 let a:=PairFrameJoinData.leftInput u N rho x
 let b:=PairFrameJoinData.rightInput v N rho y
 let xs:=PairFrameJoinData.leftGates u N rho x
 let ys:=PairFrameJoinData.rightGates v N rho y
 let t₁:=frameTime P a N
 let t₂:=frameTime P b N
 have h₁:Runs F a (FiniteAlgorithmContract.wordBits xs) t₁ t₁:=by
  simpa [a,xs,t₁,frameTime,P,PairFrameJoinData.leftInput,PairFrameJoinData.leftGates,
   ReciprocalFrameResources.word] using hF d u N rho x
 have h₂:Runs F b (FiniteAlgorithmContract.wordBits ys) t₂ t₂:=by
  simpa [b,ys,t₂,frameTime,P,PairFrameJoinData.rightInput,PairFrameJoinData.rightGates,
   ReciprocalFrameResources.word] using hF d v N rho y
 have h:=hM d xs ys a b t₁ t₁ t₂ t₂ h₁ h₂
 refine ⟨?_,PairFrameJoinData.decode_output u v N rho x y,?_⟩
 · simpa only [a,b,xs,ys,t₁,t₂,frameBudget,PairFrameJoinData.inputs,PairFrameJoinData.output,
    PairFrameJoinData.gates,ReciprocalFrameResources.word,PairFrameJoinData.leftGates,
    PairFrameJoinData.rightGates,PaidPairProducer.input] using h.1
 · intro hN hρ hx hy
   exact ⟨PairFrameJoinData.gates_length_le u v N rho x y hN hρ hx hy,
    PairFrameJoinData.output_length_le u v N rho x y hN hρ hx hy⟩

def frameQuality (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (x y : PairFrameJoinData.Vec) (ζ : ℝ) : Prop :=
 (‖ReciprocalFrameData.phase N rho x‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (ReciprocalFrameData.codes N rho x)-
   ReciprocalFrameData.phase N rho x • spinorFrame
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖<ζ) ∧
 (‖ReciprocalFrameData.phase N rho y‖=1 ∧
  ‖LocalMacroCompiler.oneWordMatrix (ReciprocalFrameData.codes N rho y)-
   ReciprocalFrameData.phase N rho y • spinorFrame
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖<ζ)

/-- The very same run emits both frame codes with their original projective
quality whenever their reciprocal precision meets the requested tolerance. -/
theorem raw_two_frames_certified :
 ∃ (states : ℕ) (P : FrameConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (x y : PairFrameJoinData.Vec),
 Runs M (PairFrameJoinData.inputs u v N rho x y) (PairFrameJoinData.output u v N rho x y)
  (coef*frameBudget P u v N rho x y) (coef*frameBudget P u v N rho x y) ∧
 FiniteAlgorithmContract.decodeWord d (PairFrameJoinData.output u v N rho x y)=
  some (PairFrameJoinData.gates u v N rho x y) ∧
 ∀ ζ : ℝ, 0<N → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  1/(N:ℝ)≤ζ → frameQuality N rho x y ζ := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_two_frames
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v N rho x y
 refine ⟨(hM d u v N rho x y).1,(hM d u v N rho x y).2.1,?_⟩
 intro ζ hN hρ hx hy hζ
 have hp:=PairFrameJoinData.frame_guarantees N rho x y hN hρ hx hy
 have he:=PairFrameJoinData.frame_errors_lt_tolerance N rho x y ζ hN hρ hx hy hζ
 exact ⟨⟨hp.1.1,he.1⟩,⟨hp.2.1,he.2⟩⟩

def explicitFrameBudget {d : ℕ} (P : FrameConstants) (u v : Fin d) (N : ℕ)
 (rho : Frac) (x y : PairFrameJoinData.Vec) :=
 let a:=PairFrameJoinData.leftInput u N rho x
 let b:=PairFrameJoinData.rightInput v N rho y
 let L:=(framed a++b).length
 let W:=(4*d+19)*(288*N)+1
 5101*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (frameTime P a N)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget L (frameTime P b N)+100000*(1+2*W)^3+
  (2+4*W)^2+(2+4*W)^4+1

/-- The same physical run has a bound expressed in the actual input length,
dimension, N, and both complete frame-child time bounds. -/
theorem raw_two_frames_bounded :
 ∃ (states : ℕ) (P : FrameConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (N : ℕ) (rho : Frac) (x y : PairFrameJoinData.Vec),
 0<N → 0<value rho →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 Runs M (PairFrameJoinData.inputs u v N rho x y) (PairFrameJoinData.output u v N rho x y)
  (coef*explicitFrameBudget P u v N rho x y) (coef*explicitFrameBudget P u v N rho x y) ∧
 decodeWord d (PairFrameJoinData.output u v N rho x y)=some (PairFrameJoinData.gates u v N rho x y) ∧
 (∀ ζ : ℝ, 1/(N:ℝ)≤ζ → frameQuality N rho x y ζ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_two_frames_certified
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v N rho x y hN hρ hx hy
 have h:=hM d u v N rho x y
 have hb:frameBudget P u v N rho x y ≤ explicitFrameBudget P u v N rho x y :=
  frameBudget_bound P u v N rho x y hN hρ hx hy
 have hfee:=Nat.mul_le_mul_left coef hb
 exact ⟨runs_mono h.1 hfee hfee,h.2.1,fun ζ hζ=>h.2.2 ζ hN hρ hx hy hζ⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairProducerResources
