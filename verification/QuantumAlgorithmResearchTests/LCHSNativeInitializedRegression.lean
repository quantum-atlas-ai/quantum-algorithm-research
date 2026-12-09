import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
open Qatlib.Concepts.PauliClifford.ExactRank
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent full G109 contract, including the complete inherited native
machine endpoint, and direction-sensitive original-input trial consumers. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
namespace Qatlib.Tests.LCHSNativeInitializedRegression
open Turing Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open NativeWord
open QuantumAlgorithmResearch.DenseHistory

open scoped Classical BigOperators ENNReal

/-- The complete frozen original-input trial endpoint. Its G107 conjunction
is expanded here too, including all machine checkpoints and semantic fields. -/
def G109 : Prop :=
  (
∃ (q₀ : ℕ) (N : TM0.Machine (Option Bool) (Fin (q₀+1))) (C : ℕ),
    0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value → 0<E.value → E.value≤1 →
    0<Z.value → Z.value<1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ),
    let H := budgetParameter A Ω T E Z n p q i₀ rounds
    let first := NativeWordMachine.initial A Ω T E Z n p q i₀ rounds
    let output := expectedOutput A Ω T E Z n p q i₀ rounds
    ∃ (numericSteps builderSteps emitterSteps steps : ℕ)
      (numericVar finalVar : NativeWordMachine.Local)
      (builderCfg emitterCfg : StackConfig),
      0<numericSteps ∧ numericSteps<builderSteps ∧ builderSteps<emitterSteps ∧
      emitterSteps<steps ∧ steps≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program numericSteps first=
        some (numericCheckpoint A Ω T E Z n p q i₀ rounds numericVar) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program builderSteps first=some builderCfg ∧
      builderCfg.l=some .seed ∧
      (∀ i : Fin 7,builderCfg.stk (.builder (NativeWordBuilder.outputBank i))=
        (expectedBuffer A Ω T E Z n p q i₀ rounds i).reverse) ∧
      (∀ i : Fin 191,builderCfg.stk (.builder (.numeric i))=numericTapes A Ω T E Z i) ∧
      (∀ i : Fin 5,builderCfg.stk (.builder (.meta i))=metadata n p q i₀ rounds i ∧
        builderCfg.stk (.metadataReverse i)=(metadata n p q i₀ rounds i).reverse) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program emitterSteps first=some emitterCfg ∧
      emitterCfg.l=some (.emitter (.start 0)) ∧
      (∀ s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Emitter.Slot,emitterCfg.stk (.emitter s)=
        (Function.update (fun _ => []) (.inl .tag)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emitterInput fixedPlan (expectedParameters A Ω T E Z n p q i₀ rounds) 0).reverse) s) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program steps first=
        some (NativeWordMachine.final output finalVar) ∧
      TM2.step NativeWordMachine.program (NativeWordMachine.final output finalVar)=none ∧
      (∀ j<steps,∃ cfg : StackConfig,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program j first=some cfg ∧ cfg.l≠none) ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program (steps+1+extra) first=none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeWordMachine.program steps first≤C*H^12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeWordMachine.program steps first≤C*H^12 ∧
      1+(combinedInput A Ω T E Z n p q i₀ rounds).length+output.length≤C*H ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (combinedInput A Ω T E Z n p q i₀ rounds) output
        (C*H^12) (C*H^12) ∧
      let r := (computedRawSchedule A Ω T E Z).value
      let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
      let ops := expectedOps A Ω T E Z n p q i₀ rounds
      let actual := denote n ops
      let plain := localPhysicalAAWord n p q c.1 c.2.1 c.2.2 r.prepareBits i₀ rounds
      decode (expectedOutput A Ω T E Z n p q i₀ rounds)=some (n,ops) ∧
      Legal n ops ∧
      actual=plain ∧
      adjointQueryCount actual=2*rounds+1 ∧
      adjointGateCount actual=(2*rounds+1)*(2*n+5)+rounds*
        ((localSourceSteps (2+n) (localDataJoin n (explicitThreeLabelCode none,i₀))).length+1) ∧
      ops.length=adjointQueryCount actual+adjointGateCount actual ∧
      (∀ op ∈ ops,match denoteOpcode n op with
        | .gate U => U ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ
        | _ => True) ∧
      (∀ (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (ψ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)),
        evaluate O actual *ᵥ ψ=evaluate O plain *ᵥ ψ) ∧
      (∀ O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
        O ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ →
        evaluate O actual ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ)
  ) ∧
  ∀ (A Ω T E Z : BinaryRationalInput),
    0 < A.value → A.value < Ω.value → 0 < E.value → E.value ≤ 1 →
    0 < Z.value → Z.value < 1 →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
      (B : Matrix (Reg n) (Reg n) ℂ),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    regPauliString n p * regPauliString n q =
      -(regPauliString n q * regPauliString n p) →
    let s := NativeInitialized.windowBits A Ω T E Z
    let M := 2 ^ s
    let oldY := rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀
    let nativeY := NativeInitialized.run A Ω T E Z n p q i₀ B
    s = rationalAmplificationBits
      (rationalTightFamilyRadius A.value Ω.value T.value E.value) ∧
    (∀ r : ℕ,
      let bytes := NativeInitialized.emittedBytes A Ω T E Z n p q i₀ r
      let ops := NativeWord.expectedOps A Ω T E Z n p q i₀ r
      let word := NativeInitialized.emittedSteps A Ω T E Z n p q i₀ r
      NativeWord.decode bytes = some (n, ops) ∧
      NativeInitialized.chronologicalRecords n bytes = ops.reverse ∧
      word = (NativeWord.denote n ops).reverse ∧
      WellFormedAdjointCircuit word ∧
      NativeInitialized.forwardCalls word = r+1 ∧ NativeInitialized.backwardCalls word = r ∧
      adjointQueryCount word = NativeInitialized.forwardCalls word + NativeInitialized.backwardCalls word ∧
      adjointGateCount word = adjointGateCount
        (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r) ∧
      nativeY r = oldY r ∧
      (∀ X : Operator (NativeInitialized.Dimension n),
        NativeInitialized.cpFold n B word X = conjBranch
          (relabelGate (localPhysicalFinCode n)
            (evaluate (localPhysicalInput n B)
              (rationalLocalGeneratedWord n p q A.value Ω.value T.value E.value i₀ r))) X)) ∧
    ∃ (J : ℕ → Instrument (NativeInitialized.Outcome n) (NativeInitialized.Dimension n) (NativeInitialized.Dimension n))
      (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (oldY r)),
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
        (J r).branch (κ,z) = NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z) ∧
      (∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome)
          (X : Operator (NativeInitialized.Dimension n)),
        (J r).branch (κ,z) X =
          Matrix.trace ((QuantumAlgorithmResearch.DenseHistory.wireResetInstrument (localPhysicalQubits n)).branch κ X) •
            (FineLabel.instrument n).branch z
              (outerProduct (relabelState (localPhysicalFinCode n) (nativeY r)))) ∧
      ∀ ρ : NativeInitialized.Density n,
        let raw := NativeInitialized.rawLaw n s J ρ
        let law := NativeInitialized.trial A Ω T E Z n p q i₀ B s J ρ
        raw.map (fun z => ((z.1.2.1, FineLabel.accept z.1.2.2), z.2)) =
          rationalBornTrialLaw s oldY hy (localPhysicalSuccessSet n) ∧
        law.map (fun z => (z.output, z.core)) =
          rationalLocalGeneratedTrial n p q B A.value Ω.value T.value E.value i₀ s hy ∧
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) ∧
        (∀ (κ : LocalResetLeaf n) (bits : Reg (s+1))
            (z : FineLabel.Outcome) (k : ℕ),
          raw ((κ,bits,z),k) = fairBitsCosted (s+1) (bits,k) *
            ENNReal.ofReal (instrumentProb (J (rationalWindowRound s bits).val)
              ρ.val (κ,z))) ∧
        (∀ z ∈ law.support,
          let leaf := observedLeaf 1 (QuantumAlgorithmResearch.DenseHistory.wireResetProgram (localPhysicalQubits n)) z.resetLeaf
          z.rounds = (rationalWindowRound s z.sample).val ∧
          z.forwardQueries = z.rounds+1 ∧ z.backwardQueries = z.rounds ∧
          z.core 0 = s+1 ∧ z.core 1 = 0 ∧
          z.core 2 = z.forwardQueries+z.backwardQueries ∧ z.core 2 ≤ 2*M-1 ∧
          z.core 3 ≤ M*(38*n+83) ∧
          z.initializationGates = leaf.gates + (localPhysicalInitializationFlips n i₀).length ∧
          z.initializationMeasurements = leaf.measurements ∧
          z.initializationGates ≤ localPhysicalQubits n+(2+n) ∧
          z.initializationMeasurements = localPhysicalQubits n ∧
          z.labelMeasurements = 2 ∧
          (∃ i : FineLabel.Leaf n,
            FineLabel.outcome n i = z.labels ∧
            let l := observedLeaf 1 (FineLabel.program n) i
            l.accepted = FineLabel.accept z.labels ∧
            l.queries = 0 ∧ l.gates = 0 ∧ l.measurements = z.labelMeasurements) ∧
          NativeInitialized.quantumOverhead z ≤ M*(38*n+83)+2*localPhysicalQubits n+(2+n)+2 ∧
          (∀ φ, z.output = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
            z.physical.val = outerProduct (relabelState (localPhysicalFinCode n)
              (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
            Matrix.traceNorm (outerProduct φ-NativeInitialized.targetDensity A Ω T n p q i₀ B) ≤
              (E.value : ℝ)))

example : G109 ↔ NativeInitialized.NativeInitializedSpecification := Iff.rfl

example : G109 := NativeInitialized.native_initialized_trial

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitialized.native_initialized_trial

private def phaseHadamard : Matrix Bool Bool ℂ := Qatlib.Concepts.GateVocabulary.GateVocab.phaseS * Hadamard

private theorem phaseHadamard_unitary :
    phaseHadamard ∈ Matrix.unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ Qatlib.Concepts.GateVocabulary.GateVocab.phaseS_unitary hadamard_unitary

/-- This is a genuine non-Hermitian supplied preparation unitary. A Pauli or
a global phase times H would not detect an inverse-direction channel error. -/
theorem backend_not_hermitian : phaseHadamard ≠ phaseHadamardᴴ := by
  intro heq
  have h := congrArg (fun U : Matrix Bool Bool ℂ => (U true false).im) heq
  norm_num [phaseHadamard, Qatlib.Concepts.GateVocabulary.GateVocab.phaseS, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, Hadamard, Complex.mul_im] at h

/-- The actual chronological evaluator separates forward and inverse calls,
and distinguishes the placement of a noncommuting known Z gate. -/
theorem order_and_direction :
    NativeInitialized.chronologicalRun phaseHadamard
        [.forward, .gate PauliZ] (Qatlib.Foundations.PureStateMath.Ket false) true =
          -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ ∧
    NativeInitialized.chronologicalRun phaseHadamard
        [.gate PauliZ, .forward] (Qatlib.Foundations.PureStateMath.Ket false) true =
          Complex.I * (Real.sqrt 2 : ℂ)⁻¹ ∧
    NativeInitialized.chronologicalRun phaseHadamard
        [.backward] (Qatlib.Foundations.PureStateMath.Ket false) true = (Real.sqrt 2 : ℂ)⁻¹ := by
  norm_num [NativeInitialized.chronologicalRun, instructionMatrix, ApplyGate,
    phaseHadamard, Qatlib.Concepts.GateVocabulary.GateVocab.phaseS, Hadamard, PauliZ, Qatlib.Foundations.PureStateMath.Ket,
    Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_bool,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply]

theorem bidirectional_receipt :
    NativeInitialized.forwardCalls
        ([.forward, .gate PauliZ, .backward] : List (AdjointStep Bool)) = 1 ∧
      NativeInitialized.backwardCalls
        ([.forward, .gate PauliZ, .backward] : List (AdjointStep Bool)) = 1 ∧
      adjointGateCount
        ([.forward, .gate PauliZ, .backward] : List (AdjointStep Bool)) = 1 := by
  decide

private def aInput : BinaryRationalInput := ⟨2,4⟩
private def omegaInput : BinaryRationalInput := ⟨2,2⟩
private def timeInput : BinaryRationalInput := ⟨0,3⟩
private def errorInput : BinaryRationalInput := ⟨2,2⟩
private def failureInput : BinaryRationalInput := ⟨2,4⟩
private def xAxis : Fin 1 → Fin 4 := fun _ => 1
private def zAxis : Fin 1 → Fin 4 := fun _ => 3
private def sourceBasis : Reg 1 := fun _ => true
private def backend : Matrix (Reg 1) (Reg 1) ℂ :=
  relabelGate Qatlib.Concepts.GateVocabulary.GateVocab.regOneBool.symm phaseHadamard

private theorem pos_two : ((2 : PosNum) : ℚ) = 2 := by
  change ((1 : ℚ) + 1) = 2
  norm_num

private theorem pos_four : ((4 : PosNum) : ℚ) = 4 := by
  change ((1 : ℚ) + 1) + ((1 : ℚ) + 1) = 4
  norm_num

private theorem znum_two : ((2 : ZNum) : ℚ) = 2 := by
  change ((1 : ℚ) + 1) = 2
  norm_num

private theorem fixture_values :
    aInput.value = (1/2 : ℚ) ∧ omegaInput.value = 1 ∧ timeInput.value = 0 ∧
      errorInput.value = 1 ∧ failureInput.value = (1/2 : ℚ) := by
  norm_num [aInput, omegaInput, timeInput, errorInput, failureInput,
    BinaryRationalInput.value, pos_two, pos_four, znum_two]

private theorem backend_unitary : backend ∈ Matrix.unitaryGroup (Reg 1) ℂ :=
  (relabelGate_mem_unitaryGroup Qatlib.Concepts.GateVocabulary.GateVocab.regOneBool.symm phaseHadamard).mpr
    phaseHadamard_unitary

private theorem fixture_anticommute :
    regPauliString 1 xAxis * regPauliString 1 zAxis =
      -(regPauliString 1 zAxis * regPauliString 1 xAxis) := by
  change pauliProductDensity (fun _ : Fin 1 => pauliX) *
      pauliProductDensity (fun _ : Fin 1 => pauliZ) =
    -(pauliProductDensity (fun _ : Fin 1 => pauliZ) *
      pauliProductDensity (fun _ : Fin 1 => pauliX))
  rw [pauliProductDensity_mul, pauliProductDensity_mul]
  ext x y
  cases hx : x 0 <;> cases hy : y 0 <;>
    norm_num [pauliProductDensity, pauliX, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, boolEquivFin2, hx, hy]

attribute [local irreducible] computedRawSchedule NativeInitialized.windowBits
  NativeInitialized.emittedSteps NativeWord.expectedOps NativeWord.numericTapes

/-- The actual original unreduced input, not a supplied word, decodes correctly
at zero rounds and gives one forward preparation call and no inverse call. -/
theorem unreduced_zero_round :
    NativeWord.decode
        (NativeInitialized.emittedBytes aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 0) =
        some (1, NativeWord.expectedOps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 0) ∧
    NativeInitialized.forwardCalls
        (NativeInitialized.emittedSteps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 0) = 1 ∧
    NativeInitialized.backwardCalls
        (NativeInitialized.emittedSteps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 0) = 0 := by
  have fixtureContract := NativeInitialized.native_initialized_trial.2
    aInput omegaInput timeInput errorInput failureInput
    (by rw [fixture_values.1]; norm_num)
    (by rw [fixture_values.1, fixture_values.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1])
    (by rw [fixture_values.2.2.2.2]; norm_num)
    (by rw [fixture_values.2.2.2.2]; norm_num)
    1 xAxis zAxis sourceBasis backend backend_unitary fixture_anticommute
  obtain ⟨hd,_,_,_,hf,hb,_,_,_,_⟩ := fixtureContract.2.1 0
  exact ⟨hd,hf,hb⟩

/-- At one round the actual decoded CP fold has both charged directions,
and agrees on every operator with the original physical amplification word. -/
theorem unreduced_one_round (X : Operator (NativeInitialized.Dimension 1)) :
    NativeInitialized.forwardCalls
        (NativeInitialized.emittedSteps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 1) = 2 ∧
    NativeInitialized.backwardCalls
        (NativeInitialized.emittedSteps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 1) = 1 ∧
    NativeInitialized.cpFold 1 backend
        (NativeInitialized.emittedSteps aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis 1) X =
      conjBranch (relabelGate (localPhysicalFinCode 1)
        (evaluate (localPhysicalInput 1 backend)
          (rationalLocalGeneratedWord 1 xAxis zAxis
            aInput.value omegaInput.value timeInput.value errorInput.value sourceBasis 1))) X := by
  have fixtureContract := NativeInitialized.native_initialized_trial.2
    aInput omegaInput timeInput errorInput failureInput
    (by rw [fixture_values.1]; norm_num)
    (by rw [fixture_values.1, fixture_values.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1])
    (by rw [fixture_values.2.2.2.2]; norm_num)
    (by rw [fixture_values.2.2.2.2]; norm_num)
    1 xAxis zAxis sourceBasis backend backend_unitary fixture_anticommute
  obtain ⟨_,_,_,_,hf,hb,_,_,_,hcp⟩ := fixtureContract.2.1 1
  exact ⟨hf,hb,hcp X⟩

/-- One actual instrument family works for every incoming physical density.
Its fine trial retains the old output/core law, with both final label
measurements and all initialization costs charged in the supported receipts. -/
theorem actual_fine_trial :
    ∃ (J : ℕ → Instrument (NativeInitialized.Outcome 1)
        (NativeInitialized.Dimension 1) (NativeInitialized.Dimension 1))
      (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun 1 xAxis zAxis backend
        aInput.value omegaInput.value timeInput.value errorInput.value sourceBasis r)),
      (∀ r κ labels, (J r).branch (κ,labels) =
        NativeInitialized.initializedBranch aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis backend r κ labels) ∧
      ∀ ρ : NativeInitialized.Density 1,
        let s := NativeInitialized.windowBits aInput omegaInput timeInput errorInput failureInput
        let law := NativeInitialized.trial aInput omegaInput timeInput errorInput failureInput
          1 xAxis zAxis sourceBasis backend s J ρ
        law.map (fun z => (z.output,z.core)) =
          rationalLocalGeneratedTrial 1 xAxis zAxis backend
            aInput.value omegaInput.value timeInput.value errorInput.value sourceBasis s hy ∧
        Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun z => z.output = none) ≤ ENNReal.ofReal (7/8 : ℝ) ∧
        (∀ z ∈ law.support,
          z.labelMeasurements = 2 ∧
          z.forwardQueries = z.rounds+1 ∧ z.backwardQueries = z.rounds ∧
          z.initializationMeasurements = 5 ∧
          NativeInitialized.quantumOverhead z ≤ (2^s)*121+15 ∧
          ∀ φ, z.output = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
            z.physical.val = outerProduct (relabelState (localPhysicalFinCode 1)
              (localPhysicalEmbed 1 (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
            Matrix.traceNorm (outerProduct φ-
              NativeInitialized.targetDensity aInput omegaInput timeInput 1
                xAxis zAxis sourceBasis backend) ≤ (errorInput.value : ℝ)) := by
  have fixtureContract := NativeInitialized.native_initialized_trial.2
    aInput omegaInput timeInput errorInput failureInput
    (by rw [fixture_values.1]; norm_num)
    (by rw [fixture_values.1, fixture_values.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1]; norm_num)
    (by rw [fixture_values.2.2.2.1])
    (by rw [fixture_values.2.2.2.2]; norm_num)
    (by rw [fixture_values.2.2.2.2]; norm_num)
    1 xAxis zAxis sourceBasis backend backend_unitary fixture_anticommute
  obtain ⟨J,hy,hbranch,_,htrial⟩ := fixtureContract.2.2
  refine ⟨J,hy,hbranch,?_⟩
  intro ρ
  obtain ⟨_,hmargin,hfailure,_,hsupport⟩ := htrial ρ
  refine ⟨hmargin,hfailure,?_⟩
  intro z hz
  obtain ⟨_,hf,hb,_,_,_,_,_,_,_,_,hm,hl,_,hcost,hout⟩ := hsupport z hz
  refine ⟨hl,hf,hb,?_,?_,?_⟩
  · norm_num [localPhysicalQubits] at hm
    exact hm
  · norm_num [localPhysicalQubits] at hcost
    exact hcost
  · intro φ hφ
    exact hout φ hφ

#print axioms backend_not_hermitian
#print axioms order_and_direction
#print axioms unreduced_zero_round
#print axioms unreduced_one_round
#print axioms actual_fine_trial

end Qatlib.Tests.LCHSNativeInitializedRegression
