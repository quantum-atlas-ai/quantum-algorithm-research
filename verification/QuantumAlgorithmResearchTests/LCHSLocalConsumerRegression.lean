import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalRetry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BinaryArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Independent complete contracts and boundary consumers for physical label
measurement, realized local retries, and the explicitly scoped binary backend. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Qatlib.Tests.LCHSLocalConsumer
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ENNReal

/-- G42: the actual physical encoding preserves label Born measurement and
its full coherent successful output, including zero-probability branches. -/
def G42 : Prop :=
  ∀ (n : ℕ) (y : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)),
    let S := Finset.univ.filter (fun x : Option (Fin 2) × Reg n => x.1 = none)
    let Y := localPhysicalEmbed n y
    let P := Projector (localPhysicalSuccessSet n)
    let v : Qatlib.Foundations.PureStateMath.QState (Reg n) := fun x => y (none, x)
    Function.Injective (localPhysicalCode n) ∧
    Y = finiteBasisPadState (localPhysicalCode n) y ∧
    (Qatlib.Foundations.PureStateMath.Normalized y → Qatlib.Foundations.PureStateMath.Normalized Y) ∧
    (∀ z : LocalPhysicalRegister n,
      (reflectionSplit (2 + n) z).2 ≠ (fun _ => false) → Y z = 0) ∧
    localPhysicalReadData n Y = v ∧
    (∀ o : Bool, ProjectiveBranchMass P o Y = ProjectiveBranchMass (Projector S) o y) ∧
    ProjectiveConditionalState P true Y =
      (ConditionalState v).map (fun φ =>
        localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)) ∧
    (ProjectiveConditionalState P true Y).map (localPhysicalReadData n) = ConditionalState v

/-- G43: original finite local data constructs normalized actual physical runs
and their realized costs. Pauli validity is derived, never passed as an oracle. -/
def G43 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    let P := regPauliString n p
    let Q := regPauliString n q
    P ∈ Matrix.unitaryGroup (Reg n) ℂ ∧ Q ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
    P * P = 1 ∧ Q * Q = 1 ∧
    (∀ r : ℕ,
      let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
      let Y := rationalLocalGeneratedRun n p q B a ω t ε i₀ r
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word = 2 * r + 1 ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word ≤ r * (38 * n + 83) + 2 * n + 5 ∧
      Y = localPhysicalEmbed n (rationalGeneratedRun P Q B a ω t ε i₀ r) ∧
      Qatlib.Foundations.PureStateMath.Normalized Y)

/-- G44: the original input determines a genuine local-word/Born trial and its
local receipts, without an added success, normalization or precision promise. -/
def G44 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    B ∈ Matrix.unitaryGroup (Reg n) ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let y := rationalLocalGeneratedRun n p q B a ω t ε i₀
      let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
      let M : ℕ := 2 ^ s
      (∀ r : ℕ,
        ProjectiveConditionalState (Projector (localPhysicalSuccessSet n)) true (y r) =
          (ConditionalState (localPhysicalReadData n (y r))).map (fun φ =>
            localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event trial (fun x => x.1 = none) ≤ ENNReal.ofReal (7 / 8 : ℝ) ∧
      (∀ x ∈ trial.support,
        x.2 0 = s + 1 ∧ x.2 1 = 0 ∧ x.2 2 ≤ 2 * M - 1 ∧
        x.2 3 ≤ M * (38 * n + 83) ∧
        (∀ φ, x.1 = some φ → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))

/-- G45: the actual local program returns the first successful coherent data
state and accounts for every failed and successful local execution. -/
def G45 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (a ω t ε ζ : ℚ) (i₀ : Reg n) (s : ℕ),
    regPauliString n p * regPauliString n q = -(regPauliString n q * regPauliString n p) →
    B ∈ Matrix.unitaryGroup (Reg n) ℂ → 0 < a → a < ω → 0 < ε → ε ≤ 1 →
    0 < ζ → ζ < 1 →
    s = rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) →
    ∃ hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r),
      let trial := rationalLocalGeneratedTrial n p q B a ω t ε i₀ s hy
      let fuel := rationalRetryFuel ζ
      let law := rationalRetryRun trial fuel
      let M : ℕ := 2 ^ s
      let C : RationalResourceLedger := ![s + 1, 0, 2 * M - 1, M * (38 * n + 83)]
      let E := fun i : Fin 4 => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectation law
        (fun x => (rationalRetryRunLedger x.1 i : ℝ≥0∞))
      let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
      let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤ ENNReal.ofReal (ζ : ℝ) ∧
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ 8 ∧
      E 0 = ((s + 1 : ℕ) : ℝ≥0∞) * Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ∧ E 1 = 0 ∧
      (∀ i : Fin 4, E i ≤ 8 * (C i : ℝ≥0∞)) ∧
      E 3 ≤ ENNReal.ofReal (8 * (32 * D ^ 2 + 2) * (38 * (n : ℝ) + 83)) ∧
      (∀ x ∈ law.support,
        x.2 ≤ fuel ∧ rationalRetryRunLedger x.1 0 = x.2 * (s + 1) ∧
        (∀ i : Fin 4, rationalRetryRunLedger x.1 i ≤ x.2 * C i) ∧
        (∀ φ ledger, x.1 = Sum.inl (φ, ledger) → Qatlib.Foundations.PureStateMath.Normalized φ ∧
          Matrix.traceNorm (outerProduct φ - staticLchsOutputDensity
            (NormedSpace.exp ((t : ℝ) • (-(a : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator (regPauliString n p) (regPauliString n q) a ω)) *ᵥ
                (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ)))

/-- G46: genuine binary recursive arithmetic, including all suffix copies and
carry/addition subcalls. Visits are binary-clause work, not an unproved bit-time
interpretation or a cost formula substituted for actual execution. -/
def G46 : Prop :=
  (∀ a : PosNum, (countedBinaryCopy a).value = a ∧
    (countedBinaryCopy a).visits = a.natSize ∧
    (countedBinarySucc a).value = PosNum.succ a ∧
    (countedBinarySucc a).visits = a.natSize) ∧
  (∃ C : ℕ, 0 < C ∧ ∀ a b : PosNum,
    (countedBinaryAdd a b).value = a + b ∧
    ((countedBinaryAdd a b).value : ℕ) = (a : ℕ) + (b : ℕ) ∧
    (countedBinaryAdd a b).visits ≤ C * (a.natSize + b.natSize + 1) ^ 2 ∧
    (countedBinaryMul a b).value = a * b ∧
    ((countedBinaryMul a b).value : ℕ) = (a : ℕ) * (b : ℕ) ∧
    (countedBinaryMul a b).visits ≤ C * (a.natSize + b.natSize + 1) ^ 3)

/-- G47: a fixed finite bit-stack program really copies an arbitrary bit string,
preserves its input, clears scratch, and halts after the stated primitive steps.
This is the first explicit execution bridge; other arithmetic is not inferred. -/
def G47 : Prop :=
  ∀ bits : List Bool,
    bitStackRun binaryCopyProgram (5 * bits.length + 2) (binaryCopyInput bits) =
      binaryCopyOutput bits ∧
    binaryCopyProgram (binaryCopyOutput bits).pc = BitStackInstruction.halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryCopyProgram (5 * bits.length + 2 + extra) (binaryCopyInput bits) =
        binaryCopyOutput bits) ∧
    (∀ k : ℕ, k ≤ 5 * bits.length + 2 →
      bitStackStoredBits (bitStackRun binaryCopyProgram k (binaryCopyInput bits)) ≤
        6 * bits.length + 2)

example : G42 := local_physical_padding_and_label_output
example : G43 := rational_local_generated_runs
example : G44 := rational_local_generated_trial
example : G45 := rational_local_retry_resources
example : G46 := counted_binary_arithmetic_work
example : G47 := binary_stack_copy_execution

-- The measurement tests the label alone, including arbitrary work coordinates.
example (n : ℕ) (x : Reg n) (work : Reg (2 + n - 1)) :
    (reflectionSplit (2 + n)).symm
      (localDataJoin n (explicitThreeLabelCode none, x), work) ∈
        localPhysicalSuccessSet n := by
  simp [localPhysicalSuccessSet]

-- Clean workspace is a property of the embedded state, never postselection.
example (n : ℕ) (y : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n))
    (z : LocalPhysicalRegister n)
    (h : (reflectionSplit (2 + n) z).2 ≠ (fun _ => false)) :
    localPhysicalEmbed n y z = 0 :=
  (local_physical_padding_and_label_output n y).2.2.2.1 z h

example (n : ℕ) (φ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    localPhysicalReadData n
      (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)) = φ := by
  rw [localPhysicalReadData_embed]
  ext x
  simp [TensorState, Qatlib.Foundations.PureStateMath.Ket]

-- No positive-mass premise conceals the zero conditional branch.
example (n : ℕ) :
    ProjectiveConditionalState (Projector (localPhysicalSuccessSet n)) true
      (localPhysicalEmbed n (0 : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n))) = none := by
  rw [(local_physical_padding_and_label_output n 0).2.2.2.2.2.2.1]
  simp [ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

-- Kernel evaluation checks carry work and the non-free base-case copy.
example : ((countedBinaryAdd 13 7).value : ℕ) = 20 ∧
    (countedBinaryAdd 13 7).visits = 9 := by decide
example : ((countedBinaryMul 13 7).value : ℕ) = 91 ∧
    (countedBinaryMul 13 7).visits = 25 := by decide
example : ((countedBinaryMul 17 .one).value : ℕ) = 17 ∧
    (countedBinaryMul 17 .one).visits = 6 := by decide

-- The actual stack program preserves bit order and erases its work stack.
example : let out := bitStackRun binaryCopyProgram 17 (binaryCopyInput [true, false, true])
    out.pc = 8 ∧ out.tapes 0 = [true, false, true] ∧
      out.tapes 1 = [true, false, true] ∧ out.tapes 2 = [] := by decide
example : bitStackRun binaryCopyProgram 2 (binaryCopyInput []) =
    binaryCopyOutput [] := by decide

end Qatlib.Tests.LCHSLocalConsumer
