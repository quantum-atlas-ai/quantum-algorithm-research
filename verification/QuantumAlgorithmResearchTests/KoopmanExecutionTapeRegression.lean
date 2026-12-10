module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ClockNative
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationNative
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationSemantics
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InputStart
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.NativeWord
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PaidNativeWord
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.WordExecution

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
open PhaseEstimation LCUWalk ExecutionTape
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.FixedGateSynthesis

example {n L : ℕ} (hn : 3 ≤ n)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    let b := phaseBits τ ht
    let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
    let raw :=
      (XorNative.compile (seedWidth n L) ((ExecutionTape.program b).flatMap queries)).filterMap
        XorNative.queryDirection
    raw.count .xorForward + raw.count .xorInverse + 4 = 4*2^b ∧
    τ*(2 : ℝ)^b < 2*(34*(32*Real.pi)) ∧
    ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed defect x y α τ ht) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observed defect x y α τ ht) :=
  full_tape_detector hn flip hflip α x y τ ht htop hα

example {n L b : ℕ} (defect : MGGVertex n → MGGSlot × Fin L → Bool) (x y : ℝ) (α : ℂ) :
    (ExecutionTape.program b).foldl (step defect x y α) (ClockCircuit.start (b := b) α) =
      ClockCircuit.run (margulisTransport n L defect) x y α :=
  run_eq defect x y α

example (b w : ℕ) :
    (XorNative.compile w ((ExecutionTape.program b).flatMap queries)).countP XorNative.isCnot =
      6*w*(2^b-1) :=
  transport_cnot_count b w

example :
    ∃ (S : ScalarPhaseSynthesizer) (C : ℕ), ∀ b k : ℕ, 1 ≤ k →
      (∀ g ∈ ClockNative.clockCodes b,
        Accepts b g k (nextSegment (transportSynth S) b g k) ∧
        (nextSegment (transportSynth S) b g k).width ≤ b+1) ∧
      2*((ClockNative.segments S b k).map (fun a => a.word.length)).sum ≤
        b*(b+3)*(22+C*(2*(k+1))^4) :=
  ClockNative.uniform_clock_synthesis

example (b : ℕ) : ((ClockNative.clockCodes b).length : ℝ) *
      tolerance (ClockNative.precision b) ≤ 1/128 :=
  ClockNative.clock_error_budget b

example {n L : ℕ} (hn : 3 ≤ n)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y : ℚ) (τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    let b := phaseBits τ ht
    let z : ℂ := ((x : ℝ) : ℂ)+((y : ℝ) : ℂ)*Complex.I
    let w := seedWidth n L
    let t := (ExecutionTape.program b).flatMap (controlledTransportWord w)
    let q := t.filterMap FlaggedTransport.queryDirection
    q.count .xorForward + q.count .xorInverse + 4 = 4*2^b ∧
    t.length = (24+6*w)*(2^b-1) ∧
    τ*(2 : ℝ)^b < 2*(34*(32*Real.pi)) ∧
    ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observedRational defect x y τ ht) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observedRational defect x y τ ht) :=
  full_rational_tape_detector hn flip hflip α x y τ ht htop hα

open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctEval)
open scoped Matrix.Norms.L2Operator BigOperators Classical

example :
    ∃ C : ℕ, ∀ prec : ℕ, ∃ rotations : PreparationNative.RotationWords,
      (∀ q rev, 0 ≤ q → q ≤ 1 →
        ‖RotationNative.matrix q rev - ctEval (rotations q rev)‖ ≤ ((2 : ℝ)⁻¹)^prec) ∧
      (∀ x y : ℚ, |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        (PreparationNative.emitSelector rotations x y).length ≤ 33+14*(8+max 1 (C*(prec+1)^4))) ∧
      ∀ k n : ℕ, 2*(PreparationNative.emitNative rotations
        (TreePreparation.emit (TreePreparation.rangeTree k n))).length ≤
          k*(k+1)*(2*k+max 1 (C*(prec+1)^4)) := by
  obtain ⟨C,hC⟩ := PreparationNative.uniform_rotation_words
  refine ⟨C,fun prec => ?_⟩
  obtain ⟨rotations,hr⟩ := hC prec
  have hlen q rev hq₁ hq₂ := (hr q rev hq₁ hq₂).2
  refine ⟨rotations,fun q rev hl hu => (hr q rev hl hu).1,
    fun x y hs => PreparationNative.selector_native_length rotations _ x y hs hlen,?_⟩
  intro k n
  let t := TreePreparation.rangeTree k n
  have ht := TreePreparation.range_valid k n
  have hl := PreparationNative.native_length rotations k _ (TreePreparation.emit t)
    (fun g hg => ⟨TreePreparation.emit_valid t ht g hg, PreparationNative.depth_tree t g hg⟩) hlen
  exact (Nat.mul_le_mul_left 2 hl).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (TreePreparation.range_length k n))

example (b n L : ℕ) (α : ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    ClockCircuit.start (b := b) (V := MGGVertex n) (A := MGGSlot × Fin L) α =
        InputStart.phase L α • InputStart.start b n L ∧
      Complex.normSq (InputStart.phase L α) = 1 :=
  ⟨InputStart.start_eq b n L α, InputStart.phase_unit L α hα⟩

example (rotations : PreparationNative.RotationWords) (n L units : ℕ)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    let w := seedWidth n L
    2*(InputStart.nativeWord rotations n L).length ≤ w*(w+1)*(2*w+max 1 units)+10 :=
  InputStart.nativeWord_length rotations n L units hr

example {k : ℕ} (rotations : PreparationNative.RotationWords) (p : PreparationNative.Placement)
    (hi : p.target < k) (hp : ∀ c ∈ p.tests, c.wire ≠ p.target)
    (f : PreparationSemantics.State k) (r : InverseFourier.Bits k) :
    PreparationSemantics.execute (PreparationNative.emitPlacement rotations p) f r (fun _ => false) =
      if p.tests.all (PrefixControl.Condition.holds (InverseFourier.readBit k r)) then
        PreparationSemantics.applyMatrix (ctEval (PreparationNative.letters rotations p))
          p.target f r (fun _ => false)
      else f r (fun _ => false) :=
  PreparationSemantics.emitPlacement_clean rotations p hi hp f r

example (w : ℕ) :
    (SeedConversion.convert w).length ≤ 124*w^2+51*w+12 ∧
      SeedConversion.workspace w ≤ 20*w^2+10*w+2 :=
  SeedConversion.conversion_ledger w

example (S : MiddleWindowSynthesizer) (rotations : PreparationNative.RotationWords)
    (b n L p : ℕ) (x y : ℚ) :
    let q := (NativeWord.emit S rotations b n L p x y).filterMap NativeWord.Gate.query
    q.count .xorForward+q.count .xorInverse+4 = 4*2^b :=
  NativeWord.emit_queries S rotations b n L p x y

example (S : ScalarPhaseSynthesizer) (r : PreparationNative.RotationWords)
    (b n L p units : ℕ) (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (r q rev).length ≤ units) :
    let w := seedWidth n L
    let clock := ((ClockNative.segments S b p).map (fun a => a.word.length)).sum
    2*(NativeWord.emit (transportSynth S) r b n L p x y).length ≤
      w*(w+1)*(2*w+max 1 units)+10+
        2*(clock+NativeWord.reflectionBudget w L units*(2^b-1)) :=
  NativeWord.emit_length S r b n L p units x y hs hr

example (b w L : ℕ) :
    ((ClockNative.clockCodes b).length : ℝ) * tolerance (ClockNative.precision b) +
      (NativeWord.rotationBudget b w L : ℝ) * (3*tolerance (NativeWord.precision b w L)) ≤ 1/24 :=
  NativeWord.precision_budget b w L

example :
    ∃ C : ℕ, ∀ p depth, C*(p+1)^4 ≤ depth →
      (∀ q rev, 0 ≤ q → q ≤ 1 →
        ‖RotationNative.matrix q rev-ctEval (PaidRotation.toRotationWords p depth q rev)‖ ≤
          3*(1/(2 : ℝ)^p)) ∧
      ∀ (S : ScalarPhaseSynthesizer) b n L (x y : ℚ), |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        let w := seedWidth n L
        let clock := ((ClockNative.segments S b p).map (fun a => a.word.length)).sum
        let units := 2*depth+12
        let word := PaidNativeWord.emit S b n L p depth x y
        let q := word.filterMap NativeWord.Gate.query
        q.length = 4*(2^b-1) ∧
        NativeWord.basicGateCount word + q.length = word.length ∧
        2*word.length ≤ w*(w+1)*(2*w+max 1 units)+10+
          2*(clock+NativeWord.reflectionBudget w L units*(2^b-1)) :=
  PaidNativeWord.paid_circuit_counts

example :
    ∃ (S : ScalarPhaseSynthesizer) (K C : ℕ),
      ∀ b n L (x y : ℚ), 0 < n → |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        let w := seedWidth n L
        let p := NativeWord.precision b w L
        let d := C*(p+1)^4
        let U := 2*d+12
        let word := PaidNativeWord.emit S b n L p d x y
        (∀ g ∈ word, NativeWord.Gate.fixedClock g) ∧
        (word.filterMap NativeWord.Gate.query).length = 4*(2^b-1) ∧
        NativeWord.basicGateCount word+4*(2^b-1) = word.length ∧
        2*word.length ≤ w*(w+1)*(2*w+max 1 U)+10+
          b*(b+3)*(22+K*(2*(p+1))^4)+2*NativeWord.reflectionBudget w L U*(2^b-1) ∧
        NativeWord.spaceBudget b w L ≤ b+20*w^2+12*w+11 :=
  PaidNativeWord.uniform_paid_detector

example {n L : ℕ} (S : ScalarPhaseSynthesizer) (depth : ℕ)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) (x y : ℚ) (τ : ℝ) (ht : 0 < τ) :
    let b := phaseBits τ ht
    let w := seedWidth n L
    let circuit := PaidNativeWord.emit S b n L (NativeWord.precision b w L) depth x y
    let f : WordExecution.State b w L := WordExecution.run (paddedTransport defect) circuit
    WordExecution.observed S depth defect x y τ ht =
      if rejectsPublicly (((x : ℝ) : ℂ)+((y : ℝ) : ℂ)*Complex.I) τ then 0
      else ∑ r, if PhysicalDetector.event (S := Unit) b τ
        ((ClockNative.register b).symm (fun i => WordExecution.read r i.val),0,()) then
        Complex.normSq (f r) else 0 := rfl

#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedModes.modeFrame
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedModes.mode_energy
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.IdealDetector.projected_chance
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ExecutionTape.full_tape_detector
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.XorNative.compile_execute
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockNative.localize_apply
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockNative.uniform_clock_synthesis
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ExecutionTape.full_rational_tape_detector
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationNative.selector_native_length
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationNative.uniform_rotation_words
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationSemantics.controlled_error
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputStart.start_eq
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputReflection.onInput_eq
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.NativeWord.emit_length
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InputReflection.packedSeed_conversion
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidNativeWord.paid_circuit_counts
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PaidNativeWord.uniform_paid_detector
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.WordExecution.observed
