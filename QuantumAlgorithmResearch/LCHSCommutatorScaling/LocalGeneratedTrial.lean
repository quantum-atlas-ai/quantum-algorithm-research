import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalGeneratedRuns
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalMeasurement
import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedTrial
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
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! The actual physical local run is measured on its two label wires.
Its Born law and coherent data output agree with the original generated word,
while its receipt reads the actual local word's input calls and fixed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator

/-- G44: the generated finite local word supplies the actual Born trial and
its local receipts, without any added normalization or success premise. -/
theorem rational_local_generated_trial :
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
                  (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ (ε : ℝ))) := by
  intro n p q B a ω t ε i₀ s hPQ hB ha haω hε hε1 hs
  let P := regPauliString n p
  let Q := regPauliString n q
  let y := rationalLocalGeneratedRun n p q B a ω t ε i₀
  let oldY := rationalGeneratedRun P Q B a ω t ε i₀
  let S := Finset.univ.filter (fun x : Option (Fin 2) × Reg n => x.1 = none)
  let M : ℕ := 2 ^ s
  obtain ⟨hP, hQ, hPP, hQQ, hruns⟩ := rational_local_generated_runs n p q B a ω t ε i₀ hB
  have hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r) := fun r => (hruns r).2.2.2.2
  have hrun (r : ℕ) : y r = localPhysicalEmbed n (oldY r) := (hruns r).2.2.2.1
  have hread (r : ℕ) : localPhysicalReadData n (y r) = fun i => oldY r (none, i) := by
    rw [hrun, localPhysicalReadData_embed]
  have hmass (r : ℕ) (o : Bool) :
      ProjectiveBranchMass (Projector (localPhysicalSuccessSet n)) o (y r) =
        ProjectiveBranchMass (Projector S) o (oldY r) := by
    rw [hrun]
    exact (local_physical_padding_and_label_output n (oldY r)).2.2.2.2.2.1 o
  have hconditional (r : ℕ) :
      ProjectiveConditionalState (Projector (localPhysicalSuccessSet n)) true (y r) =
        (ConditionalState (localPhysicalReadData n (y r))).map (fun φ =>
          localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)) := by
    rw [hread, hrun]
    exact (local_physical_padding_and_label_output n (oldY r)).2.2.2.2.2.2.1
  obtain ⟨hyold, hfail, hsupport⟩ := rational_generated_trial_output_and_receipts
    (Reg n) P Q B a ω t ε i₀ s hP hQ hPP hQQ hPQ hB ha haω hε hε1 hs
  let raw := rationalBornTrialLaw s y hy (localPhysicalSuccessSet n)
  let oldRaw := rationalBornTrialLaw s oldY hyold S
  have hraw : raw = oldRaw := by
    ext z
    rcases z with ⟨⟨bits, o⟩, k⟩
    change rationalBornTrialLaw s y hy (localPhysicalSuccessSet n) ((bits, o), k) =
      rationalBornTrialLaw s oldY hyold S ((bits, o), k)
    rw [(rational_born_trial_actual_law (LocalPhysicalRegister n) s y hy
      (localPhysicalSuccessSet n)).1,
      (rational_born_trial_actual_law (Option (Fin 2) × Reg n) s oldY hyold S).1,
      hmass]
  let receipt := fun z : (Reg (s + 1) × Bool) × ℕ =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
    (if z.1.2 then ConditionalState (localPhysicalReadData n (y r)) else none,
      (![z.2, 0, adjointQueryCount word, adjointGateCount word] : RationalResourceLedger))
  let oldReceipt := fun z : (Reg (s + 1) × Bool) × ℕ =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalGeneratedWord (Reg n) a ω t ε i₀ r
    (if z.1.2 then ConditionalState (fun i => oldY r (none, i)) else none,
      (![z.2, preparedDataQueries word, preparedInputQueries word,
        preparedFixedGates word] : RationalResourceLedger))
  have houtput (z : (Reg (s + 1) × Bool) × ℕ) : (receipt z).1 = (oldReceipt z).1 := by
    simp only [receipt, oldReceipt, hread]
  change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (oldRaw.map oldReceipt) (fun x => x.1 = none) ≤ _ at hfail
  refine ⟨hy, hconditional, ?_, ?_⟩
  · change Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (raw.map receipt) (fun x => x.1 = none) ≤ _
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map, hraw]
    simpa only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map, houtput] using hfail
  · intro x hx
    change x ∈ (raw.map receipt).support at hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hzold : z ∈ oldRaw.support := by rwa [hraw] at hz
    have hsold : oldReceipt z ∈ (oldRaw.map oldReceipt).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hzold, rfl⟩
    obtain ⟨hbits, _, _, _, hout⟩ := hsupport (oldReceipt z) hsold
    let r := (rationalWindowRound s z.1.1).val
    have hr : r < M := (rationalWindowRound s z.1.1).isLt
    have hqueries : adjointQueryCount (rationalLocalGeneratedWord n p q a ω t ε i₀ r) =
        2 * r + 1 := (hruns r).2.1
    have hgates : adjointGateCount (rationalLocalGeneratedWord n p q a ω t ε i₀ r) ≤
        r * (38 * n + 83) + 2 * n + 5 := (hruns r).2.2.1
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · exact hbits
    · change adjointQueryCount (rationalLocalGeneratedWord n p q a ω t ε i₀ r) ≤ 2 * M - 1
      rw [hqueries]
      omega
    · change adjointGateCount (rationalLocalGeneratedWord n p q a ω t ε i₀ r) ≤
        M * (38 * n + 83)
      apply hgates.trans
      have hm := Nat.mul_le_mul_right (38 * n + 83) (Nat.succ_le_of_lt hr)
      nlinarith only [hm]
    · intro φ hφ
      exact hout φ ((houtput z).symm.trans hφ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
