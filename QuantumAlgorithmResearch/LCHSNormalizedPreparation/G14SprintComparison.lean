module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintComparisonFrames
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflectionLayout

/-! # Measured comparison with a same-input three-term LCU implementation

The padded PREPARE/SELECT realization can be used by both normalized-target algorithms.
There is one canonical compiled recipe, one oracle pair, and one measured cache controller.
This makes the resource comparison exact for that recipe without a claim of optimality
over other LCU implementations. The finite-shot accuracy and success floor remain premises
until the physical synthesis and round-window analyses supply them.
-/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix G14SprintSetup G14SprintReplay
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- One rate-dependent record selects a complete expanded, cacheable physical word. -/
@[expose] def commonLCUWords {q bits : ℕ} (prepare source mark : Word q)
    (rounds : CoinRecord bits → ℕ) :
    CoinRecord bits → Word q :=
  fun j => amplifiedPhysicalWord prepare source mark (rounds j)

/-- Each selected recipe serializes exactly the physical letters that will execute. -/
@[expose] def commonLCUFrames {q bits : ℕ} (prepare source mark : Word q)
    (rounds : CoinRecord bits → ℕ) :
    CoinRecord bits → List Bool :=
  fun j => amplifiedFrameBits (commonLCUWords prepare source mark rounds j)

/-- A successful raw compilation obtains valid cache frames for all round counts.
Each charged forward or inverse access uses the same supplied completion. -/
theorem rawAmplifiedLCU_frames (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out)
    (source mark : Word out.wires)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op)
    (hsF : quantumCharge .forward source = 0) (hsB : quantumCharge .adjoint source = 0)
    (hmF : quantumCharge .forward mark = 0) (hmB : quantumCharge .adjoint mark = 0) {bits : ℕ}
    (rounds : CoinRecord bits → ℕ) :
    ∃ prepare,
      dispatchSharedAttempt out.wires (nativeWordBits out.forward) = some prepare ∧
      ∀ j, let word := commonLCUWords prepare source mark rounds j
        decodeAmplifiedFrame out.wires (commonLCUFrames prepare source mark rounds j) = some word ∧
        (∀ op ∈ word, opcodeLegal op) ∧
        quantumCharge .forward word = rounds j + 1 ∧ quantumCharge .adjoint word = rounds j ∧
        quantumCharge .native word =
          (2 * rounds j + 1) * out.forward.length +
            rounds j * (quantumCharge .native source + quantumCharge .native mark) := by
  obtain ⟨prepare, hdecode, hp, _, hF, hB, hN⟩ := g14BoundedRawMeasuredDispatch raw depth out h
  refine ⟨prepare, hdecode, fun j => ⟨?_, ?_, ?_⟩⟩
  · exact amplifiedFrame_dispatch prepare source mark hp hs hm (rounds j)
  · exact amplifiedPhysicalWord_legal prepare source mark hp hs hm (rounds j)
  · simpa only [commonLCUWords, hN] using
      singlePreparation_amplified_charges prepare source mark hF hB hsF hsB hmF hmB (rounds j)

/-- One successful raw setup fixes the actual source and success reflections for every trial.
Each selected word is the literal result of the checked raw compiler, and its full frame
decodes for the common measured controller with the same paid oracle and native gate slots. -/
theorem checkedRawLCU_frames (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out) {bits : ℕ}
    (rounds : CoinRecord bits → ℕ) :
    ∃ words : CoinRecord bits → Word (reflectionWidth out.wires),
      ∀ j, emitCheckedRawShot raw depth (rounds j) = some ⟨_, words j⟩ ∧
        (∀ op ∈ words j, opcodeLegal op) ∧
        decodeAmplifiedFrame (reflectionWidth out.wires) (amplifiedFrameBits (words j)) =
          some (words j) ∧
        quantumCharge .forward (words j) = rounds j + 1 ∧
        quantumCharge .adjoint (words j) = rounds j ∧
        quantumCharge .native (words j) = out.forward.length +
          rounds j * (42 + out.forward.length + (sourceReflectionCodes out.wires).length +
            out.forward.length) := by
  choose words he hl hf hb hn using fun j : CoinRecord bits =>
    emitCheckedRawShot_success raw depth out h (rounds j)
  exact ⟨words, fun j => ⟨he j, hl j, decodeAmplifiedFrame_roundtrip (words j) (hl j),
    hf j, hb j, hn j⟩⟩

/-- The first visit pays exactly the install and scan of the expanded measured frame. -/
theorem commonLCU_cold {q bits : ℕ} (prepare source mark : Word q)
    (rounds : CoinRecord bits → ℕ) (j : CoinRecord bits)
    (hp : ∀ op ∈ prepare, opcodeLegal op)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op) :
    let w := commonLCUWords prepare source mark rounds j
    let f := commonLCUFrames prepare source mark rounds j
    dispatch (decodeAmplifiedFrame q) f none =
      some ⟨f, f.length * (2 * f.length + 5) + 3, 0, 2 * f.length + 2, w⟩ :=
  dispatch_cold _ _ _ (amplifiedFrame_dispatch prepare source mark hp hs hm (rounds j))

/-- The common program uses the same already-installed frame on subsequent visits. -/
theorem commonLCU_warm {q bits : ℕ} (prepare source mark : Word q)
    (rounds : CoinRecord bits → ℕ) (j : CoinRecord bits)
    (hp : ∀ op ∈ prepare, opcodeLegal op)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op) :
    let w := commonLCUWords prepare source mark rounds j
    let f := commonLCUFrames prepare source mark rounds j
    dispatch (decodeAmplifiedFrame q) f (some f) =
      some ⟨f, 0, (compareFrames f f).2, 2 * f.length + 2, w⟩ :=
  dispatch_warm _ _ _ (amplifiedFrame_dispatch prepare source mark hp hs hm (rounds j))

/-- Every consistent cache occupies at most the charged byte image of all sampled words.
This bounds resident frame data, independently of the implementation's working storage. -/
theorem commonLCU_resident_bound {q bits : ℕ} (words : CoinRecord bits → Word q)
    (resident : Residents bits)
    (h : ConsistentResidents (fun j => amplifiedFrameBits (words j)) resident) :
    residentBits resident ≤ ∑ j,
      (2 * (words j).length.size + 1 + (4 * (2 * (q + 6).size + 1)) * (words j).length) :=
  (residentBits_le _ _ h).trans (Finset.sum_le_sum fun j _ => amplifiedFrameBits_bound (words j))

/-- A common attenuation changes neither the normalized target nor the chosen controller.
The very same successful flagged run meets both trace-norm requirements at the same cap,
provided the averaged finite-word error and ideal success floor hold. -/
theorem commonLCU_matched_output {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {q bits : ℕ} (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hlegal : ∀ j, ∀ op ∈ words j, opcodeLegal op)
    (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (F K : Matrix I I ℂ) (scale : ℝ) (hscale : 0 < scale) (hK : K = (scale : ℂ) • F)
    (i₀ : I) (ideal : Matrix I I ℂ) (pIdeal ε : ℝ) (ζ : ℚ)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hρ : Matrix.traceNorm (staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) = 1)
    (hfloor : (1 / 8 : ℝ) ≤ pIdeal) (htrace : Matrix.trace ideal = (pIdeal : ℂ))
    (hIdeal : Matrix.traceNorm
      (ideal - (pIdeal : ℂ) • staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) ≤ pIdeal * (ε / 2))
    (hword : Matrix.traceNorm
      (shotOperator layout flag U words - ideal) ≤ ε / 128) :
    let out := cachedRun layout flag U (decodeAmplifiedFrame q)
      (fun j => amplifiedFrameBits (words j)) (16 * rationalFailurePrecision ζ) (fun _ => none)
    let density := conditionedDensity out.success out.accepted
    1 - (ζ : ℝ) ≤ out.success ∧ density.PosSemidef ∧ Matrix.trace density = 1 ∧
      Matrix.traceNorm (density - staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) ≤ ε ∧
      Matrix.traceNorm (density - staticLchsOutputDensity (K *ᵥ (U *ᵥ Ket i₀))) ≤ ε := by
  have hdecode (j : CoinRecord bits) :=
    decodeAmplifiedFrame_roundtrip (words j) (hlegal j)
  obtain ⟨hS, hP, hT, hF⟩ := cachedRun_from_ideal layout flag U (decodeAmplifiedFrame q)
    (fun j => amplifiedFrameBits (words j)) words
    hdecode hU hlegal ideal (staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀))) pIdeal ε ζ
    hζ₀ hζ₁ hε₀ hε₁ hρ hfloor htrace hIdeal hword
  have hs : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have htarget : staticLchsOutputDensity (K *ᵥ (U *ᵥ Ket i₀)) =
      staticLchsOutputDensity (F *ᵥ (U *ᵥ Ket i₀)) := by
    rw [hK, Matrix.smul_mulVec]
    exact static_lchs_output_density_smul _ _ hs
  exact ⟨hS, hP, hT, hF, htarget.symm ▸ hF⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
