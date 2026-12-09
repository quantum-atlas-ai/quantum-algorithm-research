module

public import QuantumAlgorithmResearchTests.QlsParallelDepthUniform
public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseTicket
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointLower
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointPoint
public import QuantumAlgorithmResearch.QlsParallelDepth.BellWord
public import QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord
meta import QuantumAlgorithmResearch.QlsParallelDepth.CoarseBatch
meta import QuantumAlgorithmResearch.QlsParallelDepth.CoarseTicket
meta import QuantumAlgorithmResearch.QlsParallelDepth.ThresholdWord

/-!
oq_verifies: qls-high-precision-parallel-depth

Use the rounded coarse batch, scheduled refinement, fixed-gate guard
and charged hard-family readout through one strict consumer.
-/

@[expose] public section

open Matrix
open QuantumAlgorithmResearch.QlsParallelDepth
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped ComplexOrder Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthPhysical

open ChargedOracle EndpointOracle EndpointLower

local instance {p w s : ℕ} {A K : Type} [DecidableEq A] [DecidableEq K] :
    DecidableEq (Fin p → Tape A K w s) := Fintype.decidablePiFintype

local instance {p s : ℕ} {A W : Type} [DecidableEq A] [DecidableEq W] :
    DecidableEq (Original p s A W) :=
  inferInstanceAs (DecidableEq ((Fin p → A × BitVec s) × W))

/-- The batched rounded upper bound is uniform over input data. The
lower bound uses the same precision target and only the external
permutation-chain endpoint estimate at the original parallel width. -/
theorem uniformConsumer {aw slots ticks vw : ℕ}
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (bits J₀ coarseBits batchWidth budget : ℕ)
    (hB : 0 < budget)
    (hCoarse : (1 / 4 : ℝ) ^ J₀ + ((2 : ℝ) ^ coarseBits)⁻¹ ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    let ε := (1 / 2 : ℝ) ^ bits
    let m := SparseRefinement.registerBits aw slots ticks
    let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
    let u₀ := FilterParameters.rate h J₀
    let J := bits + 4
    let u := FilterParameters.rate h J
    let coarseTape := CoarseTicket.selectTape batchWidth budget m u₀ J₀
    let count := 12 * budget * budget
    let r := SegmentProgram.laneCount (u₀ * m) (u₀ * J₀)
    (coarseTape.length = (CoarseBatch.widths batchWidth count).length * (u₀ * m) ∧
      CoarseTicket.paidSlots coarseTape = count * (u₀ * m) * r ∧
      (∀ layer ∈ coarseTape, (layer.map Prod.fst).Nodup ∧
        layer.length * r ≤ CoarseBatch.capacity batchWidth * r)) ∧
    (∀ w step, reflectionLegal ((ThresholdWord.selectGuard w step).map FixedGates.denote) ∧
      (ThresholdWord.selectGuard w step).length ≤ 34 * w + 2 ∧
      QueryCount (reflectionCompile ((ThresholdWord.selectGuard w step).map FixedGates.denote)) = 0) ∧
    (∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D →
      ‖SparsePointWalk.decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw),
        γ * ‖v‖ ≤ ‖(SparsePointWalk.decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, SparsePointWalk.decodedMatrix D *ᵥ x = A x) →
      let ρ := CoarseBatch.output batchWidth budget (CoarseTicket.trial γ J₀ coarseBits D b)
        (WithLp.toLp 2 (Pi.single b 1))
      let C := SparseTicket.successBlock D b h u J (CoarseTicket.ticketWidth u J (bits + 8))
      let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
      let p := Postselection.successMass C ρ
      word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε) ∧
    (∀ {q familyBits addressBits p : ℕ} {W : Type} [Fintype W] [DecidableEq W]
      (_hq : 0 < q) (_hbits : 0 < familyBits) (ℓ B : ℝ),
      (q : ℝ) ≤ (2 : ℝ) ^ familyBits * ℓ / 16 →
      ChiaEndpointBound q addressBits p B →
      0 ≤ (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε →
      B < (2 / 3 : ℝ) * ((1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε) →
      ∀ (c : Circuit (Original p (EndpointReduction.answerWidth (q + 2 ^ familyBits) addressBits familyBits)
        (Request (q + 2 ^ familyBits) addressBits) (SolverWork q familyBits addressBits W)))
        (ψ : QState (Original p (EndpointReduction.answerWidth (q + 2 ^ familyBits) addressBits familyBits)
          (Request (q + 2 ^ familyBits) addressBits) (SolverWork q familyBits addressBits W))),
        Normalized ψ → IsUnitaryCircuit c →
        (∀ π : Fin q → Equiv.Perm (BitVec addressBits),
          let out := solverOutput π c ψ
          (2 / 3 : ℝ) ≤ (goodBranch out).trace.re ∧
            (conditional out - EndpointReadout.idealDensity (EndpointHistory.extend π) 0
              (1 - ((2 : ℝ) ^ familyBits)⁻¹)).traceNorm / 2 ≤ ε) →
        (∀ π : Fin q → Equiv.Perm (BitVec addressBits),
          let D := EndpointPoint.access (T := q + 2 ^ familyBits) π familyBits
          let A := SparsePointWalk.decodedMatrix D
          Function.Injective D.encode ∧ (∀ c, D.threshold 0 c = 0) ∧
            (∀ i j, A i j ≠ 0 → D.matched i j = true) ∧ Aᴴ = A ∧ ‖A‖ ≤ 1 ∧
            (∀ v : EuclideanSpace ℂ (Index (q + 2 ^ familyBits) addressBits),
              ((2 : ℝ) ^ familyBits)⁻¹ / 2 * ‖v‖ ≤ ‖A.toEuclideanLin v‖)) ∧
        (q - 1) / 2 < 2 * QueryCount c) := by
  dsimp only
  refine ⟨CoarseTicket.selectTape_resources _ _ _ _ _, ThresholdWord.selectGuard_resources, ?_, ?_⟩
  · intro D b A he h0 hcover hherm hupper hlower hA
    let α := MaskedFrame.scale slots
    let h := α * γ / (2 * Real.pi)
    let J := bits + 4
    let u := FilterParameters.rate h J
    let ε := (1 / 2 : ℝ) ^ bits
    have hα : 0 < α := by unfold α MaskedFrame.scale; positivity
    have hα1 : α ≤ 1 := by
      have hp : (1 : ℝ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
      change (4 * (2 : ℝ) ^ slots)⁻¹ ≤ 1
      exact (inv_le_one₀ (by positivity)).2 (by linarith)
    have hh : 0 < h := by dsimp only [h]; positivity
    have hh1 : h ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
      linarith [mul_le_mul_of_nonneg_left hγ1 hα.le, Real.two_le_pi]
    have hu : 0 < u := (FilterParameters.rate_support h hh J).1
    obtain ⟨hPos, hTrace, hOverlap⟩ :=
      CoarseTicket.uniform_batch γ hγ0 hγ1 J₀ coarseBits batchWidth budget hB hCoarse hBudget
        D b A he h0 hcover hherm hupper hlower hA
    obtain ⟨hC, herr⟩ := SparseTicket.success_block_bound D b he h0 hcover hherm
      h u J (CoarseTicket.ticketWidth u J (bits + 8)) hh hh1 hu
    rw [CoarseTicket.supportCount_card] at herr
    have hr : ((2 : ℝ) ^ (bits + 8))⁻¹ = ε / 256 := by
      dsimp only [ε]
      rw [pow_add, mul_inv, ← inv_pow]
      norm_num [div_eq_mul_inv]
    exact QuantumAlgorithmResearchTests.QlsParallelDepthUniform.uniformPointConsumer γ hγ0 hγ1 bits
      D b A _ _ he h0 hcover hherm hupper hlower hA hC
      (herr.trans ((CoarseTicket.rounding_bound u J (bits + 8)).trans_eq hr)) hPos hTrace hOverlap
  · intro q familyBits addressBits p W _ _ hq hbits ℓ B htime hsource hpositive hstrict c ψ hψ hc hsolve
    exact ⟨fun π => EndpointPoint.hard_family_promises π familyBits,
      EndpointLower.matrix_depth_lower hq hbits ℓ _ B htime hsource hpositive hstrict c ψ hψ hc hsolve⟩

#guard CoarseBatch.widths 5 12 == [5, 5, 2]
#guard CoarseTicket.paidSlots (CoarseTicket.selectTape 5 1 2 3 4) == 144
#guard (ThresholdWord.selectGuard 3 8).isEmpty

#print axioms ChargedOracle.Tape
#print axioms ChargedOracle.load
#print axioms ChargedOracle.query
#print axioms ChargedOracle.copy
#print axioms ChargedOracle.lanes
#print axioms ChargedOracle.oracle
#print axioms ChargedOracle.oracle_entry
#print axioms ChargedOracle.word
#print axioms ChargedOracle.word_resources
#print axioms ChargedOracle.clean
#print axioms ChargedOracle.direct
#print axioms ChargedOracle.clean_basis
#print axioms ChargedOracle.clean_coherent
#print axioms ChargedOracle.Original
#print axioms ChargedOracle.Extended
#print axioms ChargedOracle.cleanEmbedding
#print axioms ChargedOracle.includeState
#print axioms ChargedOracle.includeState_sum
#print axioms ChargedOracle.directOracle
#print axioms ChargedOracle.oracles_unitary
#print axioms ChargedOracle.compile
#print axioms ChargedOracle.compile_resources
#print axioms ChargedOracle.compile_correct
#print axioms ChargedOracle.includeState_clean
#print axioms ChargedOracle.includeState_outside
#print axioms ChargedOracle.includeState_normalized
#print axioms CoarseBatch.capacity
#print axioms CoarseBatch.widths
#print axioms CoarseBatch.widths_exact
#print axioms CoarseBatch.wave
#print axioms CoarseBatch.wave_disjoint
#print axioms CoarseBatch.executed
#print axioms CoarseBatch.executed_resources
#print axioms CoarseBatch.failure
#print axioms CoarseBatch.failure_eq
#print axioms CoarseBatch.output
#print axioms CoarseBatch.output_eq
#print axioms CoarseTicket.supportCount
#print axioms CoarseTicket.supportCount_card
#print axioms CoarseTicket.ticketWidth
#print axioms CoarseTicket.rounding_bound
#print axioms CoarseTicket.trial
#print axioms CoarseTicket.uniform_batch
#print axioms CoarseTicket.selectTape
#print axioms CoarseTicket.paidSlots
#print axioms CoarseTicket.selectTape_resources
#print axioms CoarseTicket.budgetedWidth
#print axioms CoarseTicket.selectTape_within_budget
#print axioms EndpointPromise.shift_gram
#print axioms EndpointPromise.shift_norm
#print axioms EndpointPromise.dilation_norm
#print axioms EndpointPromise.hard_norm
#print axioms EndpointPromise.inverse_norm
#print axioms EndpointPromise.singular_lower
#print axioms EndpointSparse.successor_relation
#print axioms EndpointOracle.Index
#print axioms EndpointOracle.Key
#print axioms EndpointOracle.Entry
#print axioms EndpointOracle.entryValue
#print axioms EndpointOracle.entryNumerator
#print axioms EndpointOracle.entryCode
#print axioms EndpointOracle.entryCode_correct
#print axioms EndpointOracle.permutations
#print axioms EndpointOracle.paired
#print axioms EndpointOracle.PositionPlan
#print axioms EndpointOracle.positionPlan
#print axioms EndpointOracle.key
#print axioms EndpointOracle.reconstruct
#print axioms EndpointOracle.position_correct
#print axioms EndpointOracle.entryAt
#print axioms EndpointOracle.entry_correct
#print axioms EndpointOracle.Request
#print axioms EndpointOracle.requestPlan
#print axioms EndpointOracle.answer
#print axioms EndpointOracle.answer_correct
#print axioms EndpointReduction.requestFintype
#print axioms EndpointReduction.answerWidth
#print axioms EndpointReduction.addressNat
#print axioms EndpointReduction.addressCode
#print axioms EndpointReduction.addressCode_exact
#print axioms EndpointReduction.valueCode
#print axioms EndpointReduction.valueCode_exact
#print axioms EndpointReduction.initial
#print axioms EndpointReduction.compile
#print axioms EndpointReduction.sparseOracle
#print axioms EndpointReduction.reduction
#print axioms EndpointReduction.dyadic_promise
#print axioms EndpointLower.decode
#print axioms EndpointLower.hit
#print axioms EndpointLower.goodBranch
#print axioms EndpointLower.hit_goodBranch
#print axioms EndpointLower.hit_include
#print axioms EndpointLower.average
#print axioms EndpointLower.average_lower
#print axioms EndpointLower.ChiaEndpointBound
#print axioms EndpointLower.conditional
#print axioms EndpointLower.hit_from_accuracy
#print axioms EndpointLower.SolverWork
#print axioms EndpointLower.solverOutput
#print axioms EndpointLower.matrix_depth_lower
#print axioms EndpointPoint.address_injective
#print axioms EndpointPoint.threshold
#print axioms EndpointPoint.access
#print axioms EndpointPoint.decoded_exact
#print axioms EndpointPoint.matched_support
#print axioms EndpointPoint.zero_threshold
#print axioms EndpointPoint.hard_family_promises
#print axioms BellWord.pairWord
#print axioms BellWord.pair_correct
#print axioms BellWord.pair
#print axioms BellWord.product_amplitude
#print axioms BellWord.normalized_product
#print axioms BellWord.resources
#print axioms FixedGates.Gate
#print axioms FixedGates.denote
#print axioms FixedGates.inverse
#print axioms FixedGates.adjoint
#print axioms FixedGates.toffoli
#print axioms FixedGates.toffoli_denote
#print axioms FixedGates.borrow
#print axioms FixedGates.borrowWord
#print axioms FixedGates.borrow_correct
#print axioms FixedGates.adjoint_denote
#print axioms FixedGates.run
#print axioms FixedGates.run_append
#print axioms FixedGates.run_adjoint
#print axioms ThresholdWord.Wires
#print axioms ThresholdWord.input
#print axioms ThresholdWord.carry
#print axioms ThresholdWord.flag
#print axioms ThresholdWord.forward
#print axioms ThresholdWord.word
#print axioms ThresholdWord.lowLT
#print axioms ThresholdWord.borrow_step
#print axioms ThresholdWord.basis
#print axioms ThresholdWord.forward_correct
#print axioms ThresholdWord.word_correct
#print axioms ThresholdWord.word_resources
#print axioms ThresholdWord.selectGuard
#print axioms ThresholdWord.selectGuard_correct
#print axioms ThresholdWord.selectGuard_resources
#print axioms SparseCoarse.uniform_coarse_block
#print axioms SparseRefinement.workspaceSize
#print axioms SparseRefinement.workspaceSize_card
#print axioms uniformConsumer

end QuantumAlgorithmResearchTests.QlsParallelDepthPhysical
