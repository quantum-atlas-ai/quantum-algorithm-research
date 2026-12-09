module

public import QuantumAlgorithmResearch.QlsParallelDepth.SegmentProgram
public import QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum
import Mathlib.Tactic.NormNum

/-!
oq_verifies: qls-high-precision-parallel-depth

Strict consumers of the sinc mass, masked walk and scheduled postselection.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.QlsParallelDepth

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthScheduled

/-- The actual squared-sinc series sums to one at fractional width `h`. -/
theorem sincMassConsumer (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    HasSum (fun k : ℤ => h * Real.sinc (Real.pi * (k : ℝ) * h) ^ 2) 1 := by
  have hfun : (fun k : ℤ => h * Real.sinc (Real.pi * (k : ℝ) * h) ^ 2) =
      FourierMass.boxWeight h := funext (fun k => (FourierMass.boxWeight_eq_sinc h hh hh1 k).symm)
  rw [hfun]
  exact FourierMass.boxWeight_hasSum h hh hh1

/-- Three forward walk calls use two layers and one Bell bridge on two lanes. -/
theorem twoLaneConsumer {I : Type} [Fintype I] [DecidableEq I] (V : Matrix I I ℂ) :
    SegmentProgram.branchBlock V 2 2 3 = ((Fintype.card I : ℂ)⁻¹) • (V * (V * V)) ∧
      (SegmentProgram.selectLayers 2 2).length = 2 ∧
      SegmentProgram.querySlots (SegmentProgram.selectLayers 2 2) = 4 := by
  refine ⟨?_, ?_⟩
  · norm_num [SegmentProgram.branchBlock, SegmentProgram.selectLayers, SegmentProgram.runLane,
      SegmentProgram.laneCount, SegmentProgram.closeActive, List.ofFn_succ, normalized_bellClose]
  · exact SegmentProgram.selectLayers_counts 2 2

/-- The same scheduled word determines the PREP weights, the measured success
matrix, and the physical SELECT call slots used in the output contract. -/
theorem scheduledConsumer {I : Type} [Fintype I] [DecidableEq I]
    (V T ρ σ : Matrix I I ℂ) (h : ℝ) (u m J : ℕ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 < u) {ε mass overlap : ℝ}
    (hc : ‖SegmentProgram.selectSuccess V h u m J‖ ≤ 1) (ht : ‖T‖ ≤ 1)
    (hr : ρ.traceNorm = 1) (hs : σ.traceNorm = 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (he : ‖SegmentProgram.selectSuccess V h u m J - T‖ ≤ ε / 128)
    (hmass : 1 / 2 ≤ mass) (hov : 1 / 2 ≤ overlap)
    (htm : (T * ρ * Tᴴ).trace.re = mass ^ 2 * overlap)
    (hto : T * ρ * Tᴴ = ((T * ρ * Tᴴ).trace.re : ℂ) • σ) :
    let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
    let C := SegmentProgram.selectSuccess V h u m J
    let p := (C * ρ * Cᴴ).trace.re
    (∑ k ∈ Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ),
      SegmentProgram.branchWeight h u m J k) ≤ 1 ∧
      word.length = u * m ∧ SegmentProgram.querySlots word = u * m *
        SegmentProgram.laneCount (u * m) (u * J) ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
      (((p : ℂ)⁻¹ • (C * ρ * Cᴴ)) - σ).traceNorm / 2 ≤ ε := by
  exact ⟨sub_nonneg.mp (SegmentProgram.branchWeights_normalized h hh hh1 u m J hu).2.1,
    SegmentProgram.select_postselection V T ρ σ h u m J he0 he1 hc ht hr hs he hmass hov htm hto⟩

/-- The solution line in the first sector is the kernel visible to a first-sector input. -/
theorem kernelConsumer {I : Type} [DecidableEq I] (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (x : I → ℂ) :
    WalkSpectrum.carrier A b (x, 0) = 0 ↔ x = A x b • A.symm (Pi.single b 1) := by
  simp [WalkSpectrum.carrier_kernel_iff]

/-- The actual rank-one target and positive coarse state determine the
postselection mass; the query count is read from the SELECT word. -/
theorem scheduledRankOneConsumer {I : Type} [Fintype I] [DecidableEq I]
    (V ρ : Matrix I I ℂ) (x : I → ℂ) (h : ℝ) (u m J : ℕ) (hu : 0 < u) (hm : 0 < m)
    {ε mass : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hc : ‖SegmentProgram.selectSuccess V h u m J‖ ≤ 1)
    (ht : ‖(mass : ℂ) • Postselection.solutionProjector x‖ ≤ 1)
    (hr : ρ.PosSemidef) (hr1 : ρ.traceNorm = 1) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (he : ‖SegmentProgram.selectSuccess V h u m J - (mass : ℂ) •
      Postselection.solutionProjector x‖ ≤ ε / 128)
    (hmass : 1 / 2 ≤ mass) (hov : 1 / 2 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re) :
    let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
    let C := SegmentProgram.selectSuccess V h u m J
    let p := (C * ρ * Cᴴ).trace.re
    SegmentProgram.querySlots word ≤ u * J + u * m ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
      (((p : ℂ)⁻¹ • (C * ρ * Cᴴ)) - Matrix.vecMulVec x (star x)).traceNorm / 2 ≤ ε :=
  ⟨(SegmentProgram.selectLayers_budget (u * m) (u * J) (Nat.mul_pos hu hm)).2,
    Postselection.rankOne_filter_postselection _ ρ x he0 he1 hc ht hr hr1 hx he hmass hov⟩

#print axioms WalkSpectrum.carrier_nonzero_eigen_gap
#print axioms SegmentProgram.selectLayers_budget
#print axioms Postselection.solutionProjector
#print axioms Postselection.solutionOverlap
#print axioms Postselection.ideal_successOutput
#print axioms Postselection.solutionProjector_trace
#print axioms Postselection.rankOne_filter_postselection
#print axioms scheduledRankOneConsumer
#print axioms FourierMass.box
#print axioms FourierMass.boxWeight
#print axioms FourierMass.boxWeight_hasSum
#print axioms FourierMass.boxWeight_sum_le_one
#print axioms FourierMass.boxCoeff_eq_integral
#print axioms FourierMass.boxWeight_eq_sinc
#print axioms FourierMass.boxWeight_neg
#print axioms FourierMass.folded_boxWeight_sum_le_one
#print axioms FourierMass.base_filter_zero_le_one
#print axioms WalkSpectrum.mask
#print axioms WalkSpectrum.mask_eq_zero_iff
#print axioms WalkSpectrum.carrier
#print axioms WalkSpectrum.carrier_kernel_iff
#print axioms WalkSpectrum.reflectedWalk
#print axioms WalkSpectrum.shiftedWalk
#print axioms WalkSpectrum.reflectedWalk_signal
#print axioms WalkSpectrum.shiftedWalk_root
#print axioms WalkSpectrum.shiftedWalk_at_zero
#print axioms WalkSpectrum.shiftedPhase_gap
#print axioms WalkSpectrum.shiftedWalk_phase
#print axioms Postselection.successOutput
#print axioms Postselection.successMass
#print axioms Postselection.successState
#print axioms Postselection.successOutput_sub_le
#print axioms Postselection.successMass_sub_le
#print axioms Postselection.successMass_le
#print axioms Postselection.successState_sub_le
#print axioms Postselection.filter_postselection
#print axioms SegmentProgram.selectLayers
#print axioms SegmentProgram.querySlots
#print axioms SegmentProgram.selectLayers_counts
#print axioms SegmentProgram.runLane
#print axioms SegmentProgram.runLane_eq_pow
#print axioms SegmentProgram.laneCount
#print axioms SegmentProgram.closeActive
#print axioms SegmentProgram.closeActive_cons
#print axioms SegmentProgram.branchBlock
#print axioms SegmentProgram.branchWeight
#print axioms SegmentProgram.selectSuccess
#print axioms SegmentProgram.branchWeights_normalized
#print axioms SegmentProgram.select_postselection
#print axioms sincMassConsumer
#print axioms twoLaneConsumer
#print axioms scheduledConsumer
#print axioms kernelConsumer

end QuantumAlgorithmResearchTests.QlsParallelDepthScheduled
