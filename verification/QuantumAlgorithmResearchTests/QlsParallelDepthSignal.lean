module

public import QuantumAlgorithmResearch.QlsParallelDepth.SignalFilter
public import QuantumAlgorithmResearch.QlsParallelDepth.SparsePointWalk
import Mathlib.Tactic.Linarith

/-!
oq_verifies: qls-high-precision-parallel-depth

Strict consumers of digital sparse overlap, the Bell schedule and the output
state conditioned on the implemented success event.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.QlsParallelDepth

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthSignal

/-- The value and location tables used by the overlap are the data read by the
reversible XOR instructions. The statement is uniform in the tables. -/
theorem pointOverlapConsumer {I : Type} [Fintype I] [DecidableEq I] {s T aw vw : ℕ}
    (D : SparsePointWalk.PointAccess I s T aw vw)
    (hcover : ∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true) :
    (((4 : ℂ) * s * T)⁻¹) • ((SparsePointWalk.leftShared D)ᴴ * SparsePointWalk.rightShared D) =
      ((4 : ℂ) * s)⁻¹ • SparsePointWalk.decodedMatrix D ∧
    (∀ i : I, (SparsePointWalk.scan (fun slot : Fin s => (i, slot)) ++
      (SparsePointWalk.scan (fun slot : Fin s => (i, slot))).reverse).length = 2 * s) :=
  ⟨(SparsePointWalk.commonFrames_overlap D).trans (SparsePointWalk.sharedOverlap_eq D hcover), fun i => SparsePointWalk.scan_roundtrip_count
    (fun slot : Fin s => (i, slot))⟩

/-- Combine the proven spectral truncation budget and the implementation
budget before conditioning the actual output. The spectral premises are
stated only on the walk modes that the input register occupies. -/
theorem spectralOutputConsumer {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ m)) K ℂ) (E : Matrix K I ℂ) (z f : K → ℂ)
    (h : ℝ) (u J : ℕ) (hu : 0 < u) (hm : 0 < m) (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : Bᴴ * B = 1) (hE : ‖E‖ ≤ 1)
    (hV : V * B = B * diagonal z) (hVstar : Vᴴ * B = B * diagonal (fun i => star (z i)))
    (hz : ∀ i, ‖z i‖ = 1)
    (hf : ∀ i, HasSum (fun k : ℤ => (ScheduledFilter.coefficient h u J k : ℂ) *
      SignalFilter.phasePower (z i) k) (f i))
    (C ρ : Matrix I I ℂ) (x : I → ℂ) {ε mass η : ℝ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hc : ‖C‖ ≤ 1) (hcomp : ‖C - SignalFilter.compressedSuccess V (B * E) h u J‖ ≤ η)
    (hbudget : η + (1 / 4 : ℝ) ^ J ≤ ε / 128)
    (ht : ‖(mass : ℂ) • Postselection.solutionProjector x‖ ≤ 1)
    (hproj : Eᴴ * diagonal f * E = (mass : ℂ) • Postselection.solutionProjector x)
    (hr : ρ.PosSemidef) (hr1 : ρ.traceNorm = 1) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (hmass : 1 / 2 ≤ mass) (hov : 1 / 2 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re) :
    let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
    let p := Postselection.successMass C ρ
    word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
      (Postselection.successState C ρ - Matrix.vecMulVec x (star x)).traceNorm / 2 ≤ ε := by
  let ideal := SignalFilter.compressedSuccess V (B * E) h u J
  let target := (mass : ℂ) • Postselection.solutionProjector x
  have hspec : ‖ideal - target‖ ≤ (1 / 4 : ℝ) ^ J := by
    dsimp only [target]
    rw [← hproj]
    exact (SignalFilter.compressed_filter V B E z f h u J hu hm hh hh1 hB hE hV hVstar hz hf).2
  have herr : ‖C - target‖ ≤ ε / 128 := by
    rw [← sub_add_sub_cancel C ideal target]
    exact (norm_add_le _ _).trans ((add_le_add hcomp hspec).trans hbudget)
  exact ⟨(SegmentProgram.selectLayers_counts _ _).1,
    (SegmentProgram.selectLayers_budget (u * m) (u * J) (Nat.mul_pos hu hm)).2,
    Postselection.rankOne_filter_postselection C ρ x he0 he1 hc ht hr hr1 hx herr hmass hov⟩

#print axioms ScheduledFilter.lanePower
#print axioms ScheduledFilter.branchPower
#print axioms ScheduledFilter.coefficient
#print axioms ScheduledFilter.selectSuccess_eq_polynomial
#print axioms SignalFilter.phasePower
#print axioms SignalFilter.response
#print axioms SignalFilter.response_norm_le_one
#print axioms SignalFilter.response_tail
#print axioms SignalFilter.selectSuccess_on_modes
#print axioms SignalFilter.compressedSuccess
#print axioms SignalFilter.compressed_diagonal_error
#print axioms SignalFilter.compressed_filter
#print axioms SparsePointWalk.pointXor
#print axioms SparsePointWalk.pointXor_involutive
#print axioms SparsePointWalk.Request
#print axioms SparsePointWalk.runRequests
#print axioms SparsePointWalk.runRequests_reverse
#print axioms SparsePointWalk.scan
#print axioms SparsePointWalk.scan_roundtrip_count
#print axioms SparsePointWalk.PointAccess
#print axioms SparsePointWalk.listed
#print axioms SparsePointWalk.PointAccess.matched
#print axioms SparsePointWalk.PointAccess.thresholdRead
#print axioms SparsePointWalk.channelPhase
#print axioms SparsePointWalk.sharedOverlap
#print axioms SparsePointWalk.decodedMatrix
#print axioms SparsePointWalk.sharedOverlap_eq
#print axioms SparsePointWalk.leftShared
#print axioms SparsePointWalk.rightShared
#print axioms SparsePointWalk.commonFrames_overlap
#print axioms SparsePointWalk.shiftedPointWalk
#print axioms SparsePointWalk.pointDilation_compression
#print axioms SparsePointWalk.hermitianDilation
#print axioms SparsePointWalk.dilation_involution
#print axioms SparsePointWalk.plusSignal
#print axioms SparsePointWalk.plus_compression
#print axioms pointOverlapConsumer
#print axioms spectralOutputConsumer

end QuantumAlgorithmResearchTests.QlsParallelDepthSignal
