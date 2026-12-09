module

public import QuantumAlgorithmResearch.QlsParallelDepth.FilterParameters
public import QuantumAlgorithmResearch.QlsParallelDepth.MaskedAccess
public import QuantumAlgorithmResearch.QlsParallelDepth.ZeroModeMatrix
import Mathlib.Tactic.Linarith

/-!
oq_verifies: qls-high-precision-parallel-depth

Strict consumers of the full-space sparse compression and the same LCU
schedule with its actual compact window and normalized inverse target.
-/

@[expose] public section

open Matrix
open QuantumAlgorithmResearch.QlsParallelDepth
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace Classical
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthPeriodic

/-- The counted uniform seed circuit and addressed full-space PREP induce
the claimed sparse compression on every legal point table. -/
theorem sparseSeedConsumer {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (he : D.encode = id) (hcover : ∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hH : (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D) :
    let U := SeedPreparation.seedMixer aw slots ticks
    let S := SeedPreparation.seedSignal aw slots ticks
    let F := RoutedFrames.relativePrep D U
    let P := SparsePointWalk.plusSignal S
    Pᴴ * SparsePointWalk.hermitianDilation F * P =
      ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ • SparsePointWalk.decodedMatrix D ∧
    GateCount (localProgramCircuit (SeedPreparation.seedWord slots ticks)) = slots + (2 + ticks) ∧
    QueryCount (localProgramCircuit (SeedPreparation.seedWord slots ticks)) = 0 :=
  ⟨SeedPreparation.prepared_dilation_corner D he hcover hH, SeedPreparation.seedWord_counts slots ticks⟩

/-- The same original point table defines the masked walk and its exact
compression. A masked value call uses two charged reads of that table. -/
theorem maskedWalkConsumer {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hD : (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D) :
    let S := SparsePointWalk.plusSignal (SeedPreparation.seedSignal (aw + 1) slots ticks)
    let F := RoutedFrames.relativePrep (MaskedAccess.access D b) (SeedPreparation.seedMixer (aw + 1) slots ticks)
    let U := SparsePointWalk.hermitianDilation F
    MaskedAccess.walk D b ∈ Matrix.unitaryGroup _ ℂ ∧
      (Sᴴ * U * S).submatrix (MaskedAccess.sectorIndex aw) (MaskedAccess.sectorIndex aw) =
        ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ •
          WalkSpectrum.carrierMatrix (SparsePointWalk.decodedMatrix D) b ∧
      (∀ i j answer, MaskedAccess.runValue D b i j MaskedAccess.valueProgram (0, answer) =
          (0, SparsePointWalk.pointXor (MaskedAccess.access D b).value (i, j) answer)) ∧
      (MaskedAccess.valueProgram.filter (· == MaskedAccess.ValueOp.query)).length = 2 := by
  obtain ⟨hw, _, _, _, _, _, hcompression⟩ := MaskedAccess.walk_semantics D b he zero cover hD
  exact ⟨hw, hcompression, fun i j answer => (MaskedAccess.valueProgram_correct D b i j answer).1, rfl⟩

/-- The gap and precision fix the schedule for all systems with the stated
walk and signal semantics. The ideal filter is derived from its coefficients,
and its target is the normalized inverse of the original basis vector. -/
theorem uniformPeriodicConsumer {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] {m : ℕ} (hm : 0 < m) (gap : ℝ) (hg : 0 < gap) (hg1 : gap ≤ 1)
    (J : ℕ) {ε η : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (htail : η + (1 / 4 : ℝ) ^ J ≤ ε / 128) :
    let h := gap / (2 * Real.pi)
    let u := FilterParameters.rate h J
    ∀ (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
      (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
      (B : Matrix (Fin (2 ^ m)) K ℂ) (E : Matrix K I ℂ) (eigen sign : K → ℝ)
      (ρ C : Matrix I I ℂ),
      (Bᴴ * B = 1) → (Eᴴ * E = 1) → ‖E‖ ≤ 1 →
      (∀ i, -1 ≤ eigen i) → (∀ i, eigen i ≤ 1) → (∀ i, eigen i = 0 ∨ gap ≤ |eigen i|) →
      (∀ i, |sign i| = 1) →
      (V * B = B * diagonal (fun i => fourier 1 (WindowOnWalk.phase (sign i) (eigen i)))) →
      (Vᴴ * B = B * diagonal (fun i => star (fourier 1 (WindowOnWalk.phase (sign i) (eigen i))))) →
      ∀ (P U : EuclideanSpace ℂ (Fin (2 ^ m)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ m)))
        (S : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ m))) (scale : ℂ),
      (V.toEuclideanLin = WalkSpectrum.shiftedWalk P U) →
      (∀ v, P (P v) = P v) → (∀ v, U (U v) = v) → P.IsSymmetric →
      Function.Injective S → (∀ xy, P (S xy) = S xy) → (∀ v, ∃ xy, P v = S xy) →
      (∀ p q, ⟪S p, S q⟫_ℂ = star p.1 ⬝ᵥ q.1 + star p.2 ⬝ᵥ q.2) →
      (∀ v, P v = v → ∃ y : K → ℂ, v = WithLp.toLp 2 (B *ᵥ y)) →
      (∀ x : I → ℂ, S (x, 0) = WithLp.toLp 2 ((B * E) *ᵥ x)) →
      scale ≠ 0 → (∀ xy, P (U (S xy)) = scale • S (WalkSpectrum.carrier A b xy)) →
      ‖C‖ ≤ 1 → ‖C - SignalFilter.compressedSuccess V (B * E) h u J‖ ≤ η →
      ρ.PosSemidef → ρ.traceNorm = 1 →
      (1 / 2 ≤ (star (WindowOnWalk.solution A b) ⬝ᵥ (ρ *ᵥ WindowOnWalk.solution A b)).re) →
      let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
      let p := Postselection.successMass C ρ
      word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
        1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε := by
  dsimp only
  intro A b V B E eigen sign ρ C hB hEGram hE hl hu hgap hsign hV hVstar
    P U S scale hWalk hP hU hPs hS hSignal hImage hInner hModes hTop hscale hCompression hC hApprox hρ hnorm hover
  have hzero := ZeroModeMatrix.zeroCorner_solution A b V B E eigen sign hB hEGram hV hsign hl hu
    P U hWalk hP hU hPs S hS hSignal hImage hInner hModes hTop scale hscale hCompression
  let h := gap / (2 * Real.pi)
  let u := FilterParameters.rate h J
  let mass := PeriodicFilter.filter h u J 0
  let x := WindowOnWalk.solution A b
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : h ≤ 1 / 2 := by
    dsimp [h]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).2
    linarith [Real.two_le_pi]
  obtain ⟨hu0, hr⟩ := FilterParameters.rate_support h hh J
  have hsep : h + PeriodicFilter.radius u J ≤ gap / Real.pi := by
    have he : gap / Real.pi = 2 * h := by dsimp [h]; ring
    linarith
  obtain ⟨hmass, _, herror⟩ := WindowOnWalk.stopband_operator V B E eigen sign h gap u J hu0 hm hh hh'
    hr hsep hl hu hgap hsign hB hE hV hVstar
  have hProjNorm : ‖WindowOnWalk.zeroCorner E eigen‖ ≤ 1 := by
    have h := SignalFilter.compressed_diagonal_error E (fun i => if eigen i = 0 then (1 : ℂ) else 0)
      0 (by norm_num : (0 : ℝ) ≤ 1) hE (fun i => by split <;> simp)
    simpa [WindowOnWalk.zeroCorner] using h
  have hT : ‖(mass : ℂ) • Postselection.solutionProjector x‖ ≤ 1 := by
    have hmass1 : mass ≤ 1 := (PeriodicFilter.pass_stop h hh hh' u J hu0 hr).2.1
    change 1 / 2 ≤ mass at hmass
    rw [← hzero, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_right hmass1 (norm_nonneg _)).trans (by simpa using hProjNorm)
  rw [hzero] at herror
  let ideal := SignalFilter.compressedSuccess V (B * E) h u J
  have htotal : ‖C - (mass : ℂ) • Postselection.solutionProjector x‖ ≤ ε / 128 := by
    rw [← sub_add_sub_cancel C ideal]
    exact (norm_add_le _ _).trans ((add_le_add hApprox herror).trans htail)
  exact ⟨(SegmentProgram.selectLayers_counts _ _).1,
    (SegmentProgram.selectLayers_budget (u * m) (u * J) (Nat.mul_pos hu0 hm)).2,
    Postselection.rankOne_filter_postselection C ρ x he0 he1 hC hT hρ hnorm
      (WindowOnWalk.solution_norm A b) htotal hmass hover⟩

#print axioms PeriodicTent.tent
#print axioms PeriodicTent.character_add
#print axioms PeriodicTent.tent_hasSum
#print axioms PeriodicFilter.uniform
#print axioms PeriodicFilter.uniform_probability
#print axioms PeriodicFilter.blur
#print axioms PeriodicFilter.width
#print axioms PeriodicFilter.radius
#print axioms PeriodicFilter.filter
#print axioms PeriodicFilter.filter_bounds
#print axioms PeriodicFilter.pass_stop
#print axioms PeriodicFilter.filter_hasSum
#print axioms PeriodicFilter.phasePower_character
#print axioms PeriodicFilter.response_error
#print axioms FilterParameters.radius_eq_harmonic
#print axioms FilterParameters.rate
#print axioms FilterParameters.rate_support
#print axioms FilterParameters.rate_le
#print axioms FilterParameters.dyadic_truncation_budget
#print axioms WalkSpectrum.reflectedWalk_injective
#print axioms WalkSpectrum.shiftedWalk_signal_fixed_iff
#print axioms WalkSpectrum.solution_line_fixed_iff
#print axioms WalkSpectrum.maskMatrix
#print axioms WalkSpectrum.maskMatrix_mulVec
#print axioms WalkSpectrum.carrierMatrix
#print axioms WalkSpectrum.carrierMatrix_hermitian
#print axioms WalkSpectrum.carrierMatrix_mulVec
#print axioms StationaryProjector.inverseReflection
#print axioms StationaryProjector.symmetricWalk
#print axioms StationaryProjector.stationary_iff_symmetric_zero
#print axioms StationaryProjector.stationary_signal_projection
#print axioms StationaryProjector.stationary_projector_commutes
#print axioms StationaryProjector.stationary_rankOne
#print axioms StationaryProjector.carrier_rankOne
#print axioms PointRouting.Source
#print axioms PointRouting.Key
#print axioms PointRouting.Access
#print axioms PointRouting.location
#print axioms PointRouting.scan_answer
#print axioms PointRouting.firstSlot
#print axioms PointRouting.firstSlot_answer
#print axioms PointRouting.firstSlot_scan_cleanup
#print axioms PointRouting.route
#print axioms PointRouting.candidate
#print axioms PointRouting.candidate_route
#print axioms PointRouting.unroute
#print axioms PointRouting.unroute_route
#print axioms PointRouting.basisStep
#print axioms PointRouting.basisStep_involutive
#print axioms PointRouting.router
#print axioms PointRouting.router_source
#print axioms RoutedFrames.Workspace
#print axioms RoutedFrames.bitVecFintype
#print axioms RoutedFrames.outputPhase
#print axioms RoutedFrames.routedUnitary
#print axioms RoutedFrames.routedUnitary_unitary
#print axioms RoutedFrames.sourceSeeds
#print axioms RoutedFrames.routedSeeds
#print axioms RoutedFrames.routedSeeds_apply
#print axioms RoutedFrames.routedLeft_shared
#print axioms RoutedFrames.routedRight_shared
#print axioms RoutedFrames.routedSeeds_overlap
#print axioms RoutedFrames.routed_overlap_normalized
#print axioms RoutedFrames.seedAmplitude
#print axioms RoutedFrames.relativePrep
#print axioms RoutedFrames.relativePrep_unitary
#print axioms RoutedFrames.relativePrep_corner
#print axioms RoutedFrames.relativePrep_plus_corner
#print axioms SeedPreparation.layout
#print axioms SeedPreparation.seedWord
#print axioms SeedPreparation.seedMixer
#print axioms SeedPreparation.seedSignal
#print axioms SeedPreparation.seedSignal_gram
#print axioms SeedPreparation.plusSignal_gram
#print axioms SeedPreparation.seedWord_counts
#print axioms SeedPreparation.seedMixer_unitary
#print axioms SeedPreparation.seedMixer_signal
#print axioms SeedPreparation.prepared_dilation_corner
#print axioms WindowOnWalk.phase
#print axioms WindowOnWalk.phase_character
#print axioms WindowOnWalk.phase_norm
#print axioms WindowOnWalk.phase_response
#print axioms WindowOnWalk.zeroCorner
#print axioms WindowOnWalk.stopband_operator
#print axioms WindowOnWalk.solution
#print axioms WindowOnWalk.solution_norm
#print axioms WindowOnWalk.solution_scale
#print axioms ZeroModeMatrix.selector
#print axioms ZeroModeMatrix.projector
#print axioms ZeroModeMatrix.projector_hermitian
#print axioms ZeroModeMatrix.projected_corner
#print axioms ZeroModeMatrix.projector_fixed
#print axioms ZeroModeMatrix.projector_on_fixed
#print axioms ZeroModeMatrix.phase_one_iff
#print axioms ZeroModeMatrix.zeroCorner_solution
#print axioms MaskedAccess.address
#print axioms MaskedAccess.enabled
#print axioms MaskedAccess.access
#print axioms MaskedAccess.decoded_access
#print axioms MaskedAccess.access_cover
#print axioms MaskedAccess.access_hermitian
#print axioms MaskedAccess.sectorIndex
#print axioms MaskedAccess.decoded_carrier
#print axioms MaskedAccess.ValueOp
#print axioms MaskedAccess.valueProgram
#print axioms MaskedAccess.runValue
#print axioms MaskedAccess.valueProgram_correct
#print axioms MaskedAccess.walk
#print axioms MaskedAccess.walk_semantics
#print axioms sparseSeedConsumer
#print axioms maskedWalkConsumer
#print axioms uniformPeriodicConsumer

end QuantumAlgorithmResearchTests.QlsParallelDepthPeriodic
