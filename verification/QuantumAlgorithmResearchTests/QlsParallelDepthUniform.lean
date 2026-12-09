module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement
public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseTrials
public import QuantumAlgorithmResearch.QlsParallelDepth.ControlledValueCopy
public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointReadout
public import QuantumAlgorithmResearch.QlsParallelDepth.SparseCoarse
public import QuantumAlgorithmResearch.QlsParallelDepth.SparseTicket

/-!
oq_verifies: qls-high-precision-parallel-depth

The schedule is fixed before the input table, and its actual ideal block
comes from that table with no supplied active spectral frame.
-/

@[expose] public section

open Matrix
open QuantumAlgorithmResearch.QlsParallelDepth
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open scoped Matrix.Norms.L2Operator Classical InnerProductSpace ComplexOrder
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthUniform

/-- A single schedule for the specified widths, gap and precision works
for all legal point tables. The conditional state and probabilities refer
to the same perturbed success block. -/
theorem uniformPointConsumer {aw slots ticks vw : ℕ}
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (bits : ℕ) :
    let ε := (1 / 2 : ℝ) ^ bits
    let J := bits + 4
    let m := SparseRefinement.registerBits aw slots ticks
    let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
    let u := FilterParameters.rate h J
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)) (ρ C : Matrix (BitVec aw) (BitVec aw) ℂ),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D →
      ‖SparsePointWalk.decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw),
        γ * ‖v‖ ≤ ‖(SparsePointWalk.decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, SparsePointWalk.decodedMatrix D *ᵥ x = A x) →
      ‖C‖ ≤ 1 → ‖C - SparseRefinement.idealBlock D b h u J‖ ≤ ε / 256 →
      ρ.PosSemidef → ρ.traceNorm = 1 →
      1 / 2 ≤ Postselection.solutionOverlap ρ (WindowOnWalk.solution A b) →
      let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
      let p := Postselection.successMass C ρ
      word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
        1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε := by
  dsimp only
  intro D b A ρ C he h0 hcover hherm hupper hlower hA hC happ hρ htrace hover
  obtain ⟨hmass, _, hT, hid⟩ :=
    SparseRefinement.uniform_ideal γ hγ0 hγ1 (bits + 4) D b A he h0 hcover hherm hupper hlower hA
  let ε := (1 / 2 : ℝ) ^ bits
  let m := SparseRefinement.registerBits aw slots ticks
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  let u := FilterParameters.rate h (bits + 4)
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hh : 0 < h := by unfold h MaskedFrame.scale; positivity
  have hu : 0 < u := (FilterParameters.rate_support h hh (bits + 4)).1
  have htail := FilterParameters.dyadic_truncation_budget bits (le_refl ε) (le_refl (ε / 256))
  let T := (PeriodicFilter.filter h u (bits + 4) 0 : ℂ) •
      Postselection.solutionProjector (WindowOnWalk.solution A b)
  let ideal := SparseRefinement.idealBlock D b h u (bits + 4)
  have htotal : ‖C - T‖ ≤ ε / 128 := by
    rw [← sub_add_sub_cancel C ideal]
    exact (norm_add_le _ _).trans ((add_le_add happ hid).trans htail)
  refine ⟨(SegmentProgram.selectLayers_counts _ _).1,
    (SegmentProgram.selectLayers_budget _ _ (Nat.mul_pos hu hm)).2, ?_⟩
  exact Postselection.rankOne_filter_postselection C ρ (WindowOnWalk.solution A b)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    hC hT hρ htrace (WindowOnWalk.solution_norm A b) htotal hmass hover

/-- The actual mask-controlled conditional copy has a fixed-gate cost
proportional to the original reply width, for arbitrary answer bits. -/
theorem valueCopyConsumer {w : ℕ} (x : Reg (2 * w + 1)) :
    let indices := List.ofFn (id : Fin w → Fin w)
    let circuit := reflectionCompile (ControlledValueCopy.word indices)
    let y := ControlledValueCopy.runBits indices x
    Run (1 : Matrix (Reg (2 * w + 1)) (Reg (2 * w + 1)) ℂ) circuit (Ket x) = Ket y ∧
      GateCount circuit = 15 * w ∧ QueryCount circuit = 0 ∧
      ∀ i, y (ControlledValueCopy.answerWire i) =
        if x (ControlledValueCopy.flag w) then
          x (ControlledValueCopy.answerWire i) ^^ x (ControlledValueCopy.valueWire i)
        else x (ControlledValueCopy.answerWire i) := by
  exact ⟨ControlledValueCopy.run_word_ket _ x, (ControlledValueCopy.all_bits x).2.2.2,
    (ControlledValueCopy.word_resources _).2.2, (ControlledValueCopy.all_bits x).2.2.1⟩

/-- The same history matrix has an exact inverse and the actual
normalized solution reads its composed permutation at all tail times. -/
theorem historyEndpointConsumer {I : Type} [Fintype I] [DecidableEq I] {q K : ℕ} (hT : 0 < q + K)
    (π : Fin q → Equiv.Perm I) (a : I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let p := EndpointHistory.extend π
    let x := EndpointHistory.pathVector (T := q + K) p a ρ
    let A := EndpointHistory.hardMatrix (q + K) p ρ
    let endpoint := EndpointHistory.trajectory p a q
    IsUnit A ∧ A *ᵥ Sum.elim 0 ((2 : ℂ) • x) = Pi.single (Sum.inl ((⟨0, hT⟩ : Fin (q + K)), a)) 1 ∧
      (∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, endpoint)‖ ^ 2 else 0) /
        (∑ i : Fin (q + K) × I, ‖x i‖ ^ 2) =
          (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K)) := by
  refine ⟨isUnit_iff_exists.mpr ⟨_, EndpointHistory.hardMatrix_inverse _ _ _⟩,
    EndpointHistory.hardMatrix_solution hT _ a ρ, EndpointHistory.endpoint_probability hT π a ρ hρ hρ1⟩

/-- The number of independent attempts depends on the known inverse
amplitude lower bound and supplies sufficient unconditional overlap. -/
theorem coarseBatchConsumer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (budget : ℕ) (hb : 0 < budget) :
    ∀ (x y : E) (a f : ℝ), ‖x‖ = 1 → ‖y‖ ≤ 1 →
      (budget : ℝ)⁻¹ ≤ a → ‖y - (a : ℂ) • x‖ ≤ a / 16 → 0 ≤ f →
      let p := ‖y‖ ^ 2
      let s := 1 - CoarseTrials.failure (List.replicate (12 * budget * budget) p)
      1 / 2 ≤ s * (‖⟪x, y⟫_ℂ‖ ^ 2 / p) + (1 - s) * f :=
  CoarseTrials.uniform_coarse budget hb


/-- The same point data supply the ideal coarse trial and the refinement
target. The schedule parameters are chosen uniformly over the promised
class, and no coarse density is supplied by the caller. -/
theorem coarseThenRefine {aw slots ticks vw : ℕ}
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (bits J₀ budget : ℕ)
    (hB : 0 < budget) (hJ₀ : (1 / 4 : ℝ) ^ J₀ ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    let ε := (1 / 2 : ℝ) ^ bits
    let J := bits + 4
    let m := SparseRefinement.registerBits aw slots ticks
    let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
    let u := FilterParameters.rate h J
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)) (C : Matrix (BitVec aw) (BitVec aw) ℂ),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D →
      ‖SparsePointWalk.decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw),
        γ * ‖v‖ ≤ ‖(SparsePointWalk.decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, SparsePointWalk.decodedMatrix D *ᵥ x = A x) →
      ‖C‖ ≤ 1 → ‖C - SparseRefinement.idealBlock D b h u J‖ ≤ ε / 256 →
      let ρ := CoarseDensity.output budget (SparseCoarse.trial γ J₀ D b) (WithLp.toLp 2 (Pi.single b 1))
      let p := Postselection.successMass C ρ
      let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
      word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε := by
  dsimp only
  intro D b A C he h0 hcover hherm hupper hlower hA hC happ
  obtain ⟨hPos, hTrace, hOverlap⟩ :=
    SparseCoarse.uniform_coarse_state γ hγ0 hγ1 J₀ budget hB hJ₀ hBudget D b A
      he h0 hcover hherm hupper hlower hA
  exact uniformPointConsumer γ hγ0 hγ1 bits D b A _ C he h0 hcover hherm hupper hlower hA
    hC happ hPos hTrace hOverlap

/-- The uniform ticket clock changes the same physical branch sum by
at most one ticket per retained label, with one Hadamard per ticket bit. -/
theorem ticketClockConsumer {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (h : ℝ) (u J bits : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 < u) (hm : 0 < m)
    (hV : V ∈ Matrix.unitaryGroup _ ℂ) :
    let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
    let n := Fintype.card (↥s)
    let labelAt : Fin n → ℤ := fun i => (Fintype.equivFin (↥s)).symm i
    let w (i : Fin n) := SegmentProgram.branchWeight h u m J (labelAt i)
    let branch (i : Fin n) := SegmentProgram.branchBlock V (SegmentProgram.laneCount (u * m) (u * J))
      (u * m) (labelAt i)
    let prep : Matrix (Fin (2 ^ bits) × Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := TicketClock.prepared bits
    let C : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := prepᴴ * TicketClock.selectBlock bits (TicketClock.roundedCounts bits w) branch * prep
    GateCount (localProgramCircuit (TicketClock.word bits)) = bits ∧
      QueryCount (localProgramCircuit (TicketClock.word bits)) = 0 ∧
      ‖C‖ ≤ 1 ∧ ‖C - SegmentProgram.selectSuccess V h u m J‖ ≤ n * ((2 : ℝ) ^ bits)⁻¹ := by
  exact ⟨(TicketClock.word_resources bits).1, (TicketClock.word_resources bits).2,
    TicketClock.scheduled_rounded V h u J bits hh hh1 hu hm hV⟩

/-- At the chosen endpoint cut the very same two-slot sparse hard input
has a quantitatively large endpoint measurement mass. -/
theorem sparseEndpointConsumer {I : Type} [Fintype I] [DecidableEq I] {q K : ℕ}
    (hK : 2 ≤ K) (ℓ : ℝ) (hq : (q : ℝ) ≤ K * ℓ / 16) (π : Fin q → Equiv.Perm I) (a : I) :
    let ρ := 1 - (K : ℝ)⁻¹
    let p := EndpointHistory.extend π
    let x := EndpointHistory.pathVector (T := q + K) p a ρ
    let A := EndpointHistory.hardMatrix (q + K) p ρ
    let endpoint := EndpointHistory.trajectory p a q
    (∀ i j, A i j ≠ 0 → (∃ slot : Fin 2, EndpointSparse.position p i slot = j) ∧
      (∃ slot : Fin 2, EndpointSparse.position p j slot = i)) ∧
    (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) ≤
      (∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, endpoint)‖ ^ 2 else 0) /
        (∑ i : Fin (q + K) × I, ‖x i‖ ^ 2) := by
  refine ⟨fun i j hn => ⟨EndpointSparse.position_covers _ _ i j hn,
    EndpointSparse.column_covers _ _ i j hn⟩, ?_⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hlo : 0 ≤ 1 - (K : ℝ)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have hup : 1 - (K : ℝ)⁻¹ < 1 := by linarith [inv_pos.2 hK0]
  rw [EndpointHistory.endpoint_probability (by omega) π a _ hlo hup]
  exact EndpointSparse.damping_tail_lower K q hK ℓ hq


/-- The batch density and the ticket-clock success block are both
constructed from the input. Precision fixes the clock size before the
matrix is selected. -/
theorem uniformTicketRefine {aw slots ticks vw : ℕ}
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (bits J₀ budget : ℕ)
    (hB : 0 < budget) (hJ₀ : (1 / 4 : ℝ) ^ J₀ ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    let ε := (1 / 2 : ℝ) ^ bits
    let J := bits + 4
    let m := SparseRefinement.registerBits aw slots ticks
    let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
    let u := FilterParameters.rate h J
    let n := Fintype.card (↥(Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)))
    let ticketBits := bits + 8 + Nat.clog 2 n
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, SparsePointWalk.decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (SparsePointWalk.decodedMatrix D)ᴴ = SparsePointWalk.decodedMatrix D →
      ‖SparsePointWalk.decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw),
        γ * ‖v‖ ≤ ‖(SparsePointWalk.decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, SparsePointWalk.decodedMatrix D *ᵥ x = A x) →
      let ρ := CoarseDensity.output budget (SparseCoarse.trial γ J₀ D b) (WithLp.toLp 2 (Pi.single b 1))
      let C := SparseTicket.successBlock D b h u J ticketBits
      let p := Postselection.successMass C ρ
      let word := SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m)
      word.length = u * m ∧ SegmentProgram.querySlots word ≤ u * J + u * m ∧
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε := by
  dsimp only
  intro D b A he h0 hcover hherm hupper hlower hA
  let J := bits + 4
  let α := MaskedFrame.scale slots
  let h := α * γ / (2 * Real.pi)
  let u := FilterParameters.rate h J
  let n := Fintype.card (↥(Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)))
  let r := Nat.clog 2 n
  let ticketBits := bits + 8 + r
  have hα0 : 0 < α := by unfold α MaskedFrame.scale; positivity
  have hα1 : α ≤ 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
    change (4 * (2 : ℝ) ^ slots)⁻¹ ≤ 1
    exact (inv_le_one₀ (by positivity)).2 (by linarith)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by
    change α * γ / (2 * Real.pi) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    have hprod := mul_le_mul_of_nonneg_left hγ1 hα0.le
    linarith [Real.two_le_pi]
  have hu : 0 < u := (FilterParameters.rate_support h hh J).1
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) n)
  have hround : (n : ℝ) * ((2 : ℝ) ^ ticketBits)⁻¹ ≤ (1 / 2 : ℝ) ^ bits / 256 := by
    calc
      _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ ticketBits)⁻¹ :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by
        dsimp only [ticketBits]
        rw [pow_add, pow_add, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0),
          mul_one]
        norm_num [mul_inv, div_eq_mul_inv, div_pow, inv_pow]
        exact mul_comm _ _
  obtain ⟨hC, herr⟩ :=
    SparseTicket.success_block_bound D b he h0 hcover hherm h u J ticketBits hh hh1 hu
  exact coarseThenRefine γ hγ0 hγ1 bits J₀ budget hB hJ₀ hBudget D b A
    (SparseTicket.successBlock D b h u J ticketBits) he h0 hcover hherm hupper hlower hA hC
    (herr.trans hround)

#print axioms ActiveFrame.walk
#print axioms ActiveFrame.complement
#print axioms ActiveFrame.complement_gram
#print axioms ActiveFrame.branch
#print axioms ActiveFrame.branch_phase
#print axioms ActiveFrame.inverseSqrtTwo
#print axioms ActiveFrame.frame
#print axioms ActiveFrame.coordinates
#print axioms ActiveFrame.labels
#print axioms ActiveFrame.spectral_frame
#print axioms CarrierProjection.zero_projection
#print axioms CarrierProjection.upper_solution
#print axioms CarrierProjection.upper
#print axioms CarrierProjection.upper_corner
#print axioms CarrierProjection.paired_selector
#print axioms CarrierSpectrum.carrier_eigenvalues
#print axioms CarrierSpectrum.carrier_smul
#print axioms CoarseTrials.seed_overlap
#print axioms CoarseTrials.single_trial
#print axioms CoarseTrials.failure
#print axioms CoarseTrials.batch_success
#print axioms CoarseTrials.uniform_coarse
#print axioms ControlledValueCopy.flag
#print axioms ControlledValueCopy.valueWire
#print axioms ControlledValueCopy.answerWire
#print axioms ControlledValueCopy.basisCopy
#print axioms ControlledValueCopy.word
#print axioms ControlledValueCopy.runBits
#print axioms ControlledValueCopy.run_word_ket
#print axioms ControlledValueCopy.word_resources
#print axioms ControlledValueCopy.all_bits
#print axioms EndpointHistory.extend
#print axioms EndpointHistory.trajectory
#print axioms EndpointHistory.trajectory_tail
#print axioms EndpointHistory.predecessor
#print axioms EndpointHistory.shift
#print axioms EndpointHistory.shift_apply
#print axioms EndpointHistory.power_zero_before
#print axioms EndpointHistory.shift_nilpotent
#print axioms EndpointHistory.pathVector
#print axioms EndpointHistory.damped_inverse_state
#print axioms EndpointHistory.hardMatrix
#print axioms EndpointHistory.hardMatrix_solution
#print axioms EndpointHistory.path_clock_mass
#print axioms EndpointHistory.endpoint_probability
#print axioms EndpointHistory.inverseHistory
#print axioms EndpointHistory.hardMatrix_inverse
#print axioms MaskedFrame.sector_bijective
#print axioms MaskedFrame.signal
#print axioms MaskedFrame.involution
#print axioms MaskedFrame.walk_in_sector_order
#print axioms MaskedFrame.compression_hermitian
#print axioms MaskedFrame.scale
#print axioms MaskedFrame.active_walk_data
#print axioms SparseRefinement.Workspace
#print axioms SparseRefinement.registerBits
#print axioms SparseRefinement.embedding
#print axioms SparseRefinement.idealBlock
#print axioms SparseRefinement.uniform_ideal
#print axioms SpectralPadding.inclusion
#print axioms SpectralPadding.inclusion_gram
#print axioms SpectralPadding.extend
#print axioms SpectralPadding.extend_intertwines
#print axioms SpectralPadding.extend_adjoint
#print axioms SpectralPadding.lift_modes
#print axioms SpectralPadding.binaryEmbedding
#print axioms uniformPointConsumer
#print axioms valueCopyConsumer
#print axioms historyEndpointConsumer
#print axioms coarseBatchConsumer

#print axioms CoarseDensity.output
#print axioms CoarseDensity.output_contract
#print axioms EndpointSparse.successor
#print axioms EndpointSparse.position
#print axioms EndpointSparse.position_covers
#print axioms EndpointSparse.hard_hermitian
#print axioms EndpointSparse.column_covers
#print axioms EndpointSparse.hard_dimension
#print axioms EndpointSparse.damping_tail_lower
#print axioms SparseCoarse.seed
#print axioms SparseCoarse.trial
#print axioms SparseCoarse.uniform_coarse_state
#print axioms TicketClock.label
#print axioms TicketClock.word
#print axioms TicketClock.prepared
#print axioms TicketClock.selectBlock
#print axioms TicketClock.word_resources
#print axioms TicketClock.prepared_entry
#print axioms TicketClock.weighted_block
#print axioms TicketClock.roundedCounts
#print axioms TicketClock.round_error
#print axioms TicketClock.rounded_capacity
#print axioms TicketClock.rounded_block
#print axioms TicketClock.scheduled_rounded
#print axioms coarseThenRefine
#print axioms ticketClockConsumer
#print axioms sparseEndpointConsumer

/-- A solver with the original trace-distance contract yields the
composed endpoint on the same sparse hard matrix, with quantified loss. -/
theorem traceEndpointConsumer {I : Type} [Fintype I] [DecidableEq I] {q K : ℕ} (hK : 2 ≤ K)
    (ℓ : ℝ) (hq : (q : ℝ) ≤ K * ℓ / 16) (π : Fin q → Equiv.Perm I) (a : I) :
    let ρ := 1 - (K : ℝ)⁻¹
    let p := EndpointHistory.extend π
    let F := (Fin (q + K) × I) ⊕ (Fin (q + K) × I)
    let hard := EndpointHistory.hardMatrix (q + K) p ρ
    let b : F := Sum.inl ((⟨0, by omega⟩ : Fin (q + K)), a)
    ∀ (A : (F → ℂ) ≃ₗ[ℂ] (F → ℂ)) (out : Matrix F F ℂ) (ε : ℝ),
      (∀ v, hard *ᵥ v = A v) →
      (out - Postselection.solutionProjector (WindowOnWalk.solution A b)).traceNorm / 2 ≤ ε →
      (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) - 2 * ε ≤
        EndpointReadout.mass q (EndpointHistory.trajectory p a q) out := by
  dsimp only
  intro A out ε hA herr
  have hT : 0 < q + K := by omega
  let ρ : ℝ := 1 - (K : ℝ)⁻¹
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hlo : 0 ≤ ρ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have hup : ρ < 1 := by unfold ρ; linarith [inv_pos.2 hK0]
  rw [← EndpointReadout.density_is_solution hT (EndpointHistory.extend π) a ρ A hA] at herr
  have h := EndpointReadout.approximate_endpoint hT π a ρ hlo hup out ε herr
  exact (sub_le_sub_right (EndpointSparse.damping_tail_lower K q hK ℓ hq) _).trans h

#print axioms EndpointReadout.event
#print axioms EndpointReadout.mass
#print axioms EndpointReadout.event_norm
#print axioms EndpointReadout.mass_diagonal
#print axioms EndpointReadout.event_stability
#print axioms EndpointReadout.idealDensity
#print axioms EndpointReadout.ideal_event
#print axioms EndpointReadout.density_is_solution
#print axioms EndpointReadout.approximate_endpoint
#print axioms traceEndpointConsumer

#print axioms SpectralPadding.extend_unitary
#print axioms TicketClock.weighted_block_norm
#print axioms TicketClock.scheduledBlock
#print axioms SparseTicket.successBlock
#print axioms SparseTicket.success_block_bound
#print axioms uniformTicketRefine

end QuantumAlgorithmResearchTests.QlsParallelDepthUniform
