module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparseCoarse
public import QuantumAlgorithmResearch.QlsParallelDepth.SparseTicket
public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseBatch

/-!

The batched coarse output uses the rounded ticket block of the same
point-walk construction used by high-precision refinement.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CoarseTicket

open SparsePointWalk

/-- The retained signed labels have one central mode and both signs of
each strictly positive magnitude. -/
def supportCount (u J : ℕ) : ℕ := 2 * (u * J) + 1

theorem supportCount_card (u J : ℕ) :
    Fintype.card (↥(Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ))) = supportCount u J := by
  rw [Fintype.card_coe, Int.card_Icc]
  unfold supportCount
  omega

/-- Choose enough ticket bits to round every signed weight
within one ticket and meet the aggregate rounding allowance. -/
def ticketWidth (u J precision : ℕ) : ℕ := precision + Nat.clog 2 (supportCount u J)

theorem rounding_bound (u J precision : ℕ) :
    (supportCount u J : ℝ) * ((2 : ℝ) ^ ticketWidth u J precision)⁻¹ ≤
      ((2 : ℝ) ^ precision)⁻¹ := by
  let n := Nat.clog 2 (supportCount u J)
  have hn : (supportCount u J : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (supportCount u J)
  apply (mul_le_mul_of_nonneg_right hn (by positivity)).trans
  dsimp only [ticketWidth]
  rw [pow_add, mul_inv]
  field_simp
  rfl

/-- The same ticket block supplies the unnormalized successful vector
whose norm determines the coarse-run success probability. -/
noncomputable def trial {aw slots ticks vw : ℕ} (γ : ℝ) (J precision : ℕ)
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) :
    EuclideanSpace ℂ (BitVec aw) :=
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  let u := FilterParameters.rate h J
  (SparseTicket.successBlock D b h u J (ticketWidth u J precision)).toEuclideanLin
    (SparseCoarse.seed D b)

/-- One set of public parameters works for all promised matrix inputs.
The independently scheduled batch feeds refinement without an assumed
overlap or an idealized unrounded coarse state. -/
theorem uniform_batch {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (J precision width budget : ℕ) (hB : 0 < budget)
    (hround : (1 / 4 : ℝ) ^ J + ((2 : ℝ) ^ precision)⁻¹ ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      let ρ := CoarseBatch.output width budget (trial γ J precision D b) (WithLp.toLp 2 (Pi.single b 1))
      ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤ Postselection.solutionOverlap ρ (WindowOnWalk.solution A b) := by
  intro D b A he h0 hcover hherm hupper hlower hA
  let α := MaskedFrame.scale slots
  let h := α * γ / (2 * Real.pi)
  let u := FilterParameters.rate h J
  let C := SparseTicket.successBlock D b h u J (ticketWidth u J precision)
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
  obtain ⟨hC, herr⟩ := SparseTicket.success_block_bound D b he h0 hcover hherm
    h u J (ticketWidth u J precision) hh hh1 hu
  rw [supportCount_card] at herr
  dsimp only
  rw [CoarseBatch.output_eq]
  exact SparseCoarse.uniform_coarse_block γ hγ0 hγ1 J budget hB _ hround hBudget D b A C he h0
    hcover hherm hupper hlower hA hC (herr.trans (rounding_bound u J precision))

/-- The coarse SELECT layers carry both their physical trial lane
and their addressed segment lane. Idle lanes are absent from the
last wave. -/
def selectTape (width budget m u J : ℕ) :
    List (List (ℕ × (Fin (SegmentProgram.laneCount (u * m) (u * J)) → ℕ))) :=
  CoarseBatch.executed width (12 * budget * budget)
    (SegmentProgram.selectLayers (SegmentProgram.laneCount (u * m) (u * J)) (u * m))

/-- Count the original emitted walk-call slots, including disabled slots. -/
def paidSlots {lanes : ℕ} : List (List (ℕ × (Fin lanes → ℕ))) → ℕ
  | [] => 0
  | layer :: tail => layer.foldl (fun n _ => n + lanes) (paidSlots tail)

private theorem paidSlots_eq {lanes : ℕ} (tape : List (List (ℕ × (Fin lanes → ℕ)))) :
    paidSlots tape = (tape.map List.length).sum * lanes := by
  have h (layer : List (ℕ × (Fin lanes → ℕ))) (n : ℕ) :
      layer.foldl (fun n _ => n + lanes) n = n + layer.length * lanes := by
    induction layer generalizing n with
    | nil => simp
    | cons op tail ih =>
      simp only [List.foldl_cons, ih, List.length_cons, Nat.succ_mul]
      omega
  induction tape with
  | nil => simp [paidSlots]
  | cons layer tail ih =>
    simp only [paidSlots, h, ih, List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_comm _ _

/-- Depth, total work and peak width of the actual batched walk-call
layers used by the coarse ticket program. -/
theorem selectTape_resources (width budget m u J : ℕ) :
    let tape := selectTape width budget m u J
    let count := 12 * budget * budget
    let segments := SegmentProgram.laneCount (u * m) (u * J)
    tape.length = (CoarseBatch.widths width count).length * (u * m) ∧
      paidSlots tape = count * (u * m) * segments ∧
      ∀ layer ∈ tape, (layer.map Prod.fst).Nodup ∧
        layer.length * segments ≤ CoarseBatch.capacity width * segments := by
  let d := u * m
  let r := SegmentProgram.laneCount d (u * J)
  let n := 12 * budget * budget
  have h := CoarseBatch.executed_resources width n (SegmentProgram.selectLayers r d)
  have hd := (SegmentProgram.selectLayers_counts r d).1
  unfold selectTape
  refine ⟨h.1.trans (by rw [hd]), ?_, ?_⟩
  · rw [paidSlots_eq, h.2.1, hd]
  · intro layer hl
    exact ⟨(h.2.2 layer hl).1, Nat.mul_le_mul_right _ (h.2.2 layer hl).2⟩

/-- Choose the number of coarse trials that fit after allocating all
walk-segment lanes of one trial. -/
def budgetedWidth (parallelBudget segments : ℕ) : ℕ := parallelBudget / segments

/-- Each charged layer stays within the common parallel-query budget,
including a final wave that does not fill the bank. -/
theorem selectTape_within_budget (p budget m u J : ℕ)
    (h : SegmentProgram.laneCount (u * m) (u * J) ≤ p) :
    let r := SegmentProgram.laneCount (u * m) (u * J)
    let tape := selectTape (budgetedWidth p r) budget m u J
    ∀ layer ∈ tape, layer.length * r ≤ p := by
  let r := SegmentProgram.laneCount (u * m) (u * J)
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hw : 1 ≤ p / r := Nat.div_pos h hr
  obtain ⟨_, _, hb⟩ := selectTape_resources (budgetedWidth p r) budget m u J
  dsimp only
  intro layer hl
  apply (hb layer hl).2.trans
  rw [CoarseBatch.capacity, budgetedWidth, max_eq_right hw]
  exact Nat.div_mul_le_self _ _

end QuantumAlgorithmResearch.QlsParallelDepth.CoarseTicket
