module

public import QuantumAlgorithmResearch.QlsParallelDepth.NativeWeights
public import QuantumAlgorithmResearch.QlsParallelDepth.TicketDecoder
public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseTicket

/-!

Convert the rational lower weights to an actual integer ticket tape,
and propagate its certified mass loss through the guarded success block.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativeTicket

/-- Tickets are native rational floors; the compiler never tests
equality of real Fourier coefficients with a rounding boundary. -/
def ticket (bits : ℕ) (weight : ℚ) : ℕ := (Rat.floor ((2 : ℚ) ^ bits * weight)).toNat

/-- Compilation uses the ordered labels of the retained modes. -/
def counts {n : ℕ} (bits : ℕ) (weight : Fin n → ℚ) : List (Fin n × ℕ) :=
  List.ofFn fun i => (i, ticket bits (weight i))

/-- The native integer floor agrees exactly with the specification
when the rational weight is cast to the reals. -/
theorem ticket_eq (bits : ℕ) (weight : ℚ) :
    ticket bits weight = ⌊(2 : ℝ) ^ bits * (weight : ℝ)⌋₊ := by
  rw [← Int.floor_toNat]
  have hc : (2 : ℝ) ^ bits * (weight : ℝ) = (((2 : ℚ) ^ bits * weight : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hc, Rat.floor_cast]
  rfl

theorem counts_eq {n : ℕ} (bits : ℕ) (weight : Fin n → ℚ) :
    counts bits weight = TicketClock.roundedCounts bits (fun i => (weight i : ℝ)) := by
  simp only [counts, TicketClock.roundedCounts, ticket_eq]

/-- The same native counts determine the gate emitter and the
success-block semantics. -/
noncomputable def success {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (bits : ℕ) (weight : Fin n → ℚ) (branch : Fin n → Matrix W W ℂ) : Matrix W W ℂ :=
  let P : Matrix (Fin (2 ^ bits) × W) W ℂ := TicketClock.prepared bits
  Pᴴ * TicketDecoder.controlledBlock bits (counts bits weight) branch * P

/-- Guard execution and downward-rounded counts give a contractive
success block. Its distance to the target is at most the certified
coefficient loss plus one ticket per retained mode. -/
theorem success_bound {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (bits : ℕ) (weight : Fin n → ℚ) (ideal loss : Fin n → ℝ) (branch : Fin n → Matrix W W ℂ)
    (hMass : ∑ i, ideal i ≤ 1)
    (h0 : ∀ i, 0 ≤ (weight i : ℝ)) (h1 : ∀ i, (weight i : ℝ) ≤ ideal i)
    (hLoss : ∀ i, ideal i - (weight i : ℝ) ≤ loss i) (hB : ∀ i, ‖branch i‖ ≤ 1) :
    ‖success bits weight branch‖ ≤ 1 ∧
      ‖success bits weight branch - ∑ i, (ideal i : ℂ) • branch i‖ ≤
        n * ((2 : ℝ) ^ bits)⁻¹ + ∑ i, loss i := by
  have hms : ∑ i, (weight i : ℝ) ≤ 1 := (Finset.sum_le_sum fun i _ => h1 i).trans hMass
  have hcap := TicketClock.rounded_capacity bits (fun i => (weight i : ℝ)) h0 hms
  dsimp only [success]
  rw [counts_eq, TicketDecoder.controlledBlock_eq bits _ branch hcap]
  refine ⟨TicketClock.weighted_block_norm bits _ branch hcap hB, ?_⟩
  have h0' := TicketClock.rounded_block bits (fun i => (weight i : ℝ)) branch h0 hms hB
  let R : Matrix W W ℂ := ∑ i, (weight i : ℂ) • branch i
  let S : Matrix W W ℂ := ∑ i, (ideal i : ℂ) • branch i
  have h1' : ‖R - S‖ ≤ ∑ i, loss i := by
    unfold R S
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_smul, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (h1 i)), neg_sub]
    exact (mul_le_of_le_one_right (sub_nonneg.2 (h1 i)) (hB i)).trans (hLoss i)
  rw [← sub_add_sub_cancel _ R S]
  exact (norm_add_le _ _).trans (add_le_add h0' h1')

/-- A signed label uses a public centered binary index, with no
evaluation of a real coefficient to choose its index. -/
def frequency (u J : ℕ) (i : Fin (CoarseTicket.supportCount u J)) : ℤ :=
  (i.val : ℤ) - (u * J : ℕ)

/-- Signed Fourier weights depend only on the label magnitude. -/
theorem signed_weight (gap : ℚ) (hg : 0 < gap) (piTerms n u m J : ℕ) (k : ℤ)
    (hbox : (gap : ℝ) / (2 * Real.pi) ≤ 1) (hterms : NativeWeights.EnoughTerms gap n u J k.natAbs) :
    let h := (gap : ℝ) / (2 * Real.pi)
    let w := (NativeWeights.weight gap piTerms n u m J k.natAbs : ℝ)
    0 ≤ w ∧ w ≤ SegmentProgram.branchWeight h u m J k ∧
      SegmentProgram.branchWeight h u m J k - w ≤
        (NativeWeights.weightLoss gap piTerms n u m J k.natAbs : ℝ) := by
  have h1 := NativeWeights.weight_le gap hg piTerms n u m J k.natAbs hbox hterms
  have h2 := NativeWeights.weightLoss_bound gap hg piTerms n u m J k.natAbs hbox hterms
  simpa only [SegmentProgram.branchWeight, Int.natAbs_natCast] using And.intro h1.1 (And.intro h1.2 h2)

end QuantumAlgorithmResearch.QlsParallelDepth.NativeTicket
