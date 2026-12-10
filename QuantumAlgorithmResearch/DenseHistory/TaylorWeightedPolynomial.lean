import QuantumAlgorithmResearch.DenseHistory.TaylorReferenceLCU
import QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-!
Specialize the actual reference-PREPARE / actual SELECT / reference-inverse
corner to the emitted TaylorLengthWeights table. Equal positive and negative
padding masses cancel after evaluating the two actual raw length sectors.
All zero-padded extra length labels have zero reference mass.

This is only the exact reference sandwich, not an ideal-support assertion
about the finite approximate PREPARE word.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorWeightedPolynomial

open Matrix
open TaylorStageAction TaylorRoutedStage TaylorReferenceLCU TaylorPrefixMasses
open TaylorFlagPhases TaylorFreshCorner
open scoped Classical BigOperators

abbrev lengthTable (p Q K : ℕ) : List ℕ := (TaylorLengthWeights.produce p Q K).weights

/-- The actual raw SELECT sector, including invalid overflow labels. -/
noncomputable def rawSector {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (ζ : ℂ) (B : Matrix I I ℂ) (l : ℕ) : Matrix I I ℂ :=
  (if decide (l=K+2) then (-1:ℂ) else 1) •
    (ζ ^ (selectedSlots K l).length • B ^ (selectedSlots K l).length)

theorem rawSector_active {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (ζ : ℂ) (B : Matrix I I ℂ) (l : ℕ) (hl : l ≤ K) :
    rawSector K ζ B l = ζ^l • B^l := by
  have hn : l ≠ K+2 := by omega
  simp only [rawSector, selectedSlots_length_of_le K l hl, hn, decide_false,
    Bool.false_eq_true, if_false, one_smul]

theorem rawSector_first_pad {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (ζ : ℂ) (B : Matrix I I ℂ) : rawSector K ζ B (K+1) = 1 := by
  simp [rawSector, selectedSlots_overflow K (K+1) (by omega)]

theorem rawSector_second_pad {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (ζ : ℂ) (B : Matrix I I ℂ) : rawSector K ζ B (K+2) = -1 := by
  simp [rawSector, selectedSlots_overflow K (K+2) (by omega)]

/-- Width is derived from the actual returned table, so both pads fit without wrap. -/
theorem table_covers (p Q K : ℕ) : K+3 ≤ 2 ^ width (lengthTable p Q K) := by
  simpa only [lengthTable, TaylorLengthWeights.produce_length] using
    width_covers (lengthTable p Q K)

theorem table_sum_pos (p Q K : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    0 < (lengthTable p Q K).sum := by
  rw [TaylorLengthWeights.produce_sum_eq_denominator p Q K hQ
    (TaylorLengthWeights.ratio_range p Q hQ hp).2]
  exact TaylorLengthWeights.denominator_pos p Q K hQ

/-- Reference mass beyond the actual K+3 table is exactly zero. -/
theorem table_tail_zero (p Q K l : ℕ) (hl : K+3 ≤ l) :
    (lengthTable p Q K).getD l 0 = 0 := by
  apply List.getD_eq_default
  simpa only [lengthTable, TaylorLengthWeights.produce_length] using hl

private theorem active_probability_complex (p Q K : ℕ) (l : Fin (K+1))
    (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    ((((lengthTable p Q K).getD l.val 0 : ℝ)/((lengthTable p Q K).sum:ℝ)) : ℂ) =
      ((p:ℂ)/Q)^l.val / (2*(l.val.factorial:ℂ)) := by
  rw [TaylorLengthWeights.produce_sum_eq_denominator p Q K hQ
    (TaylorLengthWeights.ratio_range p Q hQ hp).2]
  have hr :
      (((lengthTable p Q K).getD l.val 0 : ℝ)/
        ((TaylorLengthWeights.produce p Q K).denominator:ℝ)) =
        ((p:ℝ)/Q)^l.val / (2*(l.val.factorial:ℝ)) := by
    simpa only [lengthTable, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_ofNat] using
      congrArg (fun z : ℚ => (z:ℝ))
        (TaylorLengthWeights.produce_active_probability p Q K l hQ)
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg (fun z : ℝ => (z:ℂ)) hr

/-- Natural-range sum over the entire real width: no extra label is dropped
without checking its actual getD mass. The two actual pads cancel exactly. -/
theorem probability_sum_range {I : Type*} [Fintype I] [DecidableEq I]
    (p Q K : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q)
    (ζ : ℂ) (B : Matrix I I ℂ) :
    (∑ l ∈ Finset.range (2 ^ width (lengthTable p Q K)),
      (((((lengthTable p Q K).getD l 0 : ℝ)/((lengthTable p Q K).sum:ℝ)) : ℂ)) •
        rawSector K ζ B l) =
      (1/2:ℂ) • ∑ l : Fin (K+1),
        (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) • (ζ^l.val • B^l.val) := by
  let term : ℕ → Matrix I I ℂ := fun l =>
    (((((lengthTable p Q K).getD l 0 : ℝ)/((lengthTable p Q K).sum:ℝ)) : ℂ)) •
      rawSector K ζ B l
  have htruncate : (∑ l ∈ Finset.range (2 ^ width (lengthTable p Q K)), term l) =
      ∑ l ∈ Finset.range (K+3), term l := by
    apply (Finset.sum_subset (Finset.range_mono (table_covers p Q K)) ?_).symm
    intro l _ hl
    have hz := table_tail_zero p Q K l (by simpa only [Finset.mem_range, not_lt] using hl)
    simp only [term, hz, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul]
  have hpads : term (K+1)+term (K+2) = 0 := by
    dsimp only [term]
    rw [rawSector_first_pad, rawSector_second_pad,
      TaylorLengthWeights.produce_padding_first, TaylorLengthWeights.produce_padding_second]
    simp
  change (∑ l ∈ Finset.range (2 ^ width (lengthTable p Q K)), term l) = _
  rw [htruncate, show K+3 = (K+1)+1+1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ]
  rw [add_assoc, hpads, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change _ = (1/2:ℂ) •
    ((((p:ℂ)/Q)^l.val/(l.val.factorial:ℂ)) • (ζ^l.val • B^l.val))
  dsimp only [term]
  rw [active_probability_complex p Q K l hQ hp,
    rawSector_active K ζ B l.val (by have := l.isLt; omega)]
  have hscale : ((p:ℂ)/Q)^l.val / (2*(l.val.factorial:ℂ)) =
      (1/2:ℂ) * (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  calc
    (((p:ℂ)/Q)^l.val / (2*(l.val.factorial:ℂ))) • (ζ^l.val • B^l.val) =
        ((1/2:ℂ) * (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ))) •
          (ζ^l.val • B^l.val) := congrArg (fun c : ℂ => c • (ζ^l.val • B^l.val)) hscale
    _ = (1/2:ℂ) •
        ((((p:ℂ)/Q)^l.val/(l.val.factorial:ℂ)) • (ζ^l.val • B^l.val)) :=
      (smul_smul _ _ _).symm

theorem probability_sum {I : Type*} [Fintype I] [DecidableEq I]
    (p Q K : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q)
    (ζ : ℂ) (B : Matrix I I ℂ) :
    (∑ l : Fin (2 ^ width (lengthTable p Q K)),
      (((((lengthTable p Q K).getD l.val 0 : ℝ)/((lengthTable p Q K).sum:ℝ)) : ℂ)) •
        rawSector K ζ B l.val) =
      (1/2:ℂ) • ∑ l : Fin (K+1),
        (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) • (ζ^l.val • B^l.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ =>
    (((((lengthTable p Q K).getD l 0 : ℝ)/((lengthTable p Q K).sum:ℝ)) : ℂ)) •
      rawSector K ζ B l) (2 ^ width (lengthTable p Q K))]
  exact probability_sum_range p Q K hQ hp ζ B

/-- The same actual referenceSteps sandwich encodes one half of the Taylor
polynomial of the supplied original single-slot corner. Only the original
paid fixed-port source is supplied; there is no assumed SELECT or P-state law. -/
theorem reference_half_taylor (p Q K a n : ℕ) (hQpos : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (lengthTable p Q K)) K a n)
      (Physical (width (lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K,
      Qsrc = portOracle (width (lengthTable p Q K)) K a n ⟨0,hK⟩ V) (seed : Reg a) :
    compress (initialFrame (lengthTable p Q K) K a n seed)
      ((referenceMatrix (lengthTable p Q K) K a n)ᴴ *
        evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width (lengthTable p Q K)) K a n τ)) *
        referenceMatrix (lengthTable p Q K) K a n)
      (initialFrame (lengthTable p Q K) K a n seed) =
      (1/2:ℂ) • ∑ l : Fin (K+1),
        (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) •
          (zeta (negativeTime τ)^l.val •
            (compress (encodingFiber seed) V (encodingFiber seed))^l.val) := by
  rw [reference_polynomial_corner (lengthTable p Q K) K a n τ V Qsrc hsrc
    (table_sum_pos p Q K hQpos hp) seed]
  exact probability_sum p Q K hQpos hp (zeta (negativeTime τ))
    (compress (encodingFiber seed) V (encodingFiber seed))

/-- At K=0 there is no paid port. The real length-2 negative pad still
executes, and the exact reference sandwich is I/2. -/
theorem reference_zero_order (p Q a n : ℕ) (hQpos : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (lengthTable p Q 0)) 0 a n)
      (Physical (width (lengthTable p Q 0)) 0 a n) ℂ) (seed : Reg a) :
    compress (initialFrame (lengthTable p Q 0) 0 a n seed)
      ((referenceMatrix (lengthTable p Q 0) 0 a n)ᴴ *
        evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width (lengthTable p Q 0)) 0 a n τ)) *
        referenceMatrix (lengthTable p Q 0) 0 a n)
      (initialFrame (lengthTable p Q 0) 0 a n seed) =
      (1/2:ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  simpa using reference_half_taylor p Q 0 a n hQpos hp τ V Qsrc
    (fun hK => False.elim (by omega)) seed

end QuantumAlgorithmResearch.DenseHistory.TaylorWeightedPolynomial
