module

import QuantumAlgorithmResearch.Concepts.QuantumCircuit.SuccessReadoutRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetTwirlRankRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators

private abbrev JumpLabel (l m : ℕ) := Fin 2 ⊕ (Fin m × Fin l)

private abbrev sectorIndex (l m : ℕ) : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv

private def acceptedKraus (l m : ℕ) (a b d g : ℂ) :
    JumpLabel l m → Operator (l + m)
  | Sum.inl k =>
    Matrix.diagonal (fun i => if k = 0 then
      Sum.elim (fun _ => d) (fun _ => a) ((sectorIndex l m).symm i)
      else Sum.elim (fun _ => b) (fun _ => 0) ((sectorIndex l m).symm i))
  | Sum.inr ji => Matrix.single (sectorIndex l m (Sum.inr ji.1))
      (sectorIndex l m (Sum.inl ji.2)) g

private def completeJumpFamily (l m : ℕ) (a b d g : ℂ) (F : Operator (l + m)) :
    Option (JumpLabel l m) → Operator (l + m) :=
  fun o => o.elim F (acceptedKraus l m a b d g)

private noncomputable def jumpInstrument (l m : ℕ) (a b d g : ℂ) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1) :
    Instrument Bool (l + m) (l + m) :=
  (Instrument.ofKraus (completeJumpFamily l m a b d g F) hF).coarsen Option.isSome

private theorem jump_instrument_accepted_sum (l m : ℕ) (a b d g : ℂ) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1)
    (X : Operator (l + m)) :
    let K := acceptedKraus l m a b d g
    (jumpInstrument l m a b d g F hF).branch true X = ∑ o, K o * X * (K o)ᴴ := by
  simp only [jumpInstrument, Instrument.coarsen, LinearMap.sum_apply, Finset.sum_filter]
  rw [Fintype.sum_option]
  simp [completeJumpFamily]

/-- The actual accepted family gives the two-diagonal-label upper
bound, including when some jump amplitudes vanish. -/
theorem public_jump_readout_upper
    (l m : ℕ) (a b d g : ℂ) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1) :
    (ChoiMatrix ((jumpInstrument l m a b d g F hF).branch true)).rank ≤ 2 + m * l := by
  simpa only [JumpLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
    choi_rank_le_successKraus_count _ (acceptedKraus l m a b d g)
      (jump_instrument_accepted_sum l m a b d g F hF)

/-- Nonzero jump amplitudes force one exact accepted Kraus coordinate
per ordered low-input and high-output pair. -/
theorem public_jump_readout_lower {A : Type} [Fintype A]
    (l m : ℕ) (a b d g : ℂ) (hg : g ≠ 0) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1)
    (K : A → Operator (l + m))
    (hK : ∀ X, (jumpInstrument l m a b d g F hF).branch true X = ∑ o, K o * X * (K o)ᴴ) :
    l * m ≤ Fintype.card A := by
  classical
  let V := successKrausColumns (acceptedKraus l m a b d g)
  let pick : Fin m × Fin l → Fin (l + m) × Fin (l + m) :=
    fun p => (sectorIndex l m (Sum.inl p.2), sectorIndex l m (Sum.inr p.1))
  let col : Fin m × Fin l → JumpLabel l m := Sum.inr
  have hd : V.submatrix pick col = Matrix.diagonal (fun _ : Fin m × Fin l => g) := by
    apply Matrix.ext
    rintro ⟨j, i⟩ ⟨j', i'⟩
    by_cases hj : j = j' <;> by_cases hi : i = i' <;>
      simp [V, pick, col, successKrausColumns, acceptedKraus, Matrix.submatrix_apply,
        eq_comm, hj, hi]
  have hr : (Matrix.diagonal (fun _ : Fin m × Fin l => g)).rank = m * l := by
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ : Fin m × Fin l => hg))).trans (by simp)
  have hlo := Matrix.rank_submatrix_le V pick col
  rw [hd, hr] at hlo
  have he := choi_rank_eq_successKraus_columns_rank _ (acceptedKraus l m a b d g)
    (jump_instrument_accepted_sum l m a b d g F hF)
  change _ = V.rank at he
  rw [← he, mul_comm m l] at hlo
  exact hlo.trans (choi_rank_le_successKraus_count _ K hK)

/-- Positive carrier dimensions and nonzero independent diagonal and
jump arms force all accepted coordinates of the Public instrument. -/
theorem public_jump_readout_full_rank
    (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (a b d g : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1) :
    (ChoiMatrix ((jumpInstrument l m a b d g F hF).branch true)).rank = 2 + m * l := by
  classical
  let f := sectorIndex l m
  let low := f (Sum.inl (⟨0, hl⟩ : Fin l))
  let high := f (Sum.inr (⟨0, hm⟩ : Fin m))
  let V := successKrausColumns (acceptedKraus l m a b d g)
  let pick : JumpLabel l m → Fin (l + m) × Fin (l + m) :=
    fun o => match o with
      | Sum.inl k => if k = 0 then (high, high) else (low, low)
      | Sum.inr p => (f (Sum.inl p.2), f (Sum.inr p.1))
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; d, b]
  let J := Matrix.diagonal (fun _ : Fin m × Fin l => g)
  let W : Matrix (JumpLabel l m) (JumpLabel l m) ℂ := V.submatrix pick id
  have hW : W = Matrix.fromBlocks B 0 0 J := by
    apply Matrix.ext
    rintro (i | ⟨j,i⟩) (k | ⟨j',i'⟩)
    · fin_cases i <;> fin_cases k <;>
        simp [W, V, pick, B, f, low, high, successKrausColumns, acceptedKraus,
          Matrix.submatrix_apply,
          -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · fin_cases i <;>
        simp [W, V, pick, f, low, high, successKrausColumns, acceptedKraus,
          Matrix.submatrix_apply,
          -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · fin_cases k <;>
        simp [W, V, pick, f, successKrausColumns, acceptedKraus,
          Matrix.submatrix_apply,
          -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · by_cases hj : j = j' <;> by_cases hi : i = i' <;>
        simp [W, V, pick, J, f, hj, hi, eq_comm, successKrausColumns, acceptedKraus,
          Matrix.submatrix_apply]
  have hdet : W.det ≠ 0 := by
    rw [hW, Matrix.det_fromBlocks_zero₂₁]
    change B.det * J.det ≠ 0
    dsimp only [B, J]
    rw [Matrix.det_fin_two_of, Matrix.det_diagonal, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero ha hb) (Finset.prod_ne_zero_iff.mpr fun _ _ => hg)
  have hRank :
      (ChoiMatrix ((jumpInstrument l m a b d g F hF).branch true)).rank = V.rank :=
    choi_rank_eq_successKraus_columns_rank _ _
      (jump_instrument_accepted_sum l m a b d g F hF)
  apply le_antisymm
  · exact public_jump_readout_upper l m a b d g F hF
  · have hle : W.rank ≤ V.rank := Matrix.rank_submatrix_le V pick id
    rw [Matrix.rank_of_det_ne_zero hdet, ← hRank] at hle
    simpa only [JumpLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hle

/-- A pure-ancilla implementation of the same exact successful map
uses every accepted coordinate plus a coordinate for rejection. -/
theorem public_jump_workspace_dimension_lower
    (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (a b d g : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (F : Operator (l + m))
    (hF : (∑ o, (completeJumpFamily l m a b d g F o)ᴴ * completeJumpFamily l m a b d g F o) = 1)
    {M : ℕ} (U : Matrix (Fin M × Fin (l + m)) (Fin M × Fin (l + m)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin (l + m)) ℂ)
    (seed : Fin M) (accept : Fin M → Bool) (reject : Fin M) (hr : accept reject = false)
    (hExact : ((readoutInstrument U hU seed).coarsen accept).branch true =
      (jumpInstrument l m a b d g F hF).branch true) : 2 + m * l + 1 ≤ M := by
  have h := choi_rank_add_one_le_physical_readout U hU seed accept reject hr
  rw [hExact, public_jump_readout_full_rank l m hl hm a b d g ha hb hg F hF] at h
  exact h

run_cmd do
  for target in [``public_jump_readout_upper, ``public_jump_readout_lower,
      ``public_jump_readout_full_rank, ``public_jump_workspace_dimension_lower] do
    for axiomName in ← Lean.collectAxioms target do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{target} uses {axiomName}"

end Qatlib.Tests.NormalizedTargetTwirlRankRegression
