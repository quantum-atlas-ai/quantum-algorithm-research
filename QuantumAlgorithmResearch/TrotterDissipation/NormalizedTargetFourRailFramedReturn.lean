module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailBalance
public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.SuccessReadoutRank
import Qatlib.Concepts.ChannelTheory.TwirlChannel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four fair bits for an exact rail-dependent payload return

One bit chooses the reported flag permutation and one chooses a payload
flip in the output rail's frame. The two remaining bits implement Walsh
dephasing between rails. Both measured flags have the same exact crossing
map, including on arbitrary finite reference extensions.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- Summing the two measured phase arms preserves the diagonal entries
and eliminates the off-diagonal entries in the payload basis. -/
public theorem four_rail_phase_arm_pair (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (B : Operator 2) :
    conjBranch (fourRailPhaseArm a b false) B + conjBranch (fourRailPhaseArm a b true) B =
      Matrix.diagonal (fun i => B i i) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourRailPhaseArm, conjBranch_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
    simp only [starRingEnd_apply] <;>
    first
    | linear_combination B 0 0 * hn
    | linear_combination B 0 1 * hc
    | linear_combination B 1 0 * hc
    | linear_combination B 1 1 * hn

private theorem payload_four_sum (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (B : Operator 2) :
    (conjBranch (fourRailPhaseArm a b false) B + conjBranch (fourRailPhaseArm a b true) B) +
      (conjBranch (fourRailPauli 1) (conjBranch (fourRailPhaseArm a b false) B) +
        conjBranch (fourRailPauli 1) (conjBranch (fourRailPhaseArm a b true) B)) =
      Matrix.trace B • (1 : Operator 2) := by
  rw [← map_add, four_rail_phase_arm_pair a b hn hc B]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourRailPauli, conjBranch_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private theorem rail_sign_sum (u v : Fin 4) :
    (∑ r : Fin 4, fourRailWalsh r u * fourRailWalsh r v) = if u = v then 4 else 0 := by
  fin_cases u <;> fin_cases v <;> norm_num [fourRailWalsh, Fin.sum_univ_four]

@[expose] public noncomputable def fourRailFramedPayload (G : Fin 4 → Operator 2) (a b : ℂ)
    (toggle s : Bool) (u : Fin 4) : Operator 2 :=
  G u * ((if toggle then fourRailPauli 1 else 1) * fourRailPhaseArm a b s)

/-- The actual average of the sixteen routed words. For each rail
sign, the two measured arms appear once for each optional return flip. -/
@[expose] public noncomputable def fourRailFramedFlag
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4)) (a b : ℂ) (s : Bool) :
    Operator 8 →ₗ[ℂ] Operator 8 :=
  ∑ r : Fin 4, ((1 / 16 : ℝ) : ℂ) •
    ((conjBranch (fourRailRoutedWord pi (fourRailFramedPayload G a b false s) r) +
        conjBranch (fourRailRoutedWord pi (fourRailFramedPayload G a b false (!s)) r)) +
      (conjBranch (fourRailRoutedWord pi (fourRailFramedPayload G a b true s) r) +
        conjBranch (fourRailRoutedWord pi (fourRailFramedPayload G a b true (!s)) r)))

private theorem framed_pair (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (a b : ℂ) (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (u : Fin 4) (B : Operator 2) :
    (conjBranch (fourRailFramedPayload G a b false false u) B +
        conjBranch (fourRailFramedPayload G a b false true u) B) +
      (conjBranch (fourRailFramedPayload G a b true false u) B +
        conjBranch (fourRailFramedPayload G a b true true u) B) =
      Matrix.trace B • (1 : Operator 2) := by
  have hplain (s : Bool) :
      conjBranch (fourRailFramedPayload G a b false s u) B =
        G u * conjBranch (fourRailPhaseArm a b s) B * (G u)ᴴ := by
    simp only [fourRailFramedPayload, Bool.false_eq_true, if_false, Matrix.one_mul, conjBranch_apply,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hflip (s : Bool) :
      conjBranch (fourRailFramedPayload G a b true s u) B =
        G u * conjBranch (fourRailPauli 1) (conjBranch (fourRailPhaseArm a b s) B) * (G u)ᴴ := by
    simp only [fourRailFramedPayload, if_true, conjBranch_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [hplain, hflip, ← Matrix.add_mul, ← Matrix.mul_add]
  rw [payload_four_sum a b hn hc B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hG u).2]

/-- In either paid flag the cross-rail coherences vanish. A diagonal
rail block is replaced by its trace times one quarter of the payload identity. -/
public theorem four_rail_framed_flag_entry
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (s : Bool) (W : Operator 8) (u v : Fin 4) (i j : Fin 2) :
    fourRailFramedFlag G pi a b s W (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
      if u = v then (1 / 4 : ℂ) *
        (∑ k : Fin 2, W (fourRailBasis (pi.symm u, k)) (fourRailBasis (pi.symm u, k))) *
        (1 : Operator 2) i j else 0 := by
  let B : Operator 2 := fun k l =>
    W (fourRailBasis (pi.symm u, k)) (fourRailBasis (pi.symm v, l))
  let entry (toggle flag : Bool) :=
    (fourRailFramedPayload G a b toggle flag u * B * (fourRailFramedPayload G a b toggle flag v)ᴴ) i j
  have hsum : fourRailFramedFlag G pi a b s W (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
      (∑ r : Fin 4, fourRailWalsh r u * fourRailWalsh r v) *
        (((1 / 16 : ℝ) : ℂ) *
          ((entry false false + entry false true) + (entry true false + entry true true))) := by
    simp only [fourRailFramedFlag, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    simp only [four_rail_routed_word_sandwich_entry]
    cases s <;> simp only [Bool.not_false, Bool.not_true, entry, B] <;> ring
  rw [hsum, rail_sign_sum]
  by_cases h : u = v
  · subst v
    have hp : (entry false false + entry false true) + (entry true false + entry true true) =
        Matrix.trace B * (1 : Operator 2) i j := by
      have h := congrArg (fun M : Operator 2 => M i j) (framed_pair G hG a b hn hc u B)
      simpa only [entry, conjBranch_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
    simp only [hp, if_pos rfl]
    norm_num [Matrix.trace, Matrix.diag, B] <;> ring
  · simp [h]

/-- Either exact paid flag has half the trace of the supplied system input. -/
public theorem four_rail_framed_flag_trace
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (s : Bool) (W : Operator 8) :
    Matrix.trace (fourRailFramedFlag G pi a b s W) = (1 / 2 : ℂ) * Matrix.trace W := by
  let f : Fin 4 → ℂ := fun u => ∑ k : Fin 2, W (fourRailBasis (u, k)) (fourRailBasis (u, k))
  have htrace : (∑ u, f (pi.symm u)) = Matrix.trace W := by
    calc
      _ = ∑ u, f u := pi.symm.sum_comp f
      _ = _ := by
        rw [Matrix.trace, ← fourRailBasis.sum_comp, Fintype.sum_prod_type] <;> rfl
  calc
    Matrix.trace (fourRailFramedFlag G pi a b s W) =
        ∑ u : Fin 4, ∑ i : Fin 2,
          fourRailFramedFlag G pi a b s W (fourRailBasis (u, i)) (fourRailBasis (u, i)) := by
      rw [Matrix.trace, ← fourRailBasis.sum_comp, Fintype.sum_prod_type] <;> rfl
    _ = (1 / 2 : ℂ) * (∑ u, f (pi.symm u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [four_rail_framed_flag_entry G hG pi a b hn hc, if_true]
      norm_num [Fin.sum_univ_two, f, Matrix.one_apply] <;> ring
    _ = _ := by rw [htrace]

/-- The sixteen physical path choices, with both original readouts
accounted for, form a complete CP instrument. -/
@[expose] public noncomputable def fourRailFramedInstrument
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) :
    Instrument Bool 8 8 :=
  Instrument.ofBranches (fourRailFramedFlag G pi a b)
    (by
      intro s
      unfold fourRailFramedFlag
      apply CompletelyPositive.sum
      intro r _
      apply completelyPositive_real_smul _ (show (0 : ℝ) ≤ 1 / 16 by norm_num)
      exact ((completelyPositive_conjBranch _).add (completelyPositive_conjBranch _)).add
        ((completelyPositive_conjBranch _).add (completelyPositive_conjBranch _)))
    (by
      intro W
      rw [Fintype.sum_bool, Matrix.trace_add,
        four_rail_framed_flag_trace G hG pi a b hn hc,
        four_rail_framed_flag_trace G hG pi a b hn hc]
      ring)

/-- Forgetting the sampled words leaves exactly the same raw operator
for both flags on every reference-extended input. -/
public theorem four_rail_framed_reference_flags_eq
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (r : ℕ) (W : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ) :
    let I := fourRailFramedInstrument G hG pi a b hn hc
    ChannelAmplification (I.branch false) r W = ChannelAmplification (I.branch true) r W := by
  have he : fourRailFramedFlag G pi a b false = fourRailFramedFlag G pi a b true := by
    apply LinearMap.ext
    intro V
    apply Matrix.ext
    intro x y
    obtain ⟨⟨u, i⟩, rfl⟩ := fourRailBasis.surjective x
    obtain ⟨⟨v, j⟩, rfl⟩ := fourRailBasis.surjective y
    rw [four_rail_framed_flag_entry G hG pi a b hn hc,
      four_rail_framed_flag_entry G hG pi a b hn hc]
  change ChannelAmplification (fourRailFramedFlag G pi a b false) r W =
    ChannelAmplification (fourRailFramedFlag G pi a b true) r W
  rw [he]

/-- Every finite, untouched reference has exactly the same half-trace
identity, even when the supplied operator has cross-reference coherences. -/
public theorem four_rail_framed_reference_trace
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (s : Bool) (r : ℕ) (W : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ) :
    let I := fourRailFramedInstrument G hG pi a b hn hc
    Matrix.trace (ChannelAmplification (I.branch s) r W) = (1 / 2 : ℂ) * Matrix.trace W := by
  change Matrix.trace (ChannelAmplification (fourRailFramedFlag G pi a b s) r W) = _
  simp only [Matrix.trace, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact four_rail_framed_flag_trace G hG pi a b hn hc s (fun k l => W (i, k) (i, l))

private theorem routed_matrix_unit_sum (pi : Equiv.Perm (Fin 4))
    (a c u : Fin 4) (i k : Fin 2) :
    (∑ q : Fin 2, matrixUnit (fourRailBasis (a, i)) (fourRailBasis (c, k))
      (fourRailBasis (pi.symm u, q)) (fourRailBasis (pi.symm u, q))) =
      if a = pi.symm u ∧ c = pi.symm u ∧ i = k then (1 : ℂ) else 0 := by
  have empty01 : Finset.univ.filter (fun q : Fin 2 => q = 0 ∧ q = 1) = ∅ := by
    ext q
    fin_cases q <;> simp
  have empty10 : Finset.univ.filter (fun q : Fin 2 => q = 1 ∧ q = 0) = ∅ := by
    simpa only [and_comm] using empty01
  fin_cases i <;> fin_cases k <;>
    by_cases ha : a = pi.symm u <;> by_cases hc : c = pi.symm u <;>
    simp [matrixUnit, Matrix.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      Fin.sum_univ_two, ha, hc, eq_comm, empty01, empty10]

/-- The paid flag's Choi matrix is one quarter of the projection
onto the crossing input-output coordinates for the chosen rail route. -/
public theorem four_rail_framed_choi
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) (s : Bool) :
    ChoiMatrix ((fourRailFramedInstrument G hG pi a b hn hc).branch s) =
      Matrix.diagonal (fun p : Fin 8 × Fin 8 =>
        if (fourRailBasis.symm p.1).1 = pi.symm (fourRailBasis.symm p.2).1 then
          (1 / 4 : ℂ) else 0) := by
  apply Matrix.ext
  rintro ⟨x, y⟩ ⟨x', y'⟩
  obtain ⟨⟨v, i⟩, rfl⟩ := fourRailBasis.surjective x
  obtain ⟨⟨u, j⟩, rfl⟩ := fourRailBasis.surjective y
  obtain ⟨⟨v', k⟩, rfl⟩ := fourRailBasis.surjective x'
  obtain ⟨⟨u', l⟩, rfl⟩ := fourRailBasis.surjective y'
  change fourRailFramedFlag G pi a b s (matrixUnit (fourRailBasis (v, i)) (fourRailBasis (v', k)))
    (fourRailBasis (u, j)) (fourRailBasis (u', l)) = _
  rw [four_rail_framed_flag_entry G hG pi a b hn hc, routed_matrix_unit_sum]
  simp only [Matrix.diagonal_apply, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases huu : u = u'
  · subst u'
    by_cases hv : v = pi.symm u
    · subst v
      by_cases hv' : v' = pi.symm u
      · subst v'
        by_cases hi : i = k <;> by_cases hj : j = l <;>
          simp [hi, hj, Matrix.one_apply]
      · simp [hv', Ne.symm hv']
    · simp [hv]
  · simp [huu]

private def crossingEquiv (pi : Equiv.Perm (Fin 4)) :
    {p : Fin 8 × Fin 8 // (fourRailBasis.symm p.1).1 = pi.symm (fourRailBasis.symm p.2).1} ≃
      Fin 4 × Fin 2 × Fin 2 where
  toFun p := ((fourRailBasis.symm p.1.2).1,
    (fourRailBasis.symm p.1.1).2, (fourRailBasis.symm p.1.2).2)
  invFun p := ⟨(fourRailBasis (pi.symm p.1, p.2.1), fourRailBasis (p.1, p.2.2)), by simp⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · change fourRailBasis
        (pi.symm (fourRailBasis.symm y).1, (fourRailBasis.symm x).2) = x
      change (fourRailBasis.symm x).1 = pi.symm (fourRailBasis.symm y).1 at h
      rw [← h, Prod.eta, Equiv.apply_symm_apply]
    · exact fourRailBasis.apply_symm_apply y
  right_inv := by rintro ⟨u, i, j⟩; simp

/-- The measured instrument requires sixteen independent Kraus
coordinates in either flag. -/
public theorem four_rail_framed_choi_rank
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) (s : Bool) :
    (ChoiMatrix ((fourRailFramedInstrument G hG pi a b hn hc).branch s)).rank = 16 := by
  classical
  rw [four_rail_framed_choi G hG pi a b hn hc s, Matrix.rank_diagonal]
  let support : Fin 8 × Fin 8 → Prop :=
    fun p => (fourRailBasis.symm p.1).1 = pi.symm (fourRailBasis.symm p.2).1
  let w : Fin 8 × Fin 8 → ℂ := fun p => if support p then 1 / 4 else 0
  have h (p : Fin 8 × Fin 8) : w p ≠ 0 ↔ support p := by
    by_cases hp : support p <;> simp [w, hp] <;> norm_num
  exact (Fintype.card_congr (Equiv.subtypeEquivRight h)).trans
    ((Fintype.card_congr (crossingEquiv pi)).trans (by simp))

/-- Any exact realization of one returned flag by a finite family
with one Kraus operator per label needs at least sixteen labels. -/
public theorem four_rail_framed_needs_sixteen_labels {L : Type*} [Fintype L]
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) (s : Bool)
    (K : L → Operator 8)
    (hK : ∀ W, (fourRailFramedInstrument G hG pi a b hn hc).branch s W =
      ∑ k, K k * W * (K k)ᴴ) :
    16 ≤ Fintype.card L := by
  rw [← four_rail_framed_choi_rank G hG pi a b hn hc s]
  exact choi_rank_le_successKraus_count _ K hK

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
