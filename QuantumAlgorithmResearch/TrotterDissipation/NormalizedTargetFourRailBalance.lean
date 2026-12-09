module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureDefs
import Qatlib.Concepts.ChannelTheory.TwirlChannel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flag balance in a correlated four-rail return

The difference of the two actual phase arms is invertible on payload
operators. On each rail block its Walsh coefficients identify the
signed imbalance of every payload Pauli, even when the seed choices
are correlated.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- The sign table for the payload Pauli action, also used for the
four rail signs after exchanging the two one-bit row labels. -/
@[expose] public def fourRailWalsh : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

/-- Phase-free Pauli representatives in identity, X, Z, XZ order. -/
@[expose] public def fourRailPauli (p : Fin 4) : Operator 2 :=
  ![1, !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -1; 1, 0]] p

private theorem walsh_zero (p : Fin 4) : fourRailWalsh p 0 = 1 := by
  fin_cases p <;> norm_num [fourRailWalsh]

private theorem walsh_orthogonal (i j : Fin 4) :
    (∑ d : Fin 4, fourRailWalsh i d * fourRailWalsh j d) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [fourRailWalsh, Fin.sum_univ_four]

private theorem walsh_injective_zero (z : Fin 4 → ℂ)
    (hz : ∀ d, (∑ p, fourRailWalsh p d * z p) = 0) (p : Fin 4) : z p = 0 := by
  have h : (∑ d : Fin 4, fourRailWalsh p d * (∑ q : Fin 4, fourRailWalsh q d * z q)) =
      4 * z p := by
    calc
      _ = ∑ q : Fin 4, (∑ d : Fin 4, fourRailWalsh p d * fourRailWalsh q d) * z q := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        simp only [walsh_orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hz, mul_zero, Finset.sum_const_zero] at h
  linear_combination -(1 / 4 : ℂ) * h

private theorem pauli_walsh_action (p q : Fin 4) :
    conjBranch (fourRailPauli p) (fourRailPauli q) =
      fourRailWalsh p q • fourRailPauli q := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourRailPauli, fourRailWalsh, conjBranch_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

private theorem pauli_nonzero (p : Fin 4) : fourRailPauli p ≠ 0 := by
  fin_cases p <;> intro h
  all_goals
    first
    | have he := congrArg (fun M : Operator 2 => M 0 0) h
      norm_num [fourRailPauli, Matrix.one_apply] at he
      done
    | have he := congrArg (fun M : Operator 2 => M 0 1) h
      norm_num [fourRailPauli] at he
      done

private theorem pauli_mixture_injective_zero (z : Fin 4 → ℂ)
    (h : ∀ W : Operator 2, (∑ p, z p • conjBranch (fourRailPauli p) W) = 0) :
    ∀ p, z p = 0 := by
  apply walsh_injective_zero z
  intro q
  have hq := h (fourRailPauli q)
  simp only [pauli_walsh_action, smul_smul, ← Finset.sum_smul] at hq
  have hcoef : (∑ p, z p * fourRailWalsh p q) = 0 :=
    (smul_eq_zero.mp hq).resolve_right (pauli_nonzero q)
  simpa only [mul_comm] using hcoef

/-- The diagonal phase arm. The other selector flag exchanges its
two diagonal weights. -/
@[expose] public def fourRailPhaseArm (a b : ℂ) (s : Bool) : Operator 2 :=
  Matrix.diagonal (fun i : Fin 2 => if s then (if i = 0 then b else a) else (if i = 0 then a else b))

/-- The difference of the two actual unframed phase-select branches. -/
@[expose] public noncomputable def fourRailArmDifference (a b : ℂ) :
    Operator 2 →ₗ[ℂ] Operator 2 :=
  conjBranch (fourRailPhaseArm a b false) - conjBranch (fourRailPhaseArm a b true)

private noncomputable def phaseGain (a b : ℂ) (i j : Fin 2) : ℂ :=
  (if i = 0 then a else b) * star (if j = 0 then a else b) -
    (if i = 0 then b else a) * star (if j = 0 then b else a)

private theorem phase_gain_apply (a b : ℂ) (W : Operator 2) (i j : Fin 2) :
    fourRailArmDifference a b W i j = phaseGain a b i j * W i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fourRailArmDifference, fourRailPhaseArm, phaseGain, LinearMap.sub_apply,
      conjBranch_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, Fin.sum_univ_two] <;> ring

/-- When the diagonal and off-diagonal phase contrasts are nonzero,
the two measured flags distinguish every payload matrix coordinate. -/
public theorem four_rail_arm_difference_surjective (a b : ℂ)
    (ha : a * star a - b * star b ≠ 0)
    (hb : a * star b - b * star a ≠ 0) :
    Function.Surjective (fourRailArmDifference a b) := by
  intro Y
  let W : Operator 2 := fun i j => Y i j / phaseGain a b i j
  refine ⟨W, ?_⟩
  apply Matrix.ext
  intro i j
  have hg : phaseGain a b i j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [phaseGain] <;>
      first | exact ha | exact hb | exact sub_ne_zero.mpr (sub_ne_zero.mp ha).symm |
        exact sub_ne_zero.mpr (sub_ne_zero.mp hb).symm
  rw [phase_gain_apply]
  change phaseGain a b i j * (Y i j / phaseGain a b i j) = _
  field_simp [hg] <;> ring

/-- The physical raw payload block after choosing the reported flag,
one payload Pauli, and one rail sign. The entries of w are the joint
seed weights, which may correlate all three choices. -/
@[expose] public noncomputable def fourRailReportedBlock
    (G : Fin 4 → Operator 2) (a b : ℂ) (w : Bool → Fin 4 → Fin 4 → ℂ)
    (s : Bool) (u v : Fin 4) (W : Operator 2) : Operator 2 :=
  ∑ p : Fin 4, ∑ r : Fin 4, (fourRailWalsh r u * fourRailWalsh r v) •
    (w false p r • conjBranch (fourRailPauli p)
      (G u * conjBranch (fourRailPhaseArm a b s) W * (G v)ᴴ) +
      w true p r • conjBranch (fourRailPauli p)
        (G u * conjBranch (fourRailPhaseArm a b (!s)) W * (G v)ᴴ))

private theorem four_rail_flag_difference (G : Fin 4 → Operator 2) (a b : ℂ)
    (w : Bool → Fin 4 → Fin 4 → ℂ) (d : Fin 4) (W : Operator 2) :
    fourRailReportedBlock G a b w false 0 d W - fourRailReportedBlock G a b w true 0 d W =
      ∑ p : Fin 4, (∑ r : Fin 4, fourRailWalsh r d * (w false p r - w true p r)) •
        conjBranch (fourRailPauli p) (G 0 * fourRailArmDifference a b W * (G d)ᴴ) := by
  simp only [fourRailReportedBlock, Bool.not_false, Bool.not_true, walsh_zero, one_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [fourRailArmDifference, LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul, map_sub]
  module

/-- Equal raw reported flags on the four reference-visible rail pairs
force the flag flip to be fair conditional on each pair of mask labels. -/
public theorem four_rail_equal_flags_force_balance
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u)) (a b : ℂ)
    (ha : a * star a - b * star b ≠ 0) (hb : a * star b - b * star a ≠ 0)
    (w : Bool → Fin 4 → Fin 4 → ℂ)
    (hEq : ∀ d W, fourRailReportedBlock G a b w false 0 d W =
      fourRailReportedBlock G a b w true 0 d W) :
    ∀ p r, w false p r = w true p r := by
  have hwalsh (d : Fin 4) : ∀ p, (∑ r, fourRailWalsh r d * (w false p r - w true p r)) = 0 := by
    apply pauli_mixture_injective_zero
    intro Y
    obtain ⟨W, hW⟩ := four_rail_arm_difference_surjective a b ha hb ((G 0)ᴴ * Y * G d)
    have hg : G 0 * fourRailArmDifference a b W * (G d)ᴴ = Y := by
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G 0) (G 0)ᴴ, (hG 0).2, Matrix.one_mul, (hG d).2, Matrix.mul_one]
    have h := four_rail_flag_difference G a b w d W
    rw [hEq d W, sub_self, hg] at h
    exact h.symm
  intro p r
  exact sub_eq_zero.mp (walsh_injective_zero (fun r => w false p r - w true p r)
    (fun d => hwalsh d p) r)

/-- Matrix coordinates on a four-rail carrier with a two-dimensional payload. -/
public abbrev fourRailBasis : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

/-- Reassemble the complete raw system flag. The carrier permutation
specifies which input block is routed to the requested output rails. -/
@[expose] public noncomputable def fourRailRawReturn
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4))
    (a b : ℂ) (w : Bool → Fin 4 → Fin 4 → ℂ) (s : Bool) (W : Operator 8) : Operator 8 :=
  fun i j =>
    let u := fourRailBasis.symm i
    let v := fourRailBasis.symm j
    fourRailReportedBlock G a b w s u.1 v.1
      (fun p q => W (fourRailBasis (pi.symm u.1, p)) (fourRailBasis (pi.symm v.1, q))) u.2 v.2

/-- Equal complete raw flag maps on the actual carrier rule out a
positive deterministic flip choice at any fixed pair of mask labels. -/
public theorem four_rail_raw_equal_flags_force_balance
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (ha : a * star a - b * star b ≠ 0) (hb : a * star b - b * star a ≠ 0)
    (w : Bool → Fin 4 → Fin 4 → ℂ)
    (hEq : ∀ W, fourRailRawReturn G pi a b w false W = fourRailRawReturn G pi a b w true W) :
    ∀ p r, w false p r = w true p r := by
  apply four_rail_equal_flags_force_balance G hG a b ha hb w
  intro d W
  let V : Operator 8 := fun i j => W (fourRailBasis.symm i).2 (fourRailBasis.symm j).2
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Operator 8 => M (fourRailBasis (0, i)) (fourRailBasis (d, j))) (hEq V)
  simpa only [fourRailRawReturn, V, Equiv.symm_apply_apply] using h

private theorem walsh_star (r d : Fin 4) : star (fourRailWalsh r d) = fourRailWalsh r d := by
  fin_cases r <;> fin_cases d <;> norm_num [fourRailWalsh]

/-- Apply the phase arm and rail-dependent gate before the payload Pauli. -/
@[expose] public noncomputable def fourRailPayloadWord (G : Fin 4 → Operator 2)
    (a b : ℂ) (p : Fin 4) (s : Bool) (u : Fin 4) : Operator 2 :=
  fourRailPauli p * (G u * fourRailPhaseArm a b s)

/-- A rail-routed matrix with one payload word on each crossing
and a Walsh sign on its output rail. -/
@[expose] public noncomputable def fourRailRoutedWord
    (pi : Equiv.Perm (Fin 4)) (Q : Fin 4 → Operator 2) (r : Fin 4) : Operator 8 :=
  fun x y =>
    let u := fourRailBasis.symm x
    let v := fourRailBasis.symm y
    if v.1 = pi.symm u.1 then fourRailWalsh r u.1 * Q u.1 u.2 v.2 else 0

/-- A routed word sandwiches the corresponding input block, with
exactly one Walsh sign from each output rail. -/
public theorem four_rail_routed_word_sandwich_entry
    (pi : Equiv.Perm (Fin 4)) (Q : Fin 4 → Operator 2) (r : Fin 4)
    (W : Operator 8) (u v : Fin 4) (i j : Fin 2) :
    let B : Operator 2 := fun k l => W (fourRailBasis (pi.symm u, k)) (fourRailBasis (pi.symm v, l))
    conjBranch (fourRailRoutedWord pi Q r) W (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
      (fourRailWalsh r u * fourRailWalsh r v) * (Q u * B * (Q v)ᴴ) i j := by
  intro B
  let L := fourRailRoutedWord pi Q r
  let block (x y : Fin 4) : Operator 2 := fun k l => W (fourRailBasis (x, k)) (fourRailBasis (y, l))
  have hL (x y : Fin 4) (k l : Fin 2) :
      L (fourRailBasis (x, k)) (fourRailBasis (y, l)) =
        if y = pi.symm x then fourRailWalsh r x * Q x k l else 0 := by
    simp only [L, fourRailRoutedWord, Equiv.symm_apply_apply]
  have hleft (x : Fin 4) (k : Fin 2) :
      (L * W) (fourRailBasis (u, i)) (fourRailBasis (x, k)) =
        fourRailWalsh r u * (Q u * block (pi.symm u) x) i k := by
    rw [Matrix.mul_apply, ← fourRailBasis.sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ y : Fin 4, if y = pi.symm u then fourRailWalsh r u *
          (Q u * block y x) i k else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = pi.symm u
        · subst y
          rw [ite_eq_left rfl, Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [hL, ite_eq_left rfl, mul_assoc] <;> rfl
        · simp [hL, hy]
      _ = _ := by simp
  change conjBranch L W _ _ = _
  rw [conjBranch_apply, Matrix.mul_apply, ← fourRailBasis.sum_comp, Fintype.sum_prod_type]
  calc
    _ = ∑ x : Fin 4, if x = pi.symm v then
          (fourRailWalsh r u * fourRailWalsh r v) *
            (Q u * block (pi.symm u) x * (Q v)ᴴ) i j else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = pi.symm v
      · subst x
        simp only [hleft, Matrix.conjTranspose_apply, hL, ite_eq_left rfl, ite_true, star_mul, walsh_star]
        rw [Matrix.mul_apply (M := Q u * block (pi.symm u) (pi.symm v)) (N := (Q v)ᴴ) (i := i) (k := j),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.conjTranspose_apply] <;> ring
      · simp [Matrix.conjTranspose_apply, hL, hx]
    _ = _ := by simp [block, B]

/-- One physical returned word. The original selector arm is followed
by the payload Pauli and the rail sign, with the prescribed rail permutation. -/
@[expose] public noncomputable def fourRailWord
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (s flip : Bool) (p r : Fin 4) : Operator 8 :=
  fourRailRoutedWord pi (fourRailPayloadWord G a b p (if flip then !s else s)) r

private theorem four_rail_word_sandwich_entry
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (s flip : Bool) (p r : Fin 4) (W : Operator 8) (u v : Fin 4) (i j : Fin 2) :
    let B : Operator 2 := fun k l => W (fourRailBasis (pi.symm u, k)) (fourRailBasis (pi.symm v, l))
    conjBranch (fourRailWord G pi a b s flip p r) W (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
      (fourRailWalsh r u * fourRailWalsh r v) *
        conjBranch (fourRailPauli p)
          (G u * conjBranch (fourRailPhaseArm a b (if flip then !s else s)) B * (G v)ᴴ) i j := by
  intro B
  rw [fourRailWord, four_rail_routed_word_sandwich_entry]
  rw [conjBranch_apply (fourRailPauli p),
    conjBranch_apply (fourRailPhaseArm a b (if flip then !s else s))]
  simp only [fourRailPayloadWord, Matrix.conjTranspose_mul]
  let P := fourRailPauli p
  let A := fourRailPhaseArm a b (if flip then !s else s)
  let H := G u
  let C := Aᴴ
  let D := (G v)ᴴ
  let E := Pᴴ
  have hAssoc : ((P * (H * A)) * B) * ((C * D) * E) =
      (P * ((H * ((A * B) * C)) * D)) * E := by
    calc
      _ = P * (H * (A * (B * (C * (D * E))))) := by
        rw [Matrix.mul_assoc C D E,
          Matrix.mul_assoc (P * (H * A)) B (C * (D * E)),
          Matrix.mul_assoc P (H * A) (B * (C * (D * E))),
          Matrix.mul_assoc H A (B * (C * (D * E)))]
      _ = _ := by
        symm
        rw [Matrix.mul_assoc P ((H * ((A * B) * C)) * D) E,
          Matrix.mul_assoc (H * ((A * B) * C)) D E,
          Matrix.mul_assoc H ((A * B) * C) (D * E),
          Matrix.mul_assoc (A * B) C (D * E),
          Matrix.mul_assoc A B (C * (D * E))]
  exact congrArg (fun M : Operator 2 => fourRailWalsh r u * fourRailWalsh r v * M i j) hAssoc

/-- The unnormalized flag from the actual finite weighted family
returned words. Real weights are used for its physical realization. -/
@[expose] public noncomputable def fourRailPaidFlag
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4))
    (a b : ℂ) (w : Bool → Fin 4 → Fin 4 → ℝ) (s : Bool) :
    Operator 8 →ₗ[ℂ] Operator 8 :=
  ∑ p : Fin 4, ∑ r : Fin 4,
    ((w false p r : ℂ) • conjBranch (fourRailWord G pi a b s false p r) +
      (w true p r : ℂ) • conjBranch (fourRailWord G pi a b s true p r))

/-- The finite family of physical sandwiches has the exact raw
formula used to identify flag-balance correlations. -/
public theorem four_rail_paid_flag_raw
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4))
    (a b : ℂ) (w : Bool → Fin 4 → Fin 4 → ℝ) (s : Bool) (W : Operator 8) :
    fourRailPaidFlag G pi a b w s W =
      fourRailRawReturn G pi a b (fun f p r => (w f p r : ℂ)) s W := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨u, i⟩, rfl⟩ := fourRailBasis.surjective x
  obtain ⟨⟨v, j⟩, rfl⟩ := fourRailBasis.surjective y
  simp only [fourRailPaidFlag, fourRailRawReturn, fourRailReportedBlock, Equiv.symm_apply_apply,
    LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  rw [four_rail_word_sandwich_entry, four_rail_word_sandwich_entry]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The two physical paid flags are a complete instrument once the
chosen finite source-and-return plan has total trace preservation. -/
@[expose] public noncomputable def fourRailPaidInstrument
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4))
    (a b : ℂ) (w : Bool → Fin 4 → Fin 4 → ℝ) (hw : ∀ f p r, 0 ≤ w f p r)
    (ht : ∀ W, Matrix.trace (∑ s : Bool, fourRailPaidFlag G pi a b w s W) = Matrix.trace W) :
    Instrument Bool 8 8 :=
  Instrument.ofBranches (fourRailPaidFlag G pi a b w) (by
    intro s
    unfold fourRailPaidFlag
    apply CompletelyPositive.sum
    intro p _
    apply CompletelyPositive.sum
    intro r _
    exact (completelyPositive_real_smul (completelyPositive_conjBranch _) (hw false p r)).add
      (completelyPositive_real_smul (completelyPositive_conjBranch _) (hw true p r))) ht

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
