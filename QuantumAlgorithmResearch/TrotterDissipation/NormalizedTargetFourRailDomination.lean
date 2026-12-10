module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetChoiDomination
public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailFramedReturn
public import Qatlib.Concepts.ChannelTheory.TwirlChannel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Choi domination and precision of the four-rail LCHS return

The original selector arm and the paid sixteen-word flag have the same
crossing support. The exact domination threshold bounds conditional
error for the actual mixture of direct and returned execution.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

@[expose] public noncomputable def fourRailMeasuredArm
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4)) (a b : ℂ) (s : Bool) : Operator 8 :=
  fourRailRoutedWord pi (fun u => G u * fourRailPhaseArm a b s) 0

/-- The original flag-zero arm, with its rail route and
output frames applied and with no additional random return. -/
@[expose] public noncomputable def fourRailOriginalPhase
    (G : Fin 4 → Operator 2) (pi : Equiv.Perm (Fin 4)) (a b : ℂ) : Operator 8 :=
  fourRailMeasuredArm G pi a b false

/-- An entry of the actual original flag is the routed payload arm on
the crossing rail, with zero entries off that crossing. -/
public theorem four_rail_original_phase_entry
    (G : Fin 4 → Operator 2) (π : Equiv.Perm (Fin 4)) (a b : ℂ)
    (u v : Fin 4) (i j : Fin 2) :
    fourRailOriginalPhase G π a b (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
      if v = π.symm u then
        fourRailWalsh 0 u * (G u * fourRailPhaseArm a b false) i j else 0 := by
  simp only [fourRailOriginalPhase, fourRailMeasuredArm, fourRailRoutedWord,
    Equiv.symm_apply_apply]

private theorem four_rail_original_trace_total
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (W : Operator 8) :
    Matrix.trace (conjBranch (fourRailMeasuredArm G pi a b false) W +
      conjBranch (fourRailMeasuredArm G pi a b true) W) = Matrix.trace W := by
  let B (u : Fin 4) : Operator 2 :=
    fun i j => W (fourRailBasis (pi.symm u, i)) (fourRailBasis (pi.symm u, j))
  let f (u : Fin 4) : ℂ := ∑ i : Fin 2, W (fourRailBasis (u, i)) (fourRailBasis (u, i))
  have hs (u : Fin 4) : fourRailWalsh 0 u = 1 := by
    fin_cases u <;> norm_num [fourRailWalsh]
  have hentry (s : Bool) (u : Fin 4) (i : Fin 2) :
      conjBranch (fourRailMeasuredArm G pi a b s) W (fourRailBasis (u, i)) (fourRailBasis (u, i)) =
        (G u * conjBranch (fourRailPhaseArm a b s) (B u) * (G u)ᴴ) i i := by
    rw [fourRailMeasuredArm, four_rail_routed_word_sandwich_entry]
    change fourRailWalsh 0 u * fourRailWalsh 0 u *
        ((G u * fourRailPhaseArm a b s) * B u * (G u * fourRailPhaseArm a b s)ᴴ) i i =
      (G u * (fourRailPhaseArm a b s * B u * (fourRailPhaseArm a b s)ᴴ) * (G u)ᴴ) i i
    simp only [hs, one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc
    _ = ∑ u : Fin 4, Matrix.trace
        (G u * (conjBranch (fourRailPhaseArm a b false) (B u) +
          conjBranch (fourRailPhaseArm a b true) (B u)) * (G u)ᴴ) := by
      rw [Matrix.trace, ← fourRailBasis.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, hentry, Matrix.mul_add, Matrix.add_mul]
    _ = ∑ u : Fin 4, f (pi.symm u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [trace_conj_unitary (hG u), four_rail_phase_arm_pair a b hn hc, Matrix.trace_diagonal] <;> rfl
    _ = ∑ u : Fin 4, f u := pi.symm.sum_comp f
    _ = _ := by
      rw [Matrix.trace, ← fourRailBasis.sum_comp, Fintype.sum_prod_type] <;> rfl

/-- The measured two-arm phase source, reporting its original
phase-zero arm as success. Both output frames and route are physical. -/
@[expose] public noncomputable def fourRailOriginalInstrument
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) :
    Instrument Bool 8 8 :=
  Instrument.ofBranches (fun s => conjBranch (fourRailMeasuredArm G pi a b (!s)))
    (fun _ => completelyPositive_conjBranch _)
    (by
      intro W
      simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]
      first
      | exact four_rail_original_trace_total G hG pi a b hn hc W
      | rw [add_comm]; exact four_rail_original_trace_total G hG pi a b hn hc W)

private theorem four_rail_original_phase_norm
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ) (hn : a * star a + b * star b = 1) :
    (∑ p : Fin 8 × Fin 8,
      star (fourRailOriginalPhase G pi a b p.2 p.1) *
        fourRailOriginalPhase G pi a b p.2 p.1) = 4 := by
  let D := fourRailPhaseArm a b false
  let B (u : Fin 4) := G u * D
  let K := fourRailOriginalPhase G pi a b
  have hs (u : Fin 4) : fourRailWalsh 0 u = 1 := by
    fin_cases u <;> norm_num [fourRailWalsh]
  have hK (u v : Fin 4) (i j : Fin 2) :
      K (fourRailBasis (u, i)) (fourRailBasis (v, j)) =
        if v = pi.symm u then B u i j else 0 := by
    simp only [K, fourRailOriginalPhase, fourRailMeasuredArm, fourRailRoutedWord, Equiv.symm_apply_apply,
      hs, one_mul, B, D]
  have hB (u : Fin 4) :
      (∑ j : Fin 2, ∑ i : Fin 2, star (B u i j) * B u i j) = 1 := by
    have hgram : (B u)ᴴ * B u = Dᴴ * D := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G u)ᴴ, (hG u).1, Matrix.one_mul]
    calc
      _ = Matrix.trace ((B u)ᴴ * B u) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = _ := by
        rw [hgram]
        norm_num [D, fourRailPhaseArm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
          simp only [starRingEnd_apply] <;>
          linear_combination hn
  change (∑ p : Fin 8 × Fin 8, star (K p.2 p.1) * K p.2 p.1) = 4
  calc
    _ = ∑ y : Fin 8, ∑ x : Fin 8, star (K y x) * K y x := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ u : Fin 4, ∑ i : Fin 2, ∑ x : Fin 8,
        star (K (fourRailBasis (u, i)) x) * K (fourRailBasis (u, i)) x := by
      rw [← fourRailBasis.sum_comp, Fintype.sum_prod_type] <;> rfl
    _ = ∑ u : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2, star (B u i j) * B u i j := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro i _
      rw [← fourRailBasis.sum_comp, Fintype.sum_prod_type]
      calc
        _ = ∑ v : Fin 4, if v = pi.symm u then ∑ j : Fin 2, star (B u i j) * B u i j else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v = pi.symm u <;> simp [hK, hv]
        _ = _ := by simp
    _ = _ := by
      have h (u : Fin 4) : (∑ i : Fin 2, ∑ j : Fin 2, star (B u i j) * B u i j) = 1 := by
        rw [Finset.sum_comm]
        exact hB u
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

/-- The paid flag contains exactly up to one sixteenth of the
same measured source's original Kraus arm in the CP order. -/
public theorem four_rail_original_phase_choi_domination
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (s : Bool) (γ : ℝ) :
    CompletelyPositive ((fourRailFramedInstrument G hG pi a b hn hc).branch s -
      (γ : ℂ) • conjBranch (fourRailOriginalPhase G pi a b)) ↔ γ ≤ 1 / 16 := by
  let crossing : Fin 8 × Fin 8 → Prop :=
    fun p => (fourRailBasis.symm p.1).1 = pi.symm (fourRailBasis.symm p.2).1
  classical
  apply quarter_choi_projection_dominates_iff _ _ crossing
  · rw [four_rail_framed_choi G hG pi a b hn hc s]
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases h : crossing x <;>
        simp [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, crossing, h]
    · simp [Matrix.diagonal_apply, Matrix.smul_apply, hxy]
  · intro p hp
    change ¬ (fourRailBasis.symm p.1).1 = pi.symm (fourRailBasis.symm p.2).1 at hp
    simp only [fourRailOriginalPhase, fourRailMeasuredArm, fourRailRoutedWord, if_neg hp]
  · exact four_rail_original_phase_norm G hG pi a b hn

/-- The successful operation of a coin-controlled, one-call mixture
of the original phase arm and the exact four-rail return. -/
@[expose] public noncomputable def fourRailIntermittentSuccess
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0) (t : ℝ) :
    Operator 8 →ₗ[ℂ] Operator 8 :=
  ((1 - t : ℝ) : ℂ) • conjBranch (fourRailOriginalPhase G pi a b) +
    (t : ℂ) • (fourRailFramedInstrument G hG pi a b hn hc).branch true

/-- Keeping both branches of the sampled protocol yields a complete
instrument, whose success flag is the intermittent operation. -/
@[expose] public noncomputable def fourRailIntermittentInstrument
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : Instrument Bool 8 8 := by
  let I := fourRailOriginalInstrument G hG pi a b hn hc
  let J := fourRailFramedInstrument G hG pi a b hn hc
  refine Instrument.ofBranches
    (fun s => ((1 - t : ℝ) : ℂ) • I.branch s + (t : ℂ) • J.branch s)
    (fun s => (completelyPositive_real_smul (I.cp s) (sub_nonneg.mpr ht1)).add
      (completelyPositive_real_smul (J.cp s) ht)) ?_
  intro W
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, Matrix.trace_add, Matrix.trace_smul, I.total, J.total,
    Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
  ring

/-- The actual intermittent success map is completely positive and
trace nonincreasing as a flag of the full sampled instrument. -/
public theorem four_rail_intermittent_cptni
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let S := fourRailIntermittentSuccess G hG pi a b hn hc t
    CompletelyPositive S ∧ TraceNonIncreasing S := by
  let J := fourRailIntermittentInstrument G hG pi a b hn hc t ht ht1
  exact ⟨J.cp true, J.tni true⟩

/-- The paid mixture has the exact mass interpolation on any finite
reference. The positive residual improves its conditioned error and
fixes its dark-target acceptance probability. -/
public theorem four_rail_intermittent_reference_precision
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (r : ℕ) (X : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ)
    (hX : X.PosSemidef) (htr : Matrix.trace X = 1) :
    let S := fourRailIntermittentSuccess G hG pi a b hn hc t
    let B := ChannelAmplification (conjBranch (fourRailOriginalPhase G pi a b)) r X
    let A := ChannelAmplification S r X
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    p = (1 - t) * q + t / 2 ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p = t / 2) ∧
    (0 < q → 0 < p ∧
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
        t * (1 / 2 - q / 16) / p) := by
  intro S B A p q
  let C := (fourRailFramedInstrument G hG pi a b hn hc).branch true
  let M := conjBranch (fourRailOriginalPhase G pi a b)
  let E := ChannelAmplification (C - ((1 / 16 : ℝ) : ℂ) • M) r X
  let R := (t : ℂ) • E
  let α : ℝ := 1 - t + t / 16
  have hE : E.PosSemidef :=
    ((four_rail_original_phase_choi_domination G hG pi a b hn hc true (1 / 16)).2 le_rfl) r X hX
  have hR : R.PosSemidef := hE.smul (RCLike.nonneg_iff.mpr ⟨ht, rfl⟩)
  have hB : B.PosSemidef := completelyPositive_conjBranch _ r X hX
  have hC : Matrix.trace (ChannelAmplification C r X) = (1 / 2 : ℂ) := by
    have h := four_rail_framed_reference_trace G hG pi a b hn hc true r X
    rw [htr, mul_one] at h
    exact h
  have hCre : (Matrix.trace (ChannelAmplification C r X)).re = (1 / 2 : ℝ) := by
    rw [hC]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_re (1 / 2 : ℝ))
  have hRawA : A = ((1 - t : ℝ) : ℂ) • B + (t : ℂ) • ChannelAmplification C r X := by
    ext x y
    rfl
  have hRawE : E = ChannelAmplification C r X - ((1 / 16 : ℝ) : ℂ) • B := by
    ext x y
    rfl
  have hRT : (Matrix.trace R).re = t * (1 / 2 - q / 16) := by
    have hm : (Matrix.trace E).re = 1 / 2 - q / 16 := by
      rw [hRawE, Matrix.trace_sub, Complex.sub_re, hCre, Matrix.trace_smul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, q]
      ring
    change (Matrix.trace ((t : ℂ) • E)).re = _
    rw [Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hm]
  have hp : p = (1 - t) * q + t / 2 := by
    change (Matrix.trace A).re = _
    rw [hRawA, Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hCre, q]
    ring
  have hα : 0 < α := by dsimp [α]; linarith
  refine ⟨hp, ?_, ?_⟩
  · intro hz
    have hzB : B = 0 := hB.trace_eq_zero_iff.mp
      (Complex.ext hz (RCLike.nonneg_iff.mp hB.trace_nonneg).2)
    exact ⟨hzB, by simp [normalizedPositiveBranch, hzB], by rw [hp, hz, mul_zero, zero_add]⟩
  · intro hq
    have hA : A = (α : ℂ) • B + R := by
      rw [hRawA]
      dsimp only [R]
      rw [hRawE]
      simp only [smul_sub, smul_smul, α, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one]
      module
    refine ⟨?_, ?_⟩
    · rw [hp]
      by_cases h : 0 < t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hq.le) (by linarith)
      · have ht0 : t = 0 := le_antisymm (le_of_not_gt h) ht
        simpa [ht0] using hq
    · have hc := positive_residual_conditioned_error B R hB hR α hα hq
      rw [← hA, hRT] at hc
      exact hc

/-- Reference-preserving preparation error composes with the exact
positive residual of the intermittent operation. The zero-target case
bounds the raw acceptance without requiring a target conditional state. -/
public theorem four_rail_prepared_reference_precision
    (G : Fin 4 → Operator 2) (hG : ∀ u, IsUnitaryMatrix (G u))
    (pi : Equiv.Perm (Fin 4)) (a b : ℂ)
    (hn : a * star a + b * star b = 1) (hc : a * star b + b * star a = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (r : ℕ) (X Y : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let S := fourRailIntermittentSuccess G hG pi a b hn hc t
    let A := ChannelAmplification S r X
    let C := ChannelAmplification S r Y
    let B := ChannelAmplification (conjBranch (fourRailOriginalPhase G pi a b)) r Y
    let p := (Matrix.trace A).re
    let u := (Matrix.trace C).re
    let q := (Matrix.trace B).re
    p ≤ 1 ∧ |p - u| ≤ η / 2 ∧ u = (1 - t) * q + t / 2 ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ t / 2 + η / 2) ∧
    (0 < q → η / 2 < u → 0 < p ∧
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
        η / (2 * max p u) + t * (1 / 2 - q / 16) / u) := by
  intro S A C B p u q
  obtain ⟨hS, hTNI⟩ := four_rail_intermittent_cptni G hG pi a b hn hc t ht ht1
  have hTr : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have hBudget : Matrix.traceNorm (A - C) + |p - u| ≤ η :=
    (amplification_preparation_budget S hS hTNI X Y hX hY hTr).trans hprep
  have hAbs : |p - u| ≤ Matrix.traceNorm (A - C) := by
    change |(Matrix.trace A).re - (Matrix.trace C).re| ≤ Matrix.traceNorm (A - C)
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hMass : |p - u| ≤ η / 2 := by linarith only [hBudget, hAbs]
  have hCap : p ≤ 1 := by
    simpa only [htrX, Complex.one_re] using amplification_trace_nonincreasing S hTNI X hX
  obtain ⟨hNom, hZero, hErr⟩ :=
    four_rail_intermittent_reference_precision G hG pi a b hn hc t ht ht1 r Y hY htrY
  refine ⟨hCap, hMass, hNom, ?_, ?_⟩
  · intro hq
    obtain ⟨hraw, hnorm, hu⟩ := hZero hq
    exact ⟨hraw, hnorm, by linarith only [hu, (abs_le.mp hMass).2]⟩
  · intro hq hgap
    have hp : 0 < p := by linarith only [hgap, (abs_le.mp hMass).1]
    obtain ⟨hu, hCB⟩ := hErr hq
    have hAC := normalized_positive_branch_distance (Fin r × Fin 8) A C
      (hS r X hX) (hS r Y hY) hp hu
    change Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch C) ≤
      (Matrix.traceNorm (A - C) + |p - u|) / max p u at hAC
    have hAC' := hAC.trans
      (div_le_div_of_nonneg_right hBudget (hu.le.trans (le_max_right p u)))
    have hAC'' :
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch C) / 2 ≤
          η / (2 * max p u) := by
      calc
        _ ≤ (η / max p u) / 2 := by linarith only [hAC']
        _ = _ := by ring
    have htri :
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) ≤
          Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch C) +
          Matrix.traceNorm (normalizedPositiveBranch C - normalizedPositiveBranch B) := by
      rw [show normalizedPositiveBranch A - normalizedPositiveBranch B =
        (normalizedPositiveBranch A - normalizedPositiveBranch C) +
          (normalizedPositiveBranch C - normalizedPositiveBranch B) by abel]
      exact Matrix.traceNorm_add_le _ _
    exact ⟨hp, by linarith only [htri, hAC'', hCB]⟩

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
