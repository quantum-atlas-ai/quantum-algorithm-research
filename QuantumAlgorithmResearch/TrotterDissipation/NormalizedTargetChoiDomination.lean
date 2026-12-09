module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.SuccessReadoutRank
public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
public import Qatlib.Concepts.HspRecovery.SieveLaw.NormalizedBranchDistance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp domination of a Kraus arm by a scalar Choi projection

A scalar projection on the crossing coordinates contains a fixed amount
of any normalized Kraus arm supported on those coordinates. The positive
residual reduces the conditional error of intermittent execution.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

private theorem scaled_projection_sub_psd_iff {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (hpp : P * P = P) (hqq : Q * Q = Q) (hpq : P * Q = Q) (hne : Q ≠ 0)
    (c d : ℝ) (hc : 0 ≤ c) :
    (((c : ℂ) • P - (d : ℂ) • Q)).PosSemidef ↔ d ≤ c := by
  have hqp : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hp, hq] using congrArg Matrix.conjTranspose hpq
  have hQ : Q.PosSemidef := by
    simpa only [hq, hqq] using Matrix.posSemidef_conjTranspose_mul_self Q
  constructor
  · intro h
    have hs := h.conjTranspose_mul_mul_same Q
    simp only [hq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hqp, hqq] at hs
    have ht := (RCLike.nonneg_iff.mp hs.trace_nonneg).1
    rw [← sub_smul, ← Complex.ofReal_sub, Matrix.trace_smul, smul_eq_mul] at ht
    change 0 ≤ (((c - d : ℝ) : ℂ) * Q.trace).re at ht
    have hmul : 0 ≤ (c - d) * (Matrix.trace Q).re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using ht
    have htrace := RCLike.nonneg_iff.mp hQ.trace_nonneg
    have hpos : 0 < (Matrix.trace Q).re := by
      refine lt_of_le_of_ne htrace.1 ?_
      intro hz
      exact hne (hQ.trace_eq_zero_iff.mp (Complex.ext hz.symm htrace.2))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hmul hpos)
  · intro hd
    have hproj : (P - Q)ᴴ * (P - Q) = P - Q := by
      simp only [Matrix.conjTranspose_sub, hp, hq, Matrix.mul_sub, Matrix.sub_mul, hpp, hqq, hpq, hqp]
      abel
    have hdiff : (P - Q).PosSemidef := by
      rw [← hproj]
      exact Matrix.posSemidef_conjTranspose_mul_self (P - Q)
    have hl := hdiff.smul (RCLike.nonneg_iff.mpr ⟨hc, rfl⟩ :
      0 ≤ (c : ℂ))
    have hr := hQ.smul (RCLike.nonneg_iff.mpr ⟨sub_nonneg.mpr hd, rfl⟩ :
      0 ≤ ((c - d : ℝ) : ℂ))
    have he :
        (c : ℂ) • (P - Q) + ((c - d : ℝ) : ℂ) • Q = (c : ℂ) • P - (d : ℂ) • Q := by
      simp only [smul_sub, sub_smul, Complex.ofReal_sub]
      abel
    rw [← he]
    exact hl.add hr

/-- A quarter-weight Choi projection dominates precisely the weights
at most one sixteenth of a supported Kraus arm of squared norm four. -/
public theorem quarter_choi_projection_dominates_iff {D E : ℕ}
    (C : Operator D →ₗ[ℂ] Operator E) (K : Matrix (Fin E) (Fin D) ℂ)
    (support : Fin D × Fin E → Prop) [DecidablePred support]
    (hC : ChoiMatrix C =
      (1 / 4 : ℂ) • Matrix.diagonal (fun p => if support p then (1 : ℂ) else 0))
    (hK : ∀ p : Fin D × Fin E, ¬ support p → K p.2 p.1 = 0)
    (hn : (∑ p : Fin D × Fin E, star (K p.2 p.1) * K p.2 p.1) = 4)
    (γ : ℝ) :
    CompletelyPositive (C - (γ : ℂ) • conjBranch K) ↔ γ ≤ 1 / 16 := by
  let P := Matrix.diagonal (fun p => if support p then (1 : ℂ) else 0)
  let V := successKrausColumns (fun _ : Unit => K)
  let Q := (1 / 4 : ℂ) • (V * Vᴴ)
  have hP : Pᴴ = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : support i <;> simp [P, Matrix.diagonal_apply, Matrix.conjTranspose_apply, h]
    · simp [P, Matrix.diagonal_apply, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hPP : P * P = P := by
    rw [show P * P = Matrix.diagonal (fun p => (if support p then (1 : ℂ) else 0) *
        (if support p then 1 else 0)) by simp only [P, Matrix.diagonal_mul_diagonal]]
    apply congrArg Matrix.diagonal
    funext p
    by_cases h : support p <;> simp [h]
  have hPV : P * V = V := by
    ext p u
    by_cases h : support p
    · simp [P, Matrix.diagonal_mul, h]
    · simp [P, Matrix.diagonal_mul, V, successKrausColumns, h, hK p h]
  have hV : Vᴴ * V = (4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    simpa [V, successKrausColumns, Matrix.mul_apply, Matrix.conjTranspose_apply] using hn
  have hQ : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
  have hQQ : Q * Q = Q := by
    calc
      _ = ((1 / 4 : ℂ) * (1 / 4 : ℂ)) • (V * (Vᴴ * V) * Vᴴ) := by
        simp only [Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = Q := by
        rw [hV]
        norm_num [Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hPQ : P * Q = Q := by
    rw [show P * Q = (1 / 4 : ℂ) • ((P * V) * Vᴴ) by
      simp only [Q, Matrix.mul_smul, Matrix.mul_assoc], hPV]
  have hne : Q ≠ 0 := by
    intro h
    have he : V * Vᴴ = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hz : Matrix.trace (Vᴴ * V) = 0 := by
      rw [Matrix.trace_mul_comm, he, Matrix.trace_zero]
    rw [hV] at hz
    norm_num [Matrix.trace_smul, Matrix.trace_one] at hz
  have htarget : ChoiMatrix (conjBranch K) = V * Vᴴ := by
    exact choi_eq_successKraus_gram (conjBranch K) (fun _ : Unit => K) (fun X => by
      simp only [Fintype.sum_unique, conjBranch_apply])
  have hscale : (γ : ℂ) • (V * Vᴴ) = ((4 * γ : ℝ) : ℂ) • Q := by
    dsimp only [Q]
    rw [smul_smul] <;> congr 1 <;> push_cast <;> ring
  have hChoi : ChoiMatrix (C - (γ : ℂ) • conjBranch K) =
      (1 / 4 : ℂ) • P - ((4 * γ : ℝ) : ℂ) • Q := by
    rw [← hscale, ← htarget, ← hC] <;> rfl
  rw [clause2_conj1, hChoi]
  have hh := scaled_projection_sub_psd_iff P Q hP hQ hPP hQQ hPQ hne
    (1 / 4) (4 * γ) (by norm_num)
  rw [show (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) by push_cast <;> rfl] at hh
  rw [hh]
  constructor <;> intro h <;> linarith

/-- A positive residual improves the conditioned comparison with an
unchanged target ray on any joint carrier. Its mass is the only numerator. -/
public theorem positive_residual_conditioned_error {n : Type} [Fintype n] [DecidableEq n]
    (B R : Matrix n n ℂ) (hB : B.PosSemidef) (hR : R.PosSemidef)
    (α : ℝ) (hα : 0 < α) (hq : 0 < (Matrix.trace B).re) :
    let A := (α : ℂ) • B + R
    Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
      (Matrix.trace R).re / (Matrix.trace A).re := by
  intro A
  let Z := (α : ℂ) • B
  have hZ := hB.smul (RCLike.nonneg_iff.mpr ⟨hα.le, rfl⟩ : 0 ≤ (α : ℂ))
  have hA : A.PosSemidef := hZ.add hR
  have hzt : (Matrix.trace Z).re = α * (Matrix.trace B).re := by
    simp [Z, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  have hz : 0 < (Matrix.trace Z).re := by rw [hzt]; exact mul_pos hα hq
  have hrt : 0 ≤ (Matrix.trace R).re := (RCLike.nonneg_iff.mp hR.trace_nonneg).1
  have hat : (Matrix.trace A).re = (Matrix.trace Z).re + (Matrix.trace R).re := by
    rw [show A = Z + R by rfl, Matrix.trace_add, Complex.add_re]
  have hza : (Matrix.trace Z).re ≤ (Matrix.trace A).re := by linarith
  have ha := hz.trans_le hza
  have hnormalize : normalizedPositiveBranch Z = normalizedPositiveBranch B := by
    rw [normalizedPositiveBranch, ite_eq_left hz, normalizedPositiveBranch, ite_eq_left hq, hzt,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv]
    change (((α * (Matrix.trace B).re)⁻¹ : ℝ) : ℂ) • ((α : ℂ) • B) = _
    rw [smul_smul, ← Complex.ofReal_mul]
    have he : (α * (Matrix.trace B).re)⁻¹ * α = ((Matrix.trace B).re)⁻¹ := by
      field_simp [hα.ne', hq.ne']
    rw [he]
  have h := normalized_positive_branch_distance n A Z hA hZ ha hz
  rw [hnormalize, max_eq_left hza, show A - Z = R by change (Z + R) - Z = R; abel,
    posSemidef_traceNorm_eq_re hR, abs_of_nonneg (sub_nonneg.mpr hza)] at h
  have hd : (Matrix.trace A).re - (Matrix.trace Z).re = (Matrix.trace R).re := by linarith
  rw [hd] at h
  calc
    _ ≤ (((Matrix.trace R).re + (Matrix.trace R).re) / (Matrix.trace A).re) / 2 := by linarith
    _ = _ := by ring

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
