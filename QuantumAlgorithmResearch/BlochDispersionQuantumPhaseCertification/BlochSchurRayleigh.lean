module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSchur
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Schur elimination at a Rayleigh infimum
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The physical mass in coordinates with an energy-normalized mean-zero block. -/
@[expose] public noncomputable def schurMass (Ainv : H →L[ℝ] H) (a : ℝ) (v : H) : ℝ :=
  a^2 + ⟪Ainv v,v⟫_ℝ

/-- The coupled quadratic form in scalar and mean-zero coordinates. -/
@[expose] public noncomputable def schurForm (c t : ℝ) (D : H →L[ℝ] H) (w : H) (a : ℝ) (v : H) : ℝ :=
  c^2*t^2*a^2 + 2*t^2*a*⟪w,v⟫_ℝ + ⟪D v,v⟫_ℝ

/-- Unit-mass states of the represented form, with scalar first coordinate. -/
public abbrev SchurTrial (Ainv : H →L[ℝ] H) := {p : ℝ × H // schurMass Ainv p.1 p.2 = 1}

/-- The represented Rayleigh infimum uses all unit-mass states. -/
@[expose] public noncomputable def schurInfimum (c t : ℝ) (D Ainv : H →L[ℝ] H) (w : H) : ℝ :=
  ⨅ p : SchurTrial Ainv, schurForm c t D w p.val.1 p.val.2

/-- Scaling mass by an amplitude rescales the mass quadratically. -/
private theorem schurMass_scale (Ainv : H →L[ℝ] H) (a r : ℝ) (v : H) :
    schurMass Ainv (r*a) (r • v) = r^2 * schurMass Ainv a v := by
  simp only [schurMass, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Scaling the whole trial rescales its energy quadratically. -/
private theorem schurForm_scale (c t : ℝ) (D : H →L[ℝ] H) (w : H) (a r : ℝ) (v : H) :
    schurForm c t D w (r*a) (r • v) = r^2 * schurForm c t D w a v := by
  simp only [schurForm, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The Rayleigh infimum bounds the shifted quadratic form even away from the
unit-mass slice, by homogeneous normalization. -/
private theorem schurForm_sub_nonneg (c t : ℝ) (D Ainv : H →L[ℝ] H) (w : H)
    (hb : BddBelow (Set.range (fun p : SchurTrial Ainv => schurForm c t D w p.val.1 p.val.2)))
    (hm : ∀ a v, 0 ≤ schurMass Ainv a v)
    (hnull : ∀ a v, schurMass Ainv a v = 0 → 0 ≤ schurForm c t D w a v) (a : ℝ) (v : H) :
    0 ≤ schurForm c t D w a v - schurInfimum c t D Ainv w * schurMass Ainv a v := by
  by_cases hz : schurMass Ainv a v = 0
  · simpa only [hz,mul_zero,sub_zero] using hnull a v hz
  · let m := schurMass Ainv a v
    let r := (Real.sqrt m)⁻¹
    have hp : 0 < m := lt_of_le_of_ne (hm a v) (Ne.symm hz)
    have hr : r^2 * m = 1 := by
      unfold r
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    let p : SchurTrial Ainv := ⟨(r*a,r • v), by rw [schurMass_scale, hr]⟩
    have hInf := ciInf_le hb p
    change schurInfimum c t D Ainv w ≤ schurForm c t D w (r*a) (r • v) at hInf
    rw [schurForm_scale] at hInf
    have hu := mul_le_mul_of_nonneg_right hInf hp.le
    rw [mul_assoc, mul_comm (schurForm c t D w a v) m, ← mul_assoc, hr, one_mul] at hu
    exact sub_nonneg.mpr hu

/-- A mass bound in terms of the shifted coordinates used to complete the square. -/
private theorem schurMass_shift_bound (Ainv : H →L[ℝ] H) (a : ℝ) (v z : H) :
    schurMass Ainv a v ≤ (1+2*‖Ainv‖*(1+‖z‖^2))*(a^2+‖v+a • z‖^2) := by
  let k := ‖Ainv‖
  let b := ‖v+a • z‖
  have hn : ‖v‖ ≤ b + |a| * ‖z‖ := by
    have h := norm_sub_le (v+a • z) (a • z)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h
    exact h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsq' : ‖v‖^2 ≤ 2*b^2 + 2*a^2*‖z‖^2 := by
    have hsep := sq_nonneg (b - |a| * ‖z‖)
    rw [show a^2 = |a| ^ 2 from (sq_abs a).symm]
    nlinarith only [hsq,hsep]
  have hp : ⟪Ainv v,v⟫_ℝ ≤ k*‖v‖^2 := calc
    _ ≤ ‖Ainv v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (k*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right (Ainv.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring
  have hk : 0 ≤ k := norm_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsq' hk
  have hnn₁ := mul_nonneg hk (mul_nonneg (sq_nonneg b) (sq_nonneg ‖z‖))
  have hnn₂ := mul_nonneg hk (sq_nonneg a)
  change a^2 + _ ≤ (1+2*k*(1+‖z‖^2))*(a^2+b^2)
  nlinarith only [hp,hmul,hnn₁,hnn₂,sq_nonneg b]

/-- Algebraic square completion for the shifted Rayleigh form. -/
private theorem schur_square_identity (c t eig : ℝ) (D Ainv : H →L[ℝ] H) (w z : H)
    (hB : ∀ u v, ⟪(D-eig • Ainv) u,v⟫_ℝ = ⟪(D-eig • Ainv) v,u⟫_ℝ)
    (hz : (D-eig • Ainv) z = t^2 • w) (a : ℝ) (v : H) :
    schurForm c t D w a v - eig*schurMass Ainv a v =
      (c^2*t^2-eig-t^2*⟪w,z⟫_ℝ)*a^2 + ⟪(D-eig • Ainv) (v+a • z), v+a • z⟫_ℝ := by
  have hs : ⟪(D-eig • Ainv) v,z⟫_ℝ = t^2*⟪w,v⟫_ℝ := by
    rw [hB, hz, real_inner_smul_left]
  simp only [schurForm, schurMass, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hs, hz]
  simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
  ring

/-- Schur elimination at an infimum. Coercivity of the complementary block
gives the scalar equation without assuming any eigenvector or that the
infimum is attained. -/
public theorem schurInfimum_eliminated (c t : ℝ) (D Ainv V : H →L[ℝ] H) (w : H)
    (hb : BddBelow (Set.range (fun p : SchurTrial Ainv => schurForm c t D w p.val.1 p.val.2)))
    (hm : ∀ v, 0 ≤ ⟪Ainv v,v⟫_ℝ)
    (hB : let eig := schurInfimum c t D Ainv w
      ∀ u v, ⟪(D-eig • Ainv) u,v⟫_ℝ = ⟪(D-eig • Ainv) v,u⟫_ℝ)
    (hcoercive : let eig := schurInfimum c t D Ainv w
      ∀ v, ‖v‖^2/2 ≤ ⟪(D-eig • Ainv) v,v⟫_ℝ)
    (hV : (D - schurInfimum c t D Ainv w • Ainv) * V = 1) :
    schurInfimum c t D Ainv w = c^2*t^2 - t^4*⟪V w,w⟫_ℝ := by
  let eig := schurInfimum c t D Ainv w
  let z := t^2 • V w
  let σ := c^2*t^2-eig-t^2*⟪w,z⟫_ℝ
  have hz : (D-eig • Ainv) z = t^2 • w := by
    have hv := congrFun (congrArg (fun g : H →L[ℝ] H => (g : H → H)) hV) w
    change (D-eig • Ainv) (V w) = w at hv
    change (D-eig • Ainv) (t^2 • V w) = _
    rw [map_smul, hv]
  have hc (a : ℝ) (v : H) : schurForm c t D w a v - eig*schurMass Ainv a v =
      σ*a^2 + ⟪(D-eig • Ainv) (v+a • z),v+a • z⟫_ℝ :=
    schur_square_identity c t eig D Ainv w z hB hz a v
  have hσ : 0 ≤ σ := by
    have hm' (a : ℝ) (v : H) : 0 ≤ schurMass Ainv a v := add_nonneg (sq_nonneg a) (hm v)
    have hnull (a : ℝ) (v : H) (hv : schurMass Ainv a v = 0) : 0 ≤ schurForm c t D w a v := by
      have haz : a = 0 := by
        unfold schurMass at hv
        nlinarith only [hv,hm v,sq_nonneg a]
      subst a
      have h := hc 0 v
      rw [hv,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_add,
        zero_smul,add_zero] at h
      rw [h]
      exact (by positivity : 0 ≤ ‖v‖^2/2).trans (hcoercive v)
    have h := schurForm_sub_nonneg c t D Ainv w hb hm' hnull 1 (-z)
    change 0 ≤ schurForm c t D w 1 (-z) - eig*schurMass Ainv 1 (-z) at h
    rw [hc] at h
    simpa using h
  have hσ0 : σ = 0 := by
    by_contra! hn
    have hsp := lt_of_le_of_ne hσ (Ne.symm hn)
    let δ := min σ (1/2)
    let C := 1+2*‖Ainv‖*(1+‖z‖^2)
    have hd : 0 < δ := lt_min hsp (by norm_num)
    have hCp : 0 < C := by unfold C; positivity
    have htrial (p : SchurTrial Ainv) : eig+δ/C ≤ schurForm c t D w p.val.1 p.val.2 := by
      obtain ⟨⟨a,v⟩,hmass⟩ := p
      change schurMass Ainv a v = 1 at hmass
      have hM := schurMass_shift_bound Ainv a v z
      change schurMass Ainv a v ≤ C*(a^2+‖v+a • z‖^2) at hM
      rw [hmass] at hM
      have hMC : δ/C ≤ δ*(a^2+‖v+a • z‖^2) := by
        apply (div_le_iff₀ hCp).2
        simpa only [mul_one, mul_assoc, mul_comm C] using mul_le_mul_of_nonneg_left hM hd.le
      have hL := mul_le_mul_of_nonneg_right (min_le_left σ (1/2)) (sq_nonneg a)
      have hR := mul_le_mul_of_nonneg_right (min_le_right σ (1/2)) (sq_nonneg ‖v+a • z‖)
      have hCo := hcoercive (v+a • z)
      have hEq := hc a v
      rw [hmass, mul_one] at hEq
      change δ*a^2 ≤ σ*a^2 at hL
      change δ*‖v+a • z‖^2 ≤ (1/2)*‖v+a • z‖^2 at hR
      linarith only [hEq,hL,hR,hCo,hMC]
    have : Nonempty (SchurTrial Ainv) := ⟨⟨(1,0),by simp [schurMass]⟩⟩
    have hab : eig+δ/C ≤ eig := le_ciInf htrial
    linarith only [hab, div_pos hd hCp]
  unfold σ z at hσ0
  rw [real_inner_smul_right, real_inner_comm (V w) w] at hσ0
  nlinarith only [hσ0]

end

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
