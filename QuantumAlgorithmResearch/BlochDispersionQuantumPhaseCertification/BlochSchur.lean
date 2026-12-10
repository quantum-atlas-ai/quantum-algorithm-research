module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Symmetric Schur elimination and the fifth-order phase remainder
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

section Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact second-order resolvent identity for the preconditioned block. -/
private theorem inverse_second_order (S V : H →L[ℝ] H)
    (h : (1 + S) * V = 1) : V - 1 = -S + S * (S * V) := by
  rw [add_mul, one_mul] at h
  have he : V = 1 - S * V := eq_sub_iff_add_eq.mpr h
  calc
    V - 1 = -(S * V) := by
      apply sub_eq_iff_eq_add.mpr
      exact he.trans (by abel)
    _ = -(S * (1 - S * V)) := congrArg (fun W => -(S * W)) he
    _ = _ := by noncomm_ring

/-- A block with perturbation norm at most 3/8 has inverse norm at most two. -/
private theorem inverse_small_norm (S V : H →L[ℝ] H) (hS : ‖S‖ ≤ 3 / 8)
    (h : (1 + S) * V = 1) : ‖V‖ ≤ 2 := by
  rw [add_mul, one_mul] at h
  have he : V = 1 - S * V := eq_sub_iff_add_eq.mpr h
  have hv : ‖V‖ ≤ 1 + ‖S‖ * ‖V‖ := calc
    _ = ‖(1 : H →L[ℝ] H) - S * V‖ := congrArg norm he
    _ ≤ ‖(1 : H →L[ℝ] H)‖ + ‖S * V‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
  have hp := mul_le_mul_of_nonneg_right hS (norm_nonneg V)
  linarith only [hv, hp]

/-- The exact Schur energy and its zero-parameter value, paired with the same
source. The odd first-order block cancels in the two inverse identities. -/
public theorem symmetric_schur_energy_bounds (K L Ainv Vplus Vminus : H →L[ℝ] H)
    (w : H) (θ eig : ℝ) (hθ : 0 ≤ θ) (hθmax : θ ≤ 1 / 4)
    (heig : 0 ≤ eig) (heigmax : eig ≤ 3 * θ^2)
    (hK : ‖K‖ ≤ 4 / 3) (hL : ‖L‖ ≤ 8 / 36) (hA : ‖Ainv‖ ≤ 1 / 36)
    (hw : ‖w‖^2 ≤ 2)
    (hplus : (1 + (θ • K + (θ^2 • L - eig • Ainv))) * Vplus = 1)
    (hminus : (1 + (-(θ • K) + (θ^2 • L - eig • Ainv))) * Vminus = 1)
    (heven : ⟪Vplus w, w⟫_ℝ = ⟪Vminus w, w⟫_ℝ) :
    |⟪Vplus w, w⟫_ℝ| ≤ 4 ∧ |⟪Vplus w, w⟫_ℝ - ⟪w, w⟫_ℝ| ≤ 10 * θ^2 := by
  let O := θ • K
  let E := θ^2 • L - eig • Ainv
  let Sp := O + E
  let Sm := -O + E
  have hO : ‖O‖ ≤ (4 / 3) * θ := by
    change ‖θ • K‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hK hθ
  have hE : ‖E‖ ≤ (11 / 36) * θ^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hL (sq_nonneg θ)
    have h₂ := mul_le_mul_of_nonneg_left hA heig
    calc
      _ ≤ ‖θ^2 • L‖ + ‖eig • Ainv‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg θ), abs_of_nonneg heig]
        linarith only [h₁, h₂, heigmax]
  have hsmall : (4 / 3) * θ + (11 / 36) * θ^2 ≤ (3 / 2) * θ := by
    have h := mul_le_mul_of_nonneg_right hθmax hθ
    nlinarith only [h, hθ]
  have hp : ‖Sp‖ ≤ (3 / 2) * θ :=
    (norm_add_le _ _).trans ((add_le_add hO hE).trans hsmall)
  have hm : ‖Sm‖ ≤ (3 / 2) * θ := by
    have h := norm_add_le (-O) E
    rw [norm_neg] at h
    exact h.trans ((add_le_add hO hE).trans hsmall)
  have hvp := inverse_small_norm Sp Vplus (by linarith only [hp, hθmax]) hplus
  have hvm := inverse_small_norm Sm Vminus (by linarith only [hm, hθmax]) hminus
  have hpair (V : H →L[ℝ] H) : |⟪V w, w⟫_ℝ| ≤ ‖V‖ * ‖w‖^2 := calc
    _ ≤ ‖V w‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖V‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (V.le_opNorm w) (norm_nonneg _)
    _ = _ := by ring
  constructor
  · exact (hpair Vplus).trans (by
      have h := mul_le_mul hvp hw (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h
      exact h)
  · let N := (Vplus - 1) + (Vminus - 1)
    have hsum : N = -(E + E) + (Sp * (Sp * Vplus) + Sm * (Sm * Vminus)) := by
      unfold N
      rw [inverse_second_order Sp Vplus hplus, inverse_second_order Sm Vminus hminus]
      dsimp only [Sp, Sm]
      abel
    have htail (S V : H →L[ℝ] H) (hS : ‖S‖ ≤ (3 / 2) * θ) (hV : ‖V‖ ≤ 2) :
        ‖S * (S * V)‖ ≤ (9 / 2) * θ^2 := by
      calc
        _ ≤ ‖S‖ * ‖S * V‖ := norm_mul_le _ _
        _ ≤ ‖S‖ * (‖S‖ * ‖V‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((3 / 2) * θ) * (((3 / 2) * θ) * 2) :=
          mul_le_mul hS (mul_le_mul hS hV (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring
    have hN : ‖N‖ ≤ 10 * θ^2 := by
      rw [hsum]
      calc
        _ ≤ ‖-(E + E)‖ + ‖Sp * (Sp * Vplus) + Sm * (Sm * Vminus)‖ := norm_add_le _ _
        _ ≤ (‖E‖ + ‖E‖) + (‖Sp * (Sp * Vplus)‖ + ‖Sm * (Sm * Vminus)‖) := by
          rw [norm_neg]
          exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ _ := by linarith only [hE, htail Sp Vplus hp hvp, htail Sm Vminus hm hvm, sq_nonneg θ]
    have hdouble : ⟪N w, w⟫_ℝ = 2 * (⟪Vplus w, w⟫_ℝ - ⟪w, w⟫_ℝ) := by
      simp only [N, add_apply, sub_apply, one_apply_eq_self, inner_add_left, inner_sub_left]
      linarith only [heven]
    have h := (hpair N).trans (mul_le_mul hN hw (sq_nonneg _) (by positivity))
    rw [hdouble, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith only [h]
end Operator

/-- A Schur identity with an even second-order energy defect implies the
fifth-order frequency remainder, retaining the original lowest-branch scale. -/
public theorem sqrt_schur_fifth (c θ eig energyAt energyZero : ℝ)
    (hc : 1 ≤ c) (hθ : 0 ≤ θ) (hlow : θ^2 ≤ eig)
    (hSchur : eig = c^2 * θ^2 - θ^4 * energyAt)
    (hE : |energyAt| ≤ 4) (hd : |energyAt - energyZero| ≤ 10 * θ^2) :
    |Real.sqrt eig - (c * θ - energyZero / (2 * c) * θ^3)| ≤ 8 * θ^5 := by
  rcases hθ.eq_or_lt with hz | hp
  · simp [← hz, hSchur]
  let z := Real.sqrt eig / θ
  have hl : 0 ≤ eig := (sq_nonneg θ).trans hlow
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul, Real.sqrt_sq hθ] using Real.sqrt_le_sqrt hlow
  have hzs : z^2 = c^2 - θ^2 * energyAt := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt hl, hSchur]
    field_simp [hp.ne']
  have hprod : (z - c) * (z + c) = - (θ^2 * energyAt) := by nlinarith only [hzs]
  have hpos : 0 < z + c := by linarith only [hz, hc]
  have hh : |z - c| ≤ 2 * θ^2 := by
    have h := congrArg abs hprod
    rw [abs_mul, abs_of_pos hpos, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg θ)] at h
    apply (mul_le_mul_iff_left₀ hpos).1
    have h₁ := mul_le_mul_of_nonneg_left hE (sq_nonneg θ)
    have h₂ := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ z + c by linarith) (by positivity : 0 ≤ 2 * θ^2)
    linarith only [h, h₁, h₂]
  have hsq : (z - c)^2 ≤ (2 * θ^2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z - c)) hh 2
  have hcancel : z - c + θ^2 * energyAt / (2 * c) = -(z - c)^2 / (2 * c) := by
    have hc₀ : 0 < 2 * c := by linarith only [hc]
    apply (eq_div_iff hc₀.ne').mpr
    field_simp [hc₀.ne']
    nlinarith only [hzs]
  have hcurved : |z - c + θ^2 * energyAt / (2 * c)| ≤ 2 * θ^4 := by
    rw [hcancel, abs_div, abs_of_pos (by linarith only [hc] : 0 < 2 * c),
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    apply (div_le_iff₀ (by linarith only [hc] : 0 < 2 * c)).mpr
    have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * θ^4)
    nlinarith only [hsq, hh]
  have hdiff : |θ^2 * (energyZero - energyAt) / (2 * c)| ≤ 5 * θ^4 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg θ),
      abs_of_pos (by linarith only [hc] : 0 < 2 * c), abs_sub_comm]
    apply (div_le_iff₀ (by linarith only [hc] : 0 < 2 * c)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg θ)
    have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 10 * θ^4)
    nlinarith only [h₁, h₂]
  have hsplit : Real.sqrt eig - (c * θ - energyZero / (2 * c) * θ^3) =
      θ * ((z - c + θ^2 * energyAt / (2 * c)) + θ^2 * (energyZero - energyAt) / (2 * c)) := by
    have he : θ * z = Real.sqrt eig := mul_div_cancel₀ _ hp.ne'
    rw [mul_add, ← he]
    ring
  rw [hsplit, abs_mul, abs_of_nonneg hθ]
  have hh := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hcurved hdiff)) hθ
  have h5 := pow_nonneg hθ 5
  nlinarith only [hh, h5]

/-- Physical long-time scaling of the fifth-order bound and the dispersion
coefficient interval, uniformly at every frequency and allowed time. -/
public theorem cubic_phase_bound (c η k t truth d estimate radius : ℝ)
    (hη : 0 < η) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hmode : |truth - (c * (η * k) + d * (η * k)^3)| ≤ 8 * (η * k)^5)
    (hestimate : |d - estimate| ≤ radius) :
    t * |truth / η - (c * k + η^2 * estimate * k^3)| ≤
      t * (η^2 * k^3 * radius + 8 * η^4 * k^5) := by
  have he : truth / η - (c * k + η^2 * estimate * k^3) =
      (truth - (c * (η * k) + d * (η * k)^3)) / η + (η^2 * k^3) * (d - estimate) := by
    field_simp [hη.ne']
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hη, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η^2 * k^3)]
  have h := add_le_add (div_le_div_of_nonneg_right hmode hη.le)
    (mul_le_mul_of_nonneg_left hestimate (by positivity : 0 ≤ η^2 * k^3))
  refine h.trans ?_
  apply le_of_eq
  field_simp [hη.ne']
  ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
