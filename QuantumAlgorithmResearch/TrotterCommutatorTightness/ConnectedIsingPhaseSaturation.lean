import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingActualSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- A bounded-step finite path crosses a level with bounded overshoot. -/
theorem bounded_path_crossing (u : ℕ → ℝ) (N : ℕ) (a d : ℝ)
    (hd : 0 ≤ d) (hstart : u 0 ≤ a) (hend : a ≤ u N)
    (hstep : ∀ k < N, u (k+1) ≤ u k + d) :
    ∃ k ≤ N, a ≤ u k ∧ u k ≤ a+d := by
  let h : ∃ k : ℕ, k ≤ N ∧ a ≤ u k := ⟨N,le_rfl,hend⟩
  let k := Nat.find h
  have hk : k ≤ N ∧ a ≤ u k := Nat.find_spec h
  refine ⟨k,hk.1,hk.2,?_⟩
  by_cases hz : k=0
  · rw [hz]
    linarith
  · have hpos : 0 < k := Nat.pos_of_ne_zero hz
    have hmin : ¬ (k-1 ≤ N ∧ a ≤ u (k-1)) := Nat.find_min h (by omega)
    have hlo : u (k-1) < a := lt_of_not_ge (fun he => hmin ⟨by omega,he⟩)
    have hb := hstep (k-1) (by omega)
    have he : k-1+1=k := by omega
    rw [he] at hb
    linarith

def angleSweep {n : ℕ} (angles : Fin n → ℝ) (k : ℕ) : ℝ :=
  -(∑ j, angles j)/2 + ∑ j : Fin n, if j.val < k then angles j else 0

def sweepSigns {n : ℕ} (k : ℕ) : Fin n → Bool := fun j => decide (k ≤ j.val)

theorem angleSweep_zero {n : ℕ} (angles : Fin n → ℝ) :
    angleSweep angles 0 = -(∑ j, angles j)/2 := by simp [angleSweep]

theorem angleSweep_end {n : ℕ} (angles : Fin n → ℝ) :
    angleSweep angles n = (∑ j, angles j)/2 := by
  simp only [angleSweep, Fin.is_lt, if_true]
  ring

theorem signedAngle_sweep {n : ℕ} (angles : Fin n → ℝ) (k : ℕ) :
    signedAngle angles (sweepSigns k) / 2 = angleSweep angles k := by
  have he (j : Fin n) : signValue (sweepSigns k j)*angles j =
      2*(if j.val < k then angles j else 0)-angles j := by
    by_cases hj : j.val < k
    · simp [sweepSigns, signValue, show ¬ k ≤ j.val by omega, hj]
      ring
    · simp [sweepSigns, signValue, show k ≤ j.val by omega, hj]
  simp only [signedAngle, he, angleSweep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem angleSweep_step {n : ℕ} (angles : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    angleSweep angles (k+1) = angleSweep angles k + angles ⟨k,hk⟩ := by
  have he : (∑ j : Fin n, if j.val < k+1 then angles j else 0) =
      (∑ j : Fin n, if j.val < k then angles j else 0)+angles ⟨k,hk⟩ := by
    have hp (j : Fin n) : (if j.val < k+1 then angles j else 0) =
        (if j.val < k then angles j else 0)+(if j=⟨k,hk⟩ then angles j else 0) := by
      by_cases hj : j.val < k
      · have hne : j ≠ ⟨k,hk⟩ := fun h => by subst j; simp at hj
        simp [hj,hne,show j.val < k+1 by omega]
      · by_cases hje : j = ⟨k,hk⟩
        · subst j; simp
        · have hv : ¬ j.val < k+1 := by
            intro hh
            apply hje
            apply Fin.ext
            change j.val = k
            omega
          simp [hj,hje,hv]
    simp only [hp, Finset.sum_add_distrib]
    simp
  simp only [angleSweep,he]
  ring


/-- Every level between the initial and final phase has a genuine sign witness. -/
theorem signed_phase_crossing {n : ℕ} (angles : Fin n → ℝ) (d a : ℝ)
    (hd : 0 ≤ d) (hstep : ∀ j, angles j ≤ d)
    (hstart : -(∑ j, angles j)/2 ≤ a) (hend : a ≤ (∑ j, angles j)/2) :
    ∃ e : Fin n → Bool, a ≤ signedAngle angles e / 2 ∧
      signedAngle angles e / 2 ≤ a+d := by
  obtain ⟨k,hk,hlo,hhi⟩ := bounded_path_crossing (angleSweep angles) n a d hd
    (by simpa only [angleSweep_zero] using hstart)
    (by simpa only [angleSweep_end] using hend) (by
      intro k hk
      rw [angleSweep_step angles k hk]
      linarith [hstep ⟨k,hk⟩])
  exact ⟨sweepSigns k, by simpa only [signedAngle_sweep] using hlo,
    by simpa only [signedAngle_sweep] using hhi⟩

def liftPhaseDistance (sigma : Bool) (x : ℝ) : ℝ :=
  ‖(signValue sigma : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1‖

theorem negative_lift_distance_one (x : ℝ) (hcos : 0 ≤ Real.cos x) :
    1 ≤ liftPhaseDistance true x := by
  have h := Complex.abs_re_le_norm
    ((signValue true : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1)
  have hre : (((signValue true : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1).re) =
      -Real.cos x-1 := by
    simp [signValue, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [hre] at h
  change 1 ≤ ‖(signValue true : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1‖
  have ha : |-Real.cos x-1| = Real.cos x+1 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [ha] at h
  linarith

theorem positive_lift_distance_one (x : ℝ) (hcos : Real.cos x ≤ 0) :
    1 ≤ liftPhaseDistance false x := by
  have h := Complex.abs_re_le_norm
    ((signValue false : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1)
  have hre : (((signValue false : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1).re) =
      Real.cos x-1 := by
    simp [signValue, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [hre, abs_of_nonpos (by linarith : Real.cos x-1 ≤ 0)] at h
  change 1 ≤ ‖(signValue false : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) - 1‖
  linarith

theorem positive_lift_distance_sine (x : ℝ) :
    liftPhaseDistance false x = 2 * |Real.sin (x/2)| := by
  simp only [liftPhaseDistance, signValue, Bool.false_eq_true, if_false,
    Complex.ofReal_one, one_mul]
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  norm_num [neg_div, Real.sin_neg, abs_neg]

/-- Heterogeneous angles and both global lift signs; no many-body no-wrap assumption. -/
theorem signed_phase_saturation {n : ℕ} (angles : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ angles j) (hsmall : ∀ j, angles j ≤ Real.pi/6) (sigma : Bool) :
    ∃ e : Fin n → Bool,
      min ((∑ j, angles j)/Real.pi) 1 ≤
        liftPhaseDistance sigma (signedAngle angles e / 2) := by
  have hsum : 0 ≤ ∑ j, angles j := Finset.sum_nonneg (fun j _ => h0 j)
  have hpi := Real.pi_pos
  cases sigma with
  | true =>
    obtain ⟨e,hlo,hhi⟩ := signed_phase_crossing angles (Real.pi/6) 0
      (by positivity) hsmall (by linarith) (by linarith)
    refine ⟨e,(min_le_right _ _).trans (negative_lift_distance_one _ ?_)⟩
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  | false =>
    by_cases hshort : (∑ j, angles j)/2 ≤ Real.pi/2
    · let e : Fin n → Bool := fun _ => false
      have he : signedAngle angles e = ∑ j, angles j := by simp [signedAngle,e,signValue]
      refine ⟨e,?_⟩
      rw [he, positive_lift_distance_sine]
      have hs := Real.mul_le_sin (show 0 ≤ (∑ j, angles j)/2/2 by positivity)
        (show (∑ j, angles j)/2/2 ≤ Real.pi/2 by linarith)
      calc
        min ((∑ j, angles j)/Real.pi) 1 ≤ (∑ j, angles j)/Real.pi := min_le_left _ _
        _ = 2*((2/Real.pi)*((∑ j, angles j)/2/2)) := by ring
        _ ≤ 2*Real.sin ((∑ j, angles j)/2/2) := by linarith
        _ ≤ 2*|Real.sin ((∑ j, angles j)/2/2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    · obtain ⟨e,hlo,hhi⟩ := signed_phase_crossing angles (Real.pi/6) (Real.pi/2)
        (by positivity) hsmall (by linarith) (by linarith)
      refine ⟨e,(min_le_right _ _).trans (positive_lift_distance_one _ ?_)⟩
      apply Real.cos_nonpos_of_pi_div_two_le_of_le hlo
      linarith


/-- Conditional original-program lower bound: the small angles may have an
arbitrarily large sum; no full-spin no-wrap assumption is made. -/
theorem actual_ising_angle_sum_lower (n k : ℕ) (t : ℝ) (r : ℕ)
    (Q : SingleParticle n) (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ)
    (hE : relativeRealWord n k t r = NormedSpace.exp (frameNormal Q angles))
    (h0 : ∀ j, 0 ≤ angles j) (hsmall : ∀ j, angles j ≤ Real.pi/6) :
    min ((∑ j, angles j)/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  obtain ⟨sigma,hw⟩ := actual_ising_signed_phase_witnesses n k t r Q hQ angles hE
  obtain ⟨e,he⟩ := signed_phase_saturation angles h0 hsmall sigma
  have hid : (-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ) =
      -Complex.I * ((signedAngle angles e / 2 : ℝ) : ℂ) := by push_cast; ring
  have hb := hw e
  rw [hid] at hb
  exact he.trans hb

#print axioms bounded_path_crossing
#print axioms angleSweep_zero
#print axioms angleSweep_end
#print axioms signedAngle_sweep
#print axioms angleSweep_step
#print axioms signed_phase_crossing
#print axioms negative_lift_distance_one
#print axioms positive_lift_distance_one
#print axioms positive_lift_distance_sine
#print axioms signed_phase_saturation
#print axioms actual_ising_angle_sum_lower
end TrotterConnectedIsingResearch
