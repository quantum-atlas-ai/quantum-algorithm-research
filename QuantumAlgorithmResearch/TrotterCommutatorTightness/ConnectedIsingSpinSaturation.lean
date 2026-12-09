import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinDiagonalization
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPhaseSaturation
import Mathlib.Analysis.Matrix.PosDef
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Saturation from actual spin spectral cuts, without a real normal frame.
An extensive spectral or normalized Rayleigh witness is still a separate input. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

theorem spin_eigenmatrix {n : ℕ} (K : SingleParticle n) (V : Register n)
    (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (j : Fin n → Fin 2) :
    ∃ P : Register n, P ≠ 0 ∧ rho K * P = (-Complex.I * (lam j : ℂ)) • P := by
  classical
  let P : Register n := V * Matrix.single j j 1
  have hn : P ≠ 0 := by
    intro hz
    have h := congrArg (fun A : Register n => (Vᴴ * A) j j) hz
    simp only [P, ← mul_assoc, hV, one_mul, mul_zero, Matrix.single_apply_same,
      Matrix.zero_apply] at h
    exact one_ne_zero h
  have hv := congrArg (fun A : Register n => V * A) hd
  simp only [mul_assoc, ← Matrix.mul_assoc V Vᴴ, hVV, one_mul] at hv
  have hs : diagonal (fun a => -Complex.I * (lam a : ℂ)) * Matrix.single j j 1 =
      (-Complex.I * (lam j : ℂ)) • Matrix.single j j 1 := by
    ext a b
    by_cases ha : a = j
    · subst a; simp
    · simp [Matrix.diagonal_mul, Matrix.single, Ne.symm ha]
  refine ⟨P, hn, ?_⟩
  change rho K * (V * Matrix.single j j 1) = _
  rw [← mul_assoc, hv, mul_assoc, hs, Matrix.mul_smul]

theorem spin_lift_phase_error_le {n : ℕ} (K : SingleParticle n) (V : Register n)
    (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (sigma : Bool) (j : Fin n → Fin 2) :
    liftPhaseDistance sigma (lam j) ≤
      ‖signValue sigma • NormedSpace.exp (rho K) - (1 : Register n)‖ := by
  obtain ⟨P, hn, he⟩ := spin_eigenmatrix K V hVV hV lam hd j
  apply eigenmatrix_scalar_norm_le _ P _ hn
  rw [sub_mul, Matrix.smul_mul, exp_right_eigenmatrix _ _ _ he, one_mul]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- Both possible spin lifts saturate using the actual spectral crossing bound.
There is no bound on the total spin spectral diameter. -/
theorem spin_spectral_phase_saturation {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (ht : ∑ j, lam j = 0) (hsmall : ‖K‖ ≤ Real.pi / 6)
    (a : ℝ) (ha : 0 ≤ a) (hw : ∃ j, a ≤ lam j) (sigma : Bool) :
    ∃ j, min (2*a/Real.pi) 1 ≤ liftPhaseDistance sigma (lam j) := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨lo, hlo⟩ : ∃ j, lam j ≤ 0 := by
    by_contra hn
    push Not at hn
    have hp := Finset.sum_pos (fun j (_ : j ∈ Finset.univ) => hn j) Finset.univ_nonempty
    linarith
  obtain ⟨hi, hhi⟩ := hw
  cases sigma with
  | true =>
    by_cases hz : lam lo = 0
    · refine ⟨lo, (min_le_right _ _).trans (negative_lift_distance_one _ ?_)⟩
      simp [hz]
    · obtain ⟨j,hj,hj'⟩ := spin_spectral_crossing K hK V hVV hV lam hd 0 lo hi
        (lt_of_le_of_ne hlo hz) (ha.trans hhi)
      refine ⟨j, (min_le_right _ _).trans (negative_lift_distance_one _ ?_)⟩
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  | false =>
    obtain ⟨top, _, htop⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
    have htopa : a ≤ lam top := hhi.trans (htop hi (Finset.mem_univ _))
    by_cases hshort : lam top ≤ Real.pi / 2
    · refine ⟨top, ?_⟩
      rw [positive_lift_distance_sine]
      have hs := Real.mul_le_sin (show 0 ≤ lam top/2 by linarith)
        (show lam top/2 ≤ Real.pi/2 by linarith)
      calc
        min (2*a/Real.pi) 1 ≤ 2*a/Real.pi := min_le_left _ _
        _ ≤ 2*lam top/Real.pi := by gcongr
        _ = 2*((2/Real.pi)*(lam top/2)) := by ring
        _ ≤ 2*Real.sin (lam top/2) := by linarith
        _ ≤ 2*|Real.sin (lam top/2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    · obtain ⟨j,hj,hj'⟩ := spin_spectral_crossing K hK V hVV hV lam hd
        (Real.pi/2) lo top (by linarith) (le_of_not_ge hshort)
      refine ⟨j, (min_le_right _ _).trans (positive_lift_distance_one _ ?_)⟩
      apply Real.cos_nonpos_of_pi_div_two_le_of_le hj
      linarith

/-- The actual spin spectral maximum gives a positive semidefinite upper bound. -/
theorem spin_diagonal_upper_psd {n : ℕ} (K : SingleParticle n)
    (V : Register n) (hVV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ))) :
    ∃ j, ((lam j : ℂ) • (1 : Register n) - spinHamiltonian K).PosSemidef := by
  classical
  obtain ⟨top, _, htop⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  have hr : rho K = V * diagonal (fun a => -Complex.I * (lam a : ℂ)) * Vᴴ := by
    have h := congrArg (fun A : Register n => V * A * Vᴴ) hd
    simpa only [mul_assoc, ← Matrix.mul_assoc V Vᴴ, hVV, one_mul, mul_one] using! h
  have hh : spinHamiltonian K = V * diagonal (fun a => (lam a : ℂ)) * Vᴴ := by
    rw [spinHamiltonian, hr, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1
    congr 1
    ext a b
    simp [Matrix.diagonal_apply, ← mul_assoc]
  have hp : (diagonal (fun a => ((lam top - lam a : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro a
    change (0 : ℂ) ≤ ((lam top - lam a : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (htop a (Finset.mem_univ _)))
  have hpd := hp.mul_mul_conjTranspose_same V
  have hm : V * diagonal (fun a => ((lam top - lam a : ℝ) : ℂ)) * Vᴴ =
      (lam top : ℂ) • (1 : Register n) - spinHamiltonian K := by
    rw [hh, show diagonal (fun a => ((lam top - lam a : ℝ) : ℂ)) =
      (lam top : ℂ) • (1 : Register n) - diagonal (fun a => (lam a : ℂ)) by
        ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp_all]
    rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hVV]
  rw [hm] at hpd
  exact ⟨top, hpd⟩

/-- A genuine unit vector supplies the required large actual spin eigenvalue. -/
theorem unit_rayleigh_spin_eigenvalue {n : ℕ} (K : SingleParticle n)
    (V : Register n) (hVV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (psi : EuclideanSpace ℂ (Fin n → Fin 2)) (hpsi : ‖psi‖ = 1) :
    ∃ j, (star (fun a => psi a) ⬝ᵥ (spinHamiltonian K).mulVec (fun a => psi a)).re ≤
      lam j := by
  obtain ⟨top, hpd⟩ := spin_diagonal_upper_psd K V hVV lam hd
  have h := hpd.re_dotProduct_nonneg (fun a => psi a)
  have hnorm : (star (fun a => psi a) ⬝ᵥ (fun a => psi a)) = 1 := by
    rw [dotProduct_comm]
    rw [← EuclideanSpace.inner_eq_star_dotProduct psi psi,
      inner_self_eq_norm_sq_to_K, hpsi]
    norm_num
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at h
  change 0 ≤ (↑(lam top) - (star (fun a => psi a) ⬝ᵥ
    (spinHamiltonian K).mulVec (fun a => psi a))).re at h
  rw [Complex.sub_re, Complex.ofReal_re] at h
  exact ⟨top, by linarith⟩

/-- Both lifts of the actual quadratic generator obey a saturated Rayleigh lower bound.
The unit vector is visible, and no orthogonal single-particle frame is supplied. -/
theorem spin_unit_rayleigh_saturation {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (hsmall : ‖K‖ ≤ Real.pi/6)
    (psi : EuclideanSpace ℂ (Fin n → Fin 2)) (hpsi : ‖psi‖ = 1)
    (a : ℝ) (ha : 0 ≤ a)
    (hw : a ≤ (star (fun j => psi j) ⬝ᵥ
      (spinHamiltonian K).mulVec (fun j => psi j)).re) (sigma : Bool) :
    min (2*a/Real.pi) 1 ≤
      ‖signValue sigma • NormedSpace.exp (rho K) - (1 : Register n)‖ := by
  obtain ⟨V, lam, hVV, hV, hd, ht⟩ := exists_spin_diagonalization K hK
  obtain ⟨j,hj⟩ := unit_rayleigh_spin_eigenvalue K V hVV lam hd psi hpsi
  obtain ⟨w,hw⟩ := spin_spectral_phase_saturation K hK V hVV hV lam hd ht hsmall a ha
    ⟨j,hw.trans hj⟩ sigma
  exact hw.trans (spin_lift_phase_error_le K V hVV hV lam hd sigma w)

/-- Original-program consumer. Only the controlled real logarithm and a unit-state
Rayleigh witness remain inputs; canonical angles and full-spin no-wrap do not. -/
theorem actual_ising_unit_rayleigh_lower (n k : ℕ) (t : ℝ) (r : ℕ)
    (K : SingleParticle n) (hK : IsSkew K)
    (hE : relativeRealWord n k t r = NormedSpace.exp K)
    (hsmall : ‖K‖ ≤ Real.pi/6)
    (psi : EuclideanSpace ℂ (Fin n → Fin 2)) (hpsi : ‖psi‖ = 1)
    (a : ℝ) (ha : 0 ≤ a)
    (hw : a ≤ (star (fun j => psi j) ⬝ᵥ
      (spinHamiltonian K).mulVec (fun j => psi j)).re) :
    min (2*a/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  have hl := ising_relative_vs_quadratic_lift n k t r K hK hE
  have hs : ∃ sigma : Bool, relativeSpinWord n k t r =
      signValue sigma • NormedSpace.exp (rho K) := by
    rcases hl with hp | hm
    · exact ⟨false, by simpa [signValue] using! hp⟩
    · exact ⟨true, by simpa [signValue] using! hm⟩
  obtain ⟨sigma, hs⟩ := hs
  have h := spin_unit_rayleigh_saturation K hK hsmall psi hpsi a ha hw sigma
  rw [← hs, ising_relative_error_norm] at h
  exact h

#print axioms spin_eigenmatrix
#print axioms spin_lift_phase_error_le
#print axioms spin_spectral_phase_saturation
#print axioms spin_diagonal_upper_psd
#print axioms unit_rayleigh_spin_eigenvalue
#print axioms spin_unit_rayleigh_saturation
#print axioms actual_ising_unit_rayleigh_lower
end TrotterConnectedIsingResearch
