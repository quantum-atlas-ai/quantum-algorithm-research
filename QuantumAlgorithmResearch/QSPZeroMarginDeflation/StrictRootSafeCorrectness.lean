import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeAnalytic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafePlan
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedCorrectness
set_option backward.isDefEq.respectTransparency false
/-! One canonical factor is fixed before all target precisions. Its original
margin, not a supplied root certificate, makes this actual returned polynomial
and the whole straight-line homotopy zero-free on the closed unit disk. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem root_safe_budgets (u t : ℕ) :
    let g := strictRootSafeGuard u
    let b : ℝ := 1/(2:ℝ)^g
    let e : ℝ := 1/(2:ℝ)^(t+g+2)
    e≤b/4 ∧ e/b=1/(2:ℝ)^(t+2) ∧ 2*e/b=1/(2:ℝ)^(t+1) ∧
      b/2=1/(2:ℝ)^(g+1) := by
  dsimp only
  have hb : (0:ℝ)<2^(strictRootSafeGuard u) := by positivity
  have ht : (0:ℝ)<2^(t+1) := by positivity
  have heq : 1/(2:ℝ)^(t+strictRootSafeGuard u+2)/(1/(2:ℝ)^(strictRootSafeGuard u))=
      1/(2:ℝ)^(t+2) := by
    rw [show t+strictRootSafeGuard u+2=(t+2)+strictRootSafeGuard u by omega,pow_add]
    field_simp
  refine ⟨?_,heq,?_,?_⟩
  · calc
      _ ≤ 1/(2:ℝ)^(strictRootSafeGuard u+2) := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = _ := by rw [pow_add]; norm_num; ring
  · rw [show 2*(1/(2:ℝ)^(t+strictRootSafeGuard u+2))/(1/(2:ℝ)^(strictRootSafeGuard u))=
      2*(1/(2:ℝ)^(t+strictRootSafeGuard u+2)/(1/(2:ℝ)^(strictRootSafeGuard u))) by ring,heq]
    rw [show t+2=(t+1)+1 by omega,pow_succ]
    field_simp
  · rw [pow_succ]; ring

/-- G539: actual paid output, same factor, disk lower bound, and no-zero homotopy. -/
theorem strict_root_safe_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ,
    strictRootSafeFactorSpec d (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))) Q ∧
    ∀ t : ℕ, let q := strictRootSafePolynomial d u t input
      q.natDegree≤d ∧ 0<(q.eval 0).re ∧
      (∀ z : ℂ, ‖z‖≤1 →
        ‖q.eval z-Q.eval z‖≤1/(2:ℝ)^(t+strictRootSafeGuard u+2) ∧
        1/(2:ℝ)^(strictRootSafeGuard u+1)≤‖q.eval z‖ ∧ q.eval z≠0 ∧
        ‖q.eval z/Q.eval z-1‖≤1/(2:ℝ)^(t+2) ∧
        ‖Q.eval z/q.eval z-1‖≤1/(2:ℝ)^(t+1) ∧
        (∀ s ∈ Set.Icc (0:ℝ) 1, (1-(s:ℂ))*Q.eval z+(s:ℂ)*q.eval z≠0)) := by
  intro d u input hd hP
  obtain ⟨Q,hQd,hQre,hQim,hQnz,hQcircle,hall⟩ :=
    strict_finite_retained_common_factor d u input hd hP
  refine ⟨Q,⟨hQd,hQre,hQim,hQnz,hQcircle⟩,?_⟩
  intro t
  let g := strictRootSafeGuard u
  let b : ℝ := 1/(2:ℝ)^g
  let e : ℝ := 1/(2:ℝ)^(t+g+2)
  let q := strictRootSafePolynomial d u t input
  have hb : 0<b := by dsimp [b]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  have hbudget := root_safe_budgets u t
  have heb : e≤b/4 := hbudget.1
  have hbase : ∀ z : ℂ, ‖z‖≤1 → b≤‖Q.eval z‖ :=
    strict_root_safe_disk_lower u _ Q hP hQnz hQcircle
  have hq : q=generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput (strictFiniteRetainedRun d u (t+g) input).output)) := by
    dsimp only [q,strictRootSafePolynomial,g]
    rw [strict_root_safe_output_eq]
  have hcircle : ∀ z : ℂ, ‖z‖=1 → ‖q.eval z-Q.eval z‖≤e := by
    rw [hq]
    exact (hall (t+g)).2.1
  have hdisk := strict_root_safe_perturbation Q q b e hb he heb hbase hcircle
  have hQ0 : ‖Q.eval 0‖=(Q.eval 0).re := by
    apply (sq_eq_sq₀ (norm_nonneg _) hQre.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply,hQim]
    ring
  have hqpos : 0<(q.eval 0).re := by
    have h0 := (hdisk 0 (by simp)).1
    have hmin := hbase 0 (by simp)
    rw [hQ0] at hmin
    have hre : |(q.eval 0).re-(Q.eval 0).re|≤e :=
      (Complex.abs_re_le_norm (q.eval 0-Q.eval 0)).trans h0
    have hleft := (abs_le.mp hre).1
    linarith
  refine ⟨?_,hqpos,?_⟩
  · change q.natDegree≤d
    rw [hq]
    exact (hall (t+g)).1
  · intro z hz
    have h := hdisk z hz
    have hnz : q.eval z≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0<b/2) h.2.1)
    exact ⟨h.1,by rw [←hbudget.2.2.2]; exact h.2.1,hnz,
      by rw [←hbudget.2.1]; exact h.2.2.1,
      by rw [←hbudget.2.2.1]; exact h.2.2.2.1,h.2.2.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
