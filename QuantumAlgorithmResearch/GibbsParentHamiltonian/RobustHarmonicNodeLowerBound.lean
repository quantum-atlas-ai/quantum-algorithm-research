import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockLowerBound
import Mathlib.Algebra.Order.Chebyshev

/-! Quantitative obstruction to matching a coercive harmonic Toeplitz block
with too few phase nodes. Signed weights, repeated nodes and zero weights are allowed. -/

open Polynomial
open scoped BigOperators ComplexConjugate
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Hermitian quadratic testing, meaningful also for a non-Hermitian error matrix. -/
noncomputable def harmonicGramTest {n : ℕ} (T : Fin n → Fin n → ℂ) (a : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (a i) * T i j * a j

/-- Entrywise complex error controls the full quadratic test in dimension n. -/
theorem harmonicGramTest_error {n : ℕ} (T Q : Fin n → Fin n → ℂ)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, ‖T i j - Q i j‖ ≤ e) (a : Fin n → ℂ) :
    ‖harmonicGramTest T a - harmonicGramTest Q a‖ ≤
      e * n * ∑ i, ‖a i‖^2 := by
  have hdiff : harmonicGramTest T a - harmonicGramTest Q a =
    ∑ i, ∑ j, conj (a i) * (T i j - Q i j) * a j := by
    simp only [harmonicGramTest, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    _ ≤ ∑ i, ‖∑ j, conj (a i) * (T i j - Q i j) * a j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖conj (a i) * (T i j - Q i j) * a j‖ :=
      Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖a i‖ * e * ‖a j‖ := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      simp only [norm_mul, Complex.norm_conj]
      gcongr
      exact h i j
    _ = e * (∑ i, ‖a i‖)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ e * (n * ∑ i, ‖a i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ he
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
        (fun i => ‖a i‖))
    _ = _ := by ring

/-- A nonzero test killing Q and a coercive target force an entrywise error floor. -/
theorem harmonicGram_error_floor_of_null {n : ℕ} (T Q : Fin n → Fin n → ℂ)
    {L e : ℝ} (he : 0 ≤ e) (h : ∀ i j, ‖T i j - Q i j‖ ≤ e)
    (hT : ∀ a, L * (∑ i, ‖a i‖^2) ≤ (harmonicGramTest T a).re)
    (a : Fin n → ℂ) (ha : a ≠ 0) (hz : harmonicGramTest Q a = 0) :
    L ≤ e * n := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  have hnorm : 0 < ∑ i, ‖a i‖^2 := Finset.sum_pos'
    (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
  have hupper := harmonicGramTest_error T Q he h a
  rw [hz, sub_zero] at hupper
  exact le_of_mul_le_mul_right
    ((hT a).trans ((Complex.re_le_norm _).trans hupper)) hnorm

/-- The (r+1) square harmonic block of a rule with only r atoms. -/
noncomputable def harmonicNodeGram {r : ℕ} (z : Fin r → ℂ) (w : Fin r → ℝ)
    (i j : Fin (r+1)) : ℂ := ∑ k, (w k : ℂ) * conj ((z k)^i.val) * (z k)^j.val

/-- The zero test is constructed from the coefficients of the monic polynomial
whose roots are all the r proposed nodes. No rank or kernel premise is assumed. -/
theorem harmonicNodeGram_has_null {r : ℕ} (z : Fin r → ℂ) (w : Fin r → ℝ) :
    ∃ a : Fin (r+1) → ℂ, a ≠ 0 ∧ harmonicGramTest (harmonicNodeGram z w) a = 0 := by
  classical
  let p := harmonicClock_annihilator z
  obtain ⟨hd,hn,hroot⟩ := harmonicClock_annihilator_spec z
  change p.natDegree = r at hd
  let a := fun i : Fin (r+1) => p.coeff i.val
  have htop : a (Fin.last r) ≠ 0 := by
    change p.coeff r ≠ 0
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  have heval (k : Fin r) : (∑ j, a j * (z k)^j.val) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range (r+1), p.coeff j * (z k)^j :=
        Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (z k)^j) _
      _ = p.eval (z k) := by
        conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (n := r+1) (by change p.natDegree < r+1; omega)]
        simp [eval_finsetSum]
      _ = 0 := hroot k
  refine ⟨a, fun h => htop (congrFun h _), ?_⟩
  apply Finset.sum_eq_zero
  intro i _
  calc
    (∑ j, conj (a i) * harmonicNodeGram z w i j * a j) =
        ∑ k, (conj (a i) * (w k : ℂ) * conj ((z k)^i.val)) * ∑ j, a j * (z k)^j.val := by
      simp only [harmonicNodeGram, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      ring
    _ = 0 := by simp [heval]

/-- Every r-node table has entrywise error at least L/(r+1) against any target
harmonic block with coercivity L. This applies directly to an actual clock block
once a quantitative lower eigenvalue is provided. -/
theorem harmonicNodeGram_entry_error_ge {r : ℕ} (z : Fin r → ℂ) (w : Fin r → ℝ)
    (T : Fin (r+1) → Fin (r+1) → ℂ) {L e : ℝ} (he : 0 ≤ e)
    (hT : ∀ a, L * (∑ i, ‖a i‖^2) ≤ (harmonicGramTest T a).re)
    (herr : ∀ i j, ‖T i j - harmonicNodeGram z w i j‖ ≤ e) :
    L / ((r:ℝ)+1) ≤ e := by
  obtain ⟨a,ha,hz⟩ := harmonicNodeGram_has_null z w
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using
    harmonicGram_error_floor_of_null T _ he herr hT a ha hz

#print axioms harmonicNodeGram_entry_error_ge
end QuantumAlgorithmResearch.GibbsParentHamiltonian
