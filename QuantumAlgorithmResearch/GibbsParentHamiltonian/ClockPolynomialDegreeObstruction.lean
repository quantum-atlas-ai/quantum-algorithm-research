import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeNodeGaussClock
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockLowerBound

/-! A degree obstruction for polynomial moments of the actual parent-time law.
The witness is a polynomial, not an assertion that every physical parent or
its least positive eigenvalue can distinguish the two clocks. -/
open Set Polynomial MeasureTheory
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem clockPolynomial_integrable (p : ℝ[X]) :
    Integrable p.eval (physicalConvolvedTimeLaw 1) := by
  have he : p.eval = fun u => ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i*u^i := by
    funext u
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n:=p.natDegree+1) (by omega)]
    simp [eval_finsetSum]
  rw [he]
  exact integrable_finsetSum _ fun i _ => (varianceClock_unit_pow_integrable i).const_mul _

/-- Any m proposed nodes, including repeats, are annihilated by a nonnegative
degree-2m monic square with strictly positive true expectation. Any real weights
give exactly zero for this same test polynomial. -/
theorem physicalClock_polynomial_obstruction {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (t w : Fin m → ℝ) :
    ∃ p : ℝ[X], p.natDegree = 2*m ∧ (∀ u, 0 ≤ p.eval u) ∧
      (∑ i, w i * p.eval (t i)) = 0 ∧
      0 < ∫ u, p.eval u ∂physicalConvolvedTimeLaw β := by
  classical
  rw [physicalConvolvedTimeLaw_eq_unit hβ]
  let q : ℝ[X] := ∏ i, (X-C (t i))
  have hdeg : q.natDegree = m := by simp [q]
  have hzero (i) : q.eval (t i) = 0 := by
    rw [show q = ∏ i, (X-C (t i)) by rfl,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨u,hu⟩ := (Set.finite_range t).exists_notMem
  have hnon : q.eval u ≠ 0 := by
    rw [show q = ∏ i, (X-C (t i)) by rfl,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun h => hu ⟨i,h.symm⟩
  have hpos (u : ℝ) : 0 ≤ (q^2).eval u := by simp only [eval_pow]; positivity
  letI := harmonicClock_isOpenPosMeasure (β:=1) (by norm_num)
  refine ⟨q^2,by rw [natDegree_pow,hdeg],hpos,?_,?_⟩
  · simp only [eval_pow,hzero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Finset.sum_const_zero]
  · exact integral_pos_of_integrable_nonneg_nonzero (q^2).continuous (clockPolynomial_integrable _)
      hpos (x:=u) (by simpa only [eval_pow,ne_eq,pow_eq_zero_iff,OfNat.ofNat_ne_zero,not_false_eq_true] using hnon)

/-- Degree 2m exactness is impossible even with signed weights, repeated nodes,
and no normalization assumption. -/
theorem physicalClock_not_exact_degree_twice_card {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (t w : Fin m → ℝ) :
    ¬ ∀ p : ℝ[X], p.natDegree ≤ 2*m →
      (∑ i, w i*p.eval (t i)) = ∫ u, p.eval u ∂physicalConvolvedTimeLaw β := by
  intro hm
  obtain ⟨p,hd,_,hz,hp⟩ := physicalClock_polynomial_obstruction hβ m t w
  exact hp.ne' ((hm p hd.le).symm.trans hz)

theorem twoClockNodes_not_exact_quartics {β : ℝ} (hβ : 0 < β) (t w : Fin 2 → ℝ) :
    ¬ ∀ p : ℝ[X], p.natDegree ≤ 4 →
      (∑ i, w i*p.eval (t i)) = ∫ u, p.eval u ∂physicalConvolvedTimeLaw β :=
  physicalClock_not_exact_degree_twice_card hβ 2 t w

theorem threeClockNodes_not_exact_sextics {β : ℝ} (hβ : 0 < β) (t w : Fin 3 → ℝ) :
    ¬ ∀ p : ℝ[X], p.natDegree ≤ 6 →
      (∑ i, w i*p.eval (t i)) = ∫ u, p.eval u ∂physicalConvolvedTimeLaw β :=
  physicalClock_not_exact_degree_twice_card hβ 3 t w

#print axioms physicalClock_not_exact_degree_twice_card
end QuantumAlgorithmResearch.GibbsParentHamiltonian
