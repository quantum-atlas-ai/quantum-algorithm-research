module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.RealExpPolyZeros

@[expose] public section

/-! A global cardinal bound for selected real zeros, with no sorting or
simplicity assumption on the real exponents. -/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators

theorem card_zeros_real_exp_sum_lt {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∃ t : ℝ, (∑ j ∈ s, a j * Real.exp (b j*t)) ≠ 0)
    (u : Finset ℝ) (hu : ∀ t ∈ u, (∑ j ∈ s, a j * Real.exp (b j*t)) = 0) :
    u.card < s.card := by
  classical
  induction s using Finset.induction_on generalizing a b u with
  | empty => simp at h
  | @insert i s hi ih =>
    let G := fun t : ℝ => a i+∑ j ∈ s,a j*Real.exp ((b j-b i)*t)
    have hf (t) : (∑ j ∈ insert i s,a j*Real.exp (b j*t))=Real.exp (b i*t)*G t := by
      rw [Finset.sum_insert hi]
      dsimp only [G]
      rw [mul_add,Finset.mul_sum,mul_comm (Real.exp _) (a i)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm,← Real.exp_add,show b i*t+(b j-b i)*t=b j*t by ring]
    have hc : Differentiable ℝ G := by dsimp only [G]; fun_prop
    have hd (t) : deriv G t = ∑ j ∈ s,(a j*(b j-b i))*Real.exp ((b j-b i)*t) := by
      dsimp only [G]
      simp (disch := fun_prop) [deriv_fun_sum,deriv_exp]
      exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨x,hx⟩ := h
    have hxg : G x ≠ 0 := fun hz => hx (by rw [hf,hz,mul_zero])
    have hgz (t) (ht : t ∈ u) : G t = 0 :=
      (mul_eq_zero.mp ((hf t).symm.trans (hu t ht))).resolve_left (Real.exp_ne_zero _)
    rw [Finset.card_insert_of_notMem hi]
    by_cases hder : ∃ t, deriv G t ≠ 0
    · have hr := finite_zeros_real_exp_sum s (fun j => a j*(b j-b i)) (fun j => b j-b i)
        (by simpa only [hd] using hder)
      let R := hr.toFinset
      have hcard := ih (fun j => a j*(b j-b i)) (fun j => b j-b i)
        (by simpa only [hd] using hder) R (fun _ ht => hr.mem_toFinset.mp ht)
      have hle : u.card ≤ R.card+1 := Finset.card_le_of_interleaved (fun j hj k hk hjk _ => by
        obtain ⟨c,hc1,hc2⟩ := exists_deriv_eq_zero hjk hc.continuous.continuousOn
          ((hgz j hj).trans (hgz k hk).symm)
        exact ⟨c,hr.mem_toFinset.mpr ((hd c).symm.trans hc2),hc1⟩)
      omega
    · have hd0 : ∀ t, deriv G t = 0 := by simpa using hder
      have hu0 : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht =>
        hxg ((is_const_of_deriv_eq_zero hc hd0 x t).trans (hgz t ht)))
      simp [hu0]

theorem card_zeros_complex_exp_sum_lt {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    (h : (∑ j ∈ s, a j * (Real.exp (b j*0) : ℂ)) = 1)
    (u : Finset ℝ) (hu : ∀ t ∈ u, (∑ j ∈ s, a j * (Real.exp (b j*t) : ℂ)) = 0) :
    u.card < s.card := by
  have hre (t : ℝ) : (∑ j ∈ s, a j * (Real.exp (b j*t) : ℂ)).re =
      ∑ j ∈ s, (a j).re * Real.exp (b j*t) := by
    simp [Complex.mul_re, -Complex.ofReal_exp]
  apply card_zeros_real_exp_sum_lt s (fun j => (a j).re) b
    ⟨0,by rw [← hre, h]; exact one_ne_zero⟩ u
  intro t ht
  rw [← hre, hu t ht]; rfl

end QuantumAlgorithmResearch.GibbsParentHamiltonian
