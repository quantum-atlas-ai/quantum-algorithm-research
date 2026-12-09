module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_hankel_block_difference_entry (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ)
    (hε : 0≤ε) (hc : ∀ j, |c j-c' j|≤ε) :
    ∀ i j, |(rhwHankelBlock d k c-rhwHankelBlock d k c') i j|≤ε := by
  have hh (i j : Fin (d-k+1)) : |rhwHankelMatrix d k c i j-rhwHankelMatrix d k c' i j|≤ε := by
    unfold rhwHankelMatrix
    split_ifs with h
    · exact hc _
    · simpa only [sub_self,abs_zero] using hε
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simpa only [Matrix.sub_apply,rhwHankelBlock,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply,sub_self,abs_zero] using hε
  · exact hh i j
  · have he : -rhwHankelMatrix d k c i j-(-rhwHankelMatrix d k c' i j)=
        -(rhwHankelMatrix d k c i j-rhwHankelMatrix d k c' i j) := by ring
    simpa only [Matrix.sub_apply,rhwHankelBlock,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,he,abs_neg] using hh i j
  · simpa only [Matrix.sub_apply,rhwHankelBlock,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,sub_self,abs_zero] using hε

theorem rhw_hankel_block_difference_bound (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ)
    (hε : 0≤ε) (hc : ∀ j, |c j-c' j|≤ε) (x : RHWHankelSpace d k) :
    ‖(rhwHankelBlock d k c-rhwHankelBlock d k c').toEuclideanLin x‖≤4*((d+1:ℕ):ℝ)^2*ε*‖x‖ := by
  have h := rhw_hankel_matrix_operator_bound _ ε hε (rhw_hankel_block_difference_entry d k c c' ε hε hc) x
  have hn : Fintype.card (RHWHankelIndex d k)≤2*(d+1) := by
    simp only [RHWHankelIndex,Fintype.card_sum,Fintype.card_fin]
    omega
  have hnR : (Fintype.card (RHWHankelIndex d k):ℝ)≤2*((d+1:ℕ):ℝ) := by exact_mod_cast hn
  have hsq := (sq_le_sq₀ (by positivity : 0≤(Fintype.card (RHWHankelIndex d k):ℝ)) (by positivity : 0≤2*((d+1:ℕ):ℝ))).2 hnR
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hε) (norm_nonneg x)
  apply h.trans
  nlinarith only [hm]

theorem rhw_hankel_resolvent_bound (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ)
    (hε : 0≤ε) (hc : ∀ j, |c j-c' j|≤ε) (y : RHWHankelSpace d k) :
    ‖rhwHankelSolve d k c y-rhwHankelSolve d k c' y‖≤4*((d+1:ℕ):ℝ)^2*ε*‖y‖ := by
  let x := rhwHankelSolve d k c y
  let x' := rhwHankelSolve d k c' y
  have hs := (rhw_hankel_solve_certificate d k c).2.2.2 y
  have hs' := (rhw_hankel_solve_certificate d k c').2.2.2 y
  have hY : x'+(rhwHankelBlock d k c').toEuclideanLin x'=y := hs'.1
  have he : rhwHankelSystem d k c (x-x')=(rhwHankelBlock d k c'-rhwHankelBlock d k c).toEuclideanLin x' := by
    calc
      _ = rhwHankelSystem d k c x-rhwHankelSystem d k c x' := map_sub _ _ _
      _ = y-(x'+(rhwHankelBlock d k c).toEuclideanLin x') := by rw [hs.1]; rfl
      _ = (x'+(rhwHankelBlock d k c').toEuclideanLin x')-(x'+(rhwHankelBlock d k c).toEuclideanLin x') := by rw [hY]
      _ = (rhwHankelBlock d k c').toEuclideanLin x'-(rhwHankelBlock d k c).toEuclideanLin x' := by abel
      _ = _ := by rw [map_sub]; rfl
  have hlo := rhw_hankel_real_lower (rhwHankelBlock d k c).toEuclideanLin (rhw_hankel_linear_skew d k c) (x-x')
  change ‖x-x'‖≤‖rhwHankelSystem d k c (x-x')‖ at hlo
  rw [he] at hlo
  have hc' (j : Fin (d+1)) : |c' j-c j|≤ε := by simpa only [abs_sub_comm] using hc j
  have hM := rhw_hankel_block_difference_bound d k c' c ε hε hc' x'
  have hbound : 4*((d+1:ℕ):ℝ)^2*ε*‖x'‖≤4*((d+1:ℕ):ℝ)^2*ε*‖y‖ :=
    mul_le_mul_of_nonneg_left hs'.2.2 (by positivity)
  exact hlo.trans (hM.trans hbound)

/-- G561: full solution and both quotient coordinates share the same resolvent bound. -/
theorem rhw_hankel_solution_stability : ∀ (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ),
  0≤ε → (∀ j : Fin (d+1), |c j-c' j|≤ε) →
  (∀ y : RHWHankelSpace d k, ‖rhwHankelSolve d k c y-rhwHankelSolve d k c' y‖≤
    4*((d+1:ℕ):ℝ)^2*ε*‖y‖) ∧
  |rhwHankelA d k c-rhwHankelA d k c'|≤4*((d+1:ℕ):ℝ)^2*ε ∧
  |rhwHankelB d k c-rhwHankelB d k c'|≤4*((d+1:ℕ):ℝ)^2*ε := by
  intro d k c c' ε hε hc
  have h := rhw_hankel_resolvent_bound d k c c' ε hε hc (rhwHankelUnit d k)
  have he : ‖rhwHankelUnit d k‖=1 := by simp [rhwHankelUnit]
  rw [he,mul_one] at h
  refine ⟨rhw_hankel_resolvent_bound d k c c' ε hε hc,?_,?_⟩
  · have hp := PiLp.norm_apply_le (rhwHankelSolution d k c-rhwHankelSolution d k c') (Sum.inl (⟨0,by omega⟩:Fin (d-k+1)))
    change |rhwHankelA d k c-rhwHankelA d k c'|≤‖rhwHankelSolution d k c-rhwHankelSolution d k c'‖ at hp
    exact hp.trans h
  · have hp := PiLp.norm_apply_le (rhwHankelSolution d k c-rhwHankelSolution d k c') (Sum.inr (⟨0,by omega⟩:Fin (d-k+1)))
    change |rhwHankelB d k c-rhwHankelB d k c'|≤‖rhwHankelSolution d k c-rhwHankelSolution d k c'‖ at hp
    exact hp.trans h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
