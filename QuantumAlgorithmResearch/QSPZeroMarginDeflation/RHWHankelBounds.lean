module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_hankel_norm_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖≤∑ i, ‖v i‖ := by
  have he : v=∑ i, EuclideanSpace.single i (v i) := by
    ext i
    simp
  calc
    _ = ‖∑ i, EuclideanSpace.single i (v i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = _ := by simp

/-- Coarse but logarithmically harmless in the final coefficient precision. -/
theorem rhw_hankel_matrix_operator_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (C : ℝ) (hC : 0≤C) (hM : ∀ i j, |M i j|≤C)
    (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖≤(Fintype.card ι:ℝ)^2*C*‖x‖ := by
  apply (rhw_hankel_norm_le_sum _).trans
  calc
    ∑ i, ‖(M.toEuclideanLin x) i‖ ≤ ∑ i, ∑ j, ‖M i j*x j‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      change ‖∑ j, M i j*x j‖≤_
      exact norm_sum_le _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, C*‖x‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      apply Finset.sum_le_sum
      intro j _hj
      rw [norm_mul,Real.norm_eq_abs (M i j)]
      exact mul_le_mul (hM i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hC
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ]; ring


theorem rhw_hankel_mass_nonneg (d : ℕ) (c : Fin (d+1) → ℝ) : 0≤rhwHankelMass d c :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem rhw_hankel_entry_bound (d k : ℕ) (c : Fin (d+1) → ℝ) :
    ∀ i j, |rhwHankelMatrix d k c i j|≤rhwHankelMass d c := by
  intro i j
  unfold rhwHankelMatrix
  split_ifs with h
  · exact Finset.single_le_sum (fun (j : Fin (d+1)) _ => abs_nonneg (c j)) (Finset.mem_univ _)
  · simpa only [abs_zero] using rhw_hankel_mass_nonneg d c

theorem rhw_hankel_block_entry_bound (d k : ℕ) (c : Fin (d+1) → ℝ) :
    ∀ i j, |rhwHankelBlock d k c i j|≤rhwHankelMass d c := by
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simpa only [rhwHankelBlock,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply,abs_zero] using rhw_hankel_mass_nonneg d c
  · exact rhw_hankel_entry_bound d k c i j
  · simpa only [rhwHankelBlock,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,abs_neg] using rhw_hankel_entry_bound d k c i j
  · simpa only [rhwHankelBlock,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,abs_zero] using rhw_hankel_mass_nonneg d c

theorem rhw_hankel_block_bound (d k : ℕ) (c : Fin (d+1) → ℝ) (x : RHWHankelSpace d k) :
    ‖(rhwHankelBlock d k c).toEuclideanLin x‖≤4*((d+1:ℕ):ℝ)^2*rhwHankelMass d c*‖x‖ := by
  have h := rhw_hankel_matrix_operator_bound (rhwHankelBlock d k c) (rhwHankelMass d c)
    (rhw_hankel_mass_nonneg d c) (rhw_hankel_block_entry_bound d k c) x
  have hn : Fintype.card (RHWHankelIndex d k)≤2*(d+1) := by
    simp only [RHWHankelIndex,Fintype.card_sum,Fintype.card_fin]
    omega
  have hnR : (Fintype.card (RHWHankelIndex d k):ℝ)≤2*((d+1:ℕ):ℝ) := by exact_mod_cast hn
  have hsq := (sq_le_sq₀ (by positivity : 0≤(Fintype.card (RHWHankelIndex d k):ℝ)) (by positivity : 0≤2*((d+1:ℕ):ℝ))).2 hnR
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (rhw_hankel_mass_nonneg d c)) (norm_nonneg x)
  apply h.trans
  nlinarith only [hm]

theorem rhw_hankel_system_bound (d k : ℕ) (c : Fin (d+1) → ℝ) (x : RHWHankelSpace d k) :
    ‖rhwHankelSystem d k c x‖≤rhwHankelCondition d c*‖x‖ := by
  have h := rhw_hankel_block_bound d k c x
  change ‖x+(rhwHankelBlock d k c).toEuclideanLin x‖≤_
  apply (norm_add_le _ _).trans
  dsimp only [rhwHankelCondition]
  nlinarith only [h]

/-- G560: no caller denominator or intermediate conditioning certificate. -/
theorem rhw_hankel_denominator_certificate : ∀ (d k : ℕ) (c : Fin (d+1) → ℝ),
  let K := rhwHankelCondition d c
  1≤K ∧ (∀ x : RHWHankelSpace d k, ‖rhwHankelSystem d k c x‖≤K*‖x‖) ∧
  rhwHankelA d k c=‖rhwHankelSolution d k c‖^2 ∧
  0<rhwHankelA d k c ∧ 1/K^2≤rhwHankelA d k c ∧
  rhwHankelA d k c≤1 ∧ |rhwHankelB d k c|≤1 := by
  intro d k c
  have hK : 1≤rhwHankelCondition d c := by
    unfold rhwHankelCondition
    have hm : 0≤4*((d+1:ℕ):ℝ)^2*rhwHankelMass d c := mul_nonneg (by positivity) (rhw_hankel_mass_nonneg d c)
    linarith only [hm]
  have hKpos : 0<rhwHankelCondition d c := lt_of_lt_of_le zero_lt_one hK
  have hf := rhw_hankel_first_coordinate (Sum.inl (⟨0,by omega⟩:Fin (d-k+1)))
    (rhwHankelBlock d k c).toEuclideanLin (rhw_hankel_linear_skew d k c)
  change rhwHankelA d k c=‖rhwHankelSolution d k c‖^2 ∧ 0<rhwHankelA d k c ∧ rhwHankelA d k c≤1 at hf
  have hsolve := (rhw_hankel_solve_certificate d k c).2.2.2 (rhwHankelUnit d k)
  have he : ‖rhwHankelUnit d k‖=1 := by simp [rhwHankelUnit]
  have hnorm : ‖rhwHankelSolution d k c‖≤1 := by
    simpa only [he, rhwHankelSolution, rhwHankelSolve] using hsolve.2.2
  have hu := rhw_hankel_system_bound d k c (rhwHankelSolution d k c)
  have hs : rhwHankelSystem d k c (rhwHankelSolution d k c)=rhwHankelUnit d k := hsolve.1
  rw [hs,he] at hu
  have hsq := (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) (by positivity : 0≤rhwHankelCondition d c*‖rhwHankelSolution d k c‖)).2 hu
  have hlo : 1/(rhwHankelCondition d c)^2≤rhwHankelA d k c := by
    apply (div_le_iff₀ (pow_pos hKpos 2)).2
    rw [hf.1]
    nlinarith only [hsq]
  have hb : |rhwHankelB d k c|≤‖rhwHankelSolution d k c‖ := by
    simpa only [rhwHankelB,Real.norm_eq_abs] using PiLp.norm_apply_le (rhwHankelSolution d k c) (Sum.inr (⟨0,by omega⟩:Fin (d-k+1)))
  exact ⟨hK,rhw_hankel_system_bound d k c,hf.1,hf.2.1,hlo,hf.2.2,hb.trans hnorm⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
