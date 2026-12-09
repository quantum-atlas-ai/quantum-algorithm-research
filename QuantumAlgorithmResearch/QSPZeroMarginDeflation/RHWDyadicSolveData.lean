import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveModel
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

@[simp] theorem rhw_dyadic_word_pack (d k : ℕ) (v : RHWHankelIndex d k → ℤ) (i : RHWHankelIndex d k) :
    rhwDyadicWord (rhwDyadicPack d k v) i=v i := by
  cases i <;> simp [rhwDyadicWord,rhwDyadicPack]

@[simp] theorem rhw_dyadic_decode_apply {d k : ℕ} (D : ℕ) (v : RHWDyadicWords d k)
    (i : RHWHankelIndex d k) : rhwDyadicDecode D v i=(rhwDyadicWord v i:ℝ)/(D:ℝ) := rfl

private theorem ceil_word (n : ℤ) (e : ℕ) :
    |(n:ℝ)/(2:ℝ)^e|≤(n.natAbs/2^e+1:ℕ) := by
  have hD : 0<(2:ℕ)^e := by positivity
  have h := Nat.mod_lt n.natAbs hD
  have hd := Nat.mod_add_div n.natAbs ((2:ℕ)^e)
  have hn : n.natAbs≤(n.natAbs/2^e+1)*2^e := by nlinarith only [h,hd]
  have hnR : (n.natAbs:ℝ)≤((n.natAbs/2^e+1:ℕ):ℝ)*(2:ℝ)^e := by exact_mod_cast hn
  rw [abs_div,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) e)]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_natAbs,Int.cast_abs] using hnR

theorem rhw_dyadic_matrix_value (d k : ℕ) (a : GaussianDyadicArray d)
    (i j : RHWHankelIndex d k) :
    (rhwDyadicBlock d k a i j:ℝ)/(2:ℝ)^a.precision=
      rhwHankelBlock d k (rhwDyadicCoefficients a) i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [rhwDyadicBlock,rhwHankelBlock]
    | inr j =>
      simp only [rhwDyadicBlock,rhwHankelBlock,Matrix.fromBlocks_apply₁₂,
        rhwDyadicHankel,rhwHankelMatrix,rhwDyadicCoefficients]
      split_ifs <;> simp
  | inr i =>
    cases j with
    | inl j =>
      simp only [rhwDyadicBlock,rhwHankelBlock,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,
        rhwDyadicHankel,rhwHankelMatrix,rhwDyadicCoefficients]
      split_ifs <;> simp [neg_div]
    | inr j => simp [rhwDyadicBlock,rhwHankelBlock]

/-- G613: actual words and their integer ceiling bound describe the old system. -/
theorem rhw_dyadic_data_certificate : ∀ (d k : ℕ) (a : GaussianDyadicArray d),
  1≤rhwDyadicCondition d a ∧
  rhwHankelCondition d (rhwDyadicCoefficients a)≤(rhwDyadicCondition d a:ℝ) ∧
  ∀ i j : RHWHankelIndex d k,
    (rhwDyadicBlock d k a i j:ℝ)/(2:ℝ)^a.precision=
      rhwHankelBlock d k (rhwDyadicCoefficients a) i j := by
  intro d k a
  refine ⟨by unfold rhwDyadicCondition; omega,?_,rhw_dyadic_matrix_value d k a⟩
  have hm : rhwHankelMass d (rhwDyadicCoefficients a)≤
      ∑ i : Fin (d+1), ((a.coefficients[i.val].2.natAbs/2^a.precision+1:ℕ):ℝ) :=
    Finset.sum_le_sum (fun i _ => ceil_word a.coefficients[i.val].2 a.precision)
  dsimp only [rhwDyadicCondition,rhwHankelCondition]
  push_cast
  have hx := add_le_add_left (mul_le_mul_of_nonneg_left hm
    (show 0≤(4:ℝ)*((d+1:ℕ):ℝ)^2 by positivity)) 1
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hx

theorem rhw_dyadic_system_bound (d k : ℕ) (a : GaussianDyadicArray d) (x : RHWHankelSpace d k) :
    ‖rhwHankelSystem d k (rhwDyadicCoefficients a) x‖≤(rhwDyadicCondition d a:ℝ)*‖x‖ :=
  (rhw_hankel_system_bound d k _ x).trans
    (mul_le_mul_of_nonneg_right (rhw_dyadic_data_certificate d k a).2.1 (norm_nonneg _))

/-- Integer matrix-vector multiplication is interpreted in the original Euclidean space. -/
theorem rhw_dyadic_action (d k : ℕ) (a : GaussianDyadicArray d) (D : ℕ)
    (v : RHWDyadicWords d k) (i : RHWHankelIndex d k) :
    ((∑ j, rhwDyadicBlock d k a i j*rhwDyadicWord v j:ℤ):ℝ)/((2:ℝ)^a.precision*(D:ℝ))=
      ((rhwHankelBlock d k (rhwDyadicCoefficients a)).toEuclideanLin (rhwDyadicDecode D v)) i := by
  change _=∑ j, rhwHankelBlock d k (rhwDyadicCoefficients a) i j*((rhwDyadicWord v j:ℝ)/(D:ℝ))
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [←rhw_dyadic_matrix_value]
  ring

/-- G614: the materialized integer child has exactly the affine update. -/
theorem rhw_dyadic_step_certificate : ∀ (d k : ℕ) (a : GaussianDyadicArray d) (K : ℕ)
    (x : RHWDyadicState d k), 0<K → 0<x.denominator →
  let y := rhwDyadicStep d k a K x
  y.denominator=K^2*2^a.precision*x.denominator ∧ 0<y.denominator ∧
  rhwDyadicDecode y.denominator y.words=
    rhwDyadicDecode x.denominator x.words+(1/(K:ℝ)^2) •
      (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a)
        (rhwDyadicDecode x.denominator x.words)) := by
  intro d k a K x hK hx
  refine ⟨rfl,by dsimp only [rhwDyadicStep]; positivity,?_⟩
  have hKr : (K:ℝ)≠0 := by positivity
  have hD : (2:ℝ)^a.precision≠0 := by positivity
  have hE : (x.denominator:ℝ)≠0 := by positivity
  ext i
  have ha := rhw_dyadic_action d k a x.denominator x.words i
  change _=rhwDyadicDecode x.denominator x.words i+(1/(K:ℝ)^2)*
    ((rhwHankelUnit d k) i-(rhwDyadicDecode x.denominator x.words i+
      ((rhwHankelBlock d k (rhwDyadicCoefficients a)).toEuclideanLin
        (rhwDyadicDecode x.denominator x.words)) i))
  rw [←ha]
  simp only [rhwDyadicStep,rhw_dyadic_decode_apply,rhw_dyadic_word_pack,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hi : i=Sum.inl (⟨0,by omega⟩:Fin (d-k+1))
  · subst i
    have hu : rhwHankelUnit d k (Sum.inl (⟨0,by omega⟩:Fin (d-k+1)))=1 := by simp [rhwHankelUnit]
    rw [if_pos rfl,hu]
    push_cast
    field_simp
    ring
  · have hz : rhwHankelUnit d k i=0 := by
      have hi' : i≠Sum.inl (0:Fin (d-k+1)) := by
        intro he
        apply hi
        exact he.trans (congrArg Sum.inl (Fin.ext (by simp)))
      simp [rhwHankelUnit,hi']
    rw [hz,if_neg hi]
    push_cast
    field_simp
    ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
