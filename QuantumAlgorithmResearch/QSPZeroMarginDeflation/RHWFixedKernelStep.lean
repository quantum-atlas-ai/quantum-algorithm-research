import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelRow
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_kernel_pairs_length (d k : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k)
    (i : RHWHankelIndex d k) : (rhwKernelRowPairs d k a v i).length=2*(d-k+1) := by
  simp only [rhwKernelRowPairs,List.length_append,List.length_ofFn]
  omega

theorem rhw_kernel_pairs_sum (d k : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k)
    (i : RHWHankelIndex d k) :
    ((rhwKernelRowPairs d k a v i).map (fun x => x.1*x.2)).sum=
      ∑ j, rhwDyadicBlock d k a i j*rhwDyadicWord v j := by
  simp only [rhwKernelRowPairs,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Fintype.sum_sum_type]
  rfl

theorem rhw_kernel_step_word (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ)
    (v : RHWDyadicWords d k) (i : RHWHankelIndex d k) :
    rhwDyadicWord (rhwKernelStep d k a K p v).value i=
      (rhwKernelRow (rhwKernelPrepare a.precision K p).value
        (if i=Sum.inl ⟨0,by omega⟩ then (rhwKernelPrepare a.precision K p).value.rhs else 0)
        (rhwDyadicWord v i) (rhwKernelRowPairs d k a v i)).value := by
  cases i <;> simp only [rhwKernelStep,rhwDyadicWord,Vector.getElem_map,Vector.getElem_ofFn,Sum.elim_inl,Sum.elim_inr]

theorem rhw_kernel_step_value (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ)
    (v : RHWDyadicWords d k) : (rhwKernelStep d k a K p v).value=rhwFixedStep d k a K p v := by
  have hwords (i : RHWHankelIndex d k) :
      rhwDyadicWord (rhwKernelStep d k a K p v).value i=rhwDyadicWord (rhwFixedStep d k a K p v) i := by
    rw [rhw_kernel_step_word,rhw_kernel_row_value,rhw_kernel_pairs_sum,rhw_kernel_prepare_value]
    simp only [rhwFixedStep,rhwDyadicRound,rhwDyadicStep,rhw_dyadic_word_pack,gaussian_scan_int_div_value]
    push_cast
    rfl
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    exact hwords (Sum.inl ⟨i,hi⟩)
  · apply Vector.ext
    intro i hi
    exact hwords (Sum.inr ⟨i,hi⟩)

theorem rhw_kernel_block_bits (d k : ℕ) (a : GaussianDyadicArray d) (W : ℕ)
    (h : ∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤W) :
    ∀ i j, (rhwDyadicBlock d k a i j).natAbs.size≤W := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [rhwDyadicBlock]
    | inr j =>
      simp only [rhwDyadicBlock,Matrix.fromBlocks_apply₁₂,rhwDyadicHankel]
      split_ifs with hij
      · exact h ⟨_,by omega⟩
      · simp
  | inr i =>
    cases j with
    | inl j =>
      simp only [rhwDyadicBlock,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,Int.natAbs_neg,rhwDyadicHankel]
      split_ifs with hij
      · exact h ⟨_,by omega⟩
      · simp
    | inr j => simp [rhwDyadicBlock]

private theorem pairs_bounded (d k : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k)
    (W : ℕ) (ha : ∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤W)
    (hv : ∀ i : RHWHankelIndex d k,(rhwDyadicWord v i).natAbs.size≤W) (i : RHWHankelIndex d k) :
    ∀ x∈rhwKernelRowPairs d k a v i,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W := by
  intro x hx
  simp only [rhwKernelRowPairs,List.mem_append,List.mem_ofFn] at hx
  rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨rhw_kernel_block_bits d k a W ha i (Sum.inl j),hv (Sum.inl j)⟩
  · exact ⟨rhw_kernel_block_bits d k a W ha i (Sum.inr j),hv (Sum.inr j)⟩

private theorem step_charge (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ)
    (v : RHWDyadicWords d k) (W : ℕ) (he : a.precision≤W) (hp : p≤W) (hK : K.size≤W)
    (hi : d.size+k.size≤W) (ha : ∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤W)
    (hv : ∀ i : RHWHankelIndex d k,(rhwDyadicWord v i).natAbs.size≤W) :
    (rhwKernelStep d k a K p v).charge≤rhwKernelStepBound d k W := by
  let J := 2*(d-k+1)
  let U := 8*(W+1)
  let setup := rhwKernelPrepare a.precision K p
  let row := fun i : RHWHankelIndex d k => rhwKernelRow setup.value
    (if i=Sum.inl ⟨0,by omega⟩ then setup.value.rhs else 0)
    (rhwDyadicWord v i) (rhwKernelRowPairs d k a v i)
  let A := (2:ℕ)^20*(J+1)^2*(U+1)^2
  obtain ⟨hf,hr,hden,hscale,hsetup⟩ := (rhw_kernel_prepare_certificate a.precision K p).2.2 W he hp hK
  have hWU : W≤U := by dsimp only [U]; omega
  have hrow (i : RHWHankelIndex d k) : (row i).charge≤A := by
    have hh : (if i=Sum.inl ⟨0,by omega⟩ then setup.value.rhs else 0).natAbs.size≤U := by
      split_ifs
      · exact hr
      · simp
    have hpair := pairs_bounded d k a v W ha hv i
    have h := ((rhw_kernel_row_certificate setup.value _ _ _).2 U hf hh
      ((hv i).trans hWU) hscale hden (fun x hx => ⟨((hpair x hx).1).trans hWU,((hpair x hx).2).trans hWU⟩)).2
    simpa only [rhw_kernel_pairs_length] using h
  have hl : (∑ i : Fin (d-k+1),(row (Sum.inl i)).charge)≤(d-k+1)*A := by
    calc
      _ ≤ ∑ _i : Fin (d-k+1), A := Finset.sum_le_sum (fun i _ => hrow (Sum.inl i))
      _ = _ := by simp
  have hr' : (∑ i : Fin (d-k+1),(row (Sum.inr i)).charge)≤(d-k+1)*A := by
    calc
      _ ≤ ∑ _i : Fin (d-k+1), A := Finset.sum_le_sum (fun i _ => hrow (Sum.inr i))
      _ = _ := by simp
  let B := (J+1)^4*(W+1)^2
  have hWB : (W+1)^2≤B := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hJA : J*A≤84934656*B := by
    have hU : U+1≤9*(W+1) := by dsimp only [U]; omega
    have hJA' : J*(J+1)^2≤(J+1)^4 := by
      calc
        _ ≤ (J+1)*(J+1)^2 := Nat.mul_le_mul_right _ (Nat.le_succ J)
        _ = (J+1)^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide : 3≤4)
    calc
      _ ≤ J*((2:ℕ)^20*(J+1)^2*(9*(W+1))^2) := by dsimp only [A]; gcongr
      _ = 84934656*(J*(J+1)^2)*(W+1)^2 := by ring
      _ ≤ 84934656*(J+1)^4*(W+1)^2 := by gcongr
      _ = _ := by dsimp only [B]; ring
  have hac : rhwKernelAccess d k≤512*B := by
    have hidx : d.size+k.size+8≤8*(W+1) := by omega
    have hJ : (J+1)^2≤(J+1)^4 := pow_le_pow_right₀ (by omega) (by decide : 2≤4)
    have hW : W+1≤(W+1)^2 := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2)]
    calc
      _ ≤ 64*(J+1)^2*(8*(W+1)) := Nat.mul_le_mul_left _ hidx
      _ = 512*((J+1)^2*(W+1)) := by ring
      _ ≤ 512*((J+1)^4*(W+1)^2) := by gcongr
      _ = _ := rfl
  simp only [rhwKernelStep,Vector.getElem_ofFn]
  change setup.charge+(∑ i : Fin (d-k+1),(row (Sum.inl i)).charge)+
    (∑ i : Fin (d-k+1),(row (Sum.inr i)).charge)+rhwKernelAccess d k≤_
  rw [show rhwKernelStepBound d k W=(2:ℕ)^32*B by
    dsimp only [rhwKernelStepBound,B,J]
    ring]
  have hcounts : (d-k+1)*A+(d-k+1)*A=J*A := by dsimp only [J]; ring
  have hs : setup.charge≤1048576*B := hsetup.trans (Nat.mul_le_mul_left _ hWB)
  nlinarith only [hs,hl,hr',hcounts,hJA,hac,Nat.zero_le B]

/-- G638: actual charged rows produce exactly the old fixed step, with their own fee. -/
theorem rhw_kernel_step_certificate : ∀ (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ) (v : RHWDyadicWords d k),
  (rhwKernelStep d k a K p v).value=rhwFixedStep d k a K p v ∧
  ∀ W : ℕ, a.precision≤W → p≤W → K.size≤W → d.size+k.size≤W →
    (∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤W) →
    (∀ i : RHWHankelIndex d k,(rhwDyadicWord v i).natAbs.size≤W) →
    (rhwKernelStep d k a K p v).charge≤rhwKernelStepBound d k W := by
  intro d k a K p v
  exact ⟨rhw_kernel_step_value d k a K p v,step_charge d k a K p v⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
