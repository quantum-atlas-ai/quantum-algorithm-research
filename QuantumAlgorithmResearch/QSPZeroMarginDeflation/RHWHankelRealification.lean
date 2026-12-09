module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix

/-- The explicit complex Xi=iH system really acts as the frozen realification;
this is not a replacement of complex unknowns by real ones without a map. -/
theorem rhw_hankel_complex_realification (d k : ℕ) (c : Fin (d+1) → ℝ)
    (a b : Fin (d-k+1) → ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin (d-k+1)) (Fin (d-k+1)) ℂ)
      (fun i j => -Complex.I*(rhwHankelMatrix d k c i j:ℂ))
      (fun i j => -Complex.I*(rhwHankelMatrix d k c i j:ℂ)) 1) *ᵥ
      Sum.elim (fun i => (a i:ℂ)) (fun i => Complex.I*(b i:ℂ)) =
    Sum.elim (fun i => ((a i+(rhwHankelMatrix d k c *ᵥ b) i:ℝ):ℂ))
      (fun i => Complex.I*((b i-(rhwHankelMatrix d k c *ᵥ a) i:ℝ):ℂ)) := by
  have ht (i : Fin (d-k+1)) :
      (∑ j, (-Complex.I*(rhwHankelMatrix d k c i j:ℂ))*(Complex.I*(b j:ℂ)))=
      ((rhwHankelMatrix d k c *ᵥ b) i:ℂ) := by
    simp only [Matrix.mulVec,dotProduct]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = -(Complex.I*Complex.I)*((rhwHankelMatrix d k c i j:ℂ)*(b j:ℂ)) := by ring
      _ = _ := by simp
  have hb (i : Fin (d-k+1)) :
      (∑ j, (-Complex.I*(rhwHankelMatrix d k c i j:ℂ))*(a j:ℂ))=
      -Complex.I*((rhwHankelMatrix d k c *ᵥ a) i:ℂ) := by
    simp only [Matrix.mulVec,dotProduct]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i|i
  · simpa only [Sum.elim_inl,Function.comp_def,Sum.elim_inr,Pi.add_apply,Matrix.one_mulVec,
      Matrix.mulVec,dotProduct,Complex.ofReal_add] using congrArg (fun z : ℂ => (a i:ℂ)+z) (ht i)
  · simp only [Sum.elim_inl,Function.comp_def,Sum.elim_inr,Pi.add_apply,Matrix.one_mulVec,
      Matrix.mulVec,dotProduct,Complex.ofReal_sub]
    rw [hb i]
    dsimp only [Matrix.mulVec,dotProduct]
    ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
