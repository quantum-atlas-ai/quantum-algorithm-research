module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailGramData
public import QuantumAlgorithmResearch.MultivarNorm.TailGrades
public import Qatlib.Papers.PolyTransform26.ResidualCert.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Qatlib.Papers.PolyTransform26.ResidualCert

/-! # Compact tail Gram ranges equal the complete response tails

PSD kernel identities prove the word-span result without a word-table algorithm.
Transport through Q allows singular response maps and includes empty tails.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped ComplexOrder
variable {J R : Type} [Fintype J] [Fintype R]



private theorem compact_tail_psd_sum_kernel (Y : J → Matrix R R ℂ) (hY : ∀ j, (Y j).PosSemidef) (x : R → ℂ) :
    (∑ j, Y j)*ᵥx=0 ↔ ∀ j, Y j*ᵥx=0 := by
  have hs : (∑ j, Y j).PosSemidef := Matrix.posSemidef_sum Finset.univ (fun j _ => hY j)
  rw [← hs.dotProduct_mulVec_zero_iff]
  simp only [Matrix.sum_mulVec,dotProduct_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hY j).dotProduct_mulVec_nonneg x)]
  simp only [Finset.mem_univ,forall_const]
  exact forall_congr' fun j => (hY j).dotProduct_mulVec_zero_iff (x := x)

private theorem compact_tail_psd_transport_kernel (Y A : Matrix R R ℂ) (hY : Y.PosSemidef) (x : R → ℂ) :
    (A*Y*Aᴴ)*ᵥx=0 ↔ Y*ᵥ(Aᴴ*ᵥx)=0 := by
  rw [← (hY.mul_mul_conjTranspose_same A).dotProduct_mulVec_zero_iff,
    ← hY.dotProduct_mulVec_zero_iff]
  simp only [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

theorem compact_level_gram_psd (a0 : R → ℂ) (Ares : J → Matrix R R ℂ) (n : ℕ) :
    (compactLevelGram a0 Ares n).PosSemidef := by
  induction n with
  | zero =>
    let C : Matrix R Unit ℂ := fun s _ => a0 s
    have he : compactLevelGram a0 Ares 0=C*Cᴴ := by
      ext s t
      simp [compactLevelGram,C,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [he]
    exact Matrix.posSemidef_self_mul_conjTranspose C
  | succ n ih =>
    exact Matrix.posSemidef_sum Finset.univ (fun j _ => ih.mul_mul_conjTranspose_same (Ares j))

private theorem compact_level_zero_kernel (a0 : R → ℂ) (Ares : J → Matrix R R ℂ) (x : R → ℂ) :
    compactLevelGram a0 Ares 0*ᵥx=0 ↔ star a0 ⬝ᵥ x=0 := by
  let C : Matrix Unit R ℂ := fun _ s => star (a0 s)
  have he : compactLevelGram a0 Ares 0=Cᴴ*C := by
    ext s t
    simp [compactLevelGram,C,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [he,Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  change C*ᵥx=0 ↔ _
  simp [funext_iff,C,Matrix.mulVec,dotProduct]

private theorem compact_level_succ_kernel (a0 : R → ℂ) (Ares : J → Matrix R R ℂ) (n : ℕ) (x : R → ℂ) :
    compactLevelGram a0 Ares (n+1)*ᵥx=0 ↔ ∀ j, compactLevelGram a0 Ares n*ᵥ((Ares j)ᴴ*ᵥx)=0 := by
  rw [compactLevelGram,compact_tail_psd_sum_kernel _ (fun j => (compact_level_gram_psd a0 Ares n).mul_mul_conjTranspose_same (Ares j))]
  exact forall_congr' fun j => compact_tail_psd_transport_kernel _ _ (compact_level_gram_psd a0 Ares n) x
end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder
variable {J : Type} [Fintype J]

private theorem compact_level_kernel_coeff {r : ℕ} (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (n : ℕ) (x : Fin r → ℂ) :
    compactLevelGram a0 Ares n*ᵥx=0 ↔
    ∀ w : List J, w.length=n → star (residualCoeff a0 Ares w).ofLp ⬝ᵥ x=0 := by
  induction n generalizing x with
  | zero =>
    rw [compact_level_zero_kernel]
    constructor
    · intro h w hw
      have he : w=[] := List.length_eq_zero_iff.mp hw
      simpa [he,residualCoeff] using h
    · intro h
      exact h [] rfl
  | succ n ih =>
    have ht (j : J) (w : List J) :
        star (residualCoeff a0 Ares (j::w)).ofLp ⬝ᵥ x =
        star (residualCoeff a0 Ares w).ofLp ⬝ᵥ ((Ares j)ᴴ*ᵥx) := by
      change star (Ares j*ᵥ(residualCoeff a0 Ares w).ofLp) ⬝ᵥ x = _
      rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]
    rw [compact_level_succ_kernel]
    constructor
    · intro h w hw
      cases w with
      | nil => simp at hw
      | cons j w =>
        rw [ht]
        exact (ih _).mp (h j) w (Nat.succ.inj hw)
    · intro h j
      apply (ih _).mpr
      intro w hw
      rw [← ht]
      exact h (j::w) (by simp [hw])

private theorem compact_tail_psd_finset_sum_kernel {I R : Type} [Fintype R] (s : Finset I)
    (Y : I → Matrix R R ℂ) (hY : ∀ i ∈ s, (Y i).PosSemidef) (x : R → ℂ) :
    (∑ i ∈ s, Y i)*ᵥx=0 ↔ ∀ i ∈ s, Y i*ᵥx=0 := by
  have hs : (∑ i ∈ s, Y i).PosSemidef := Matrix.posSemidef_sum s hY
  rw [← hs.dotProduct_mulVec_zero_iff]
  simp only [Matrix.sum_mulVec,dotProduct_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i hi => (hY i hi).dotProduct_mulVec_nonneg x)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  exact (hY i hi).dotProduct_mulVec_zero_iff (x := x)

private theorem compact_tail_kernel_coeff {r : ℕ} (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (D s : ℕ) (x : Fin r → ℂ) :
    compactTailGram a0 Ares D s*ᵥx=0 ↔
    ∀ w : List J, s ≤ w.length → w.length < D → star (residualCoeff a0 Ares w).ofLp ⬝ᵥx=0 := by
  rw [compactTailGram,compact_tail_psd_finset_sum_kernel _ _ (fun n _ => compact_level_gram_psd a0 Ares n)]
  constructor
  · intro h w hs hD
    exact (compact_level_kernel_coeff a0 Ares w.length x).mp (h w.length (Finset.mem_Ico.mpr ⟨hs,hD⟩)) w rfl
  · intro h n hn
    apply (compact_level_kernel_coeff a0 Ares n x).mpr
    intro w hw
    obtain ⟨hs,hD⟩ := Finset.mem_Ico.mp hn
    exact h w (hw ▸ hs) (hw ▸ hD)
end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder
variable {J : Type} [Fintype J]

theorem compact_tail_gram_psd {r : ℕ} (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (D s : ℕ) :
    (compactTailGram a0 Ares D s).PosSemidef :=
  Matrix.posSemidef_sum _ (fun n _ => compact_level_gram_psd a0 Ares n)

private theorem compact_tail_kernel_orthogonal {r : ℕ} (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (D s : ℕ)
    (htr : ∀ w, D ≤ w.length → residualCoeff a0 Ares w=0) :
    (compactTailGram a0 Ares D s).toEuclideanLin.ker=(responseTail (residualCoeff a0 Ares) s)ᗮ := by
  ext x
  have hk : x ∈ (compactTailGram a0 Ares D s).toEuclideanLin.ker ↔ compactTailGram a0 Ares D s*ᵥx.ofLp=0 := by
    constructor
    · intro h
      exact congrArg WithLp.ofLp h
    · intro h
      apply WithLp.ofLp_injective
      exact h
  rw [hk,compact_tail_kernel_coeff]
  constructor
  · intro h
    have hs : responseTail (residualCoeff a0 Ares) s ≤ (innerSL ℂ x).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨w,hw,rfl⟩
      change inner ℂ x (residualCoeff a0 Ares w)=0
      by_cases hD : w.length < D
      · apply inner_eq_zero_symm.mp
        simpa [PiLp.inner_apply,dotProduct,mul_comm] using h w hw hD
      · rw [htr w (le_of_not_gt hD),inner_zero_right]
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact hs hy
  · intro h w hs hD
    have hw : residualCoeff a0 Ares w ∈ responseTail (residualCoeff a0 Ares) s :=
      Submodule.subset_span ⟨w,hs,rfl⟩
    simpa [PiLp.inner_apply,dotProduct,mul_comm] using Submodule.inner_right_of_mem_orthogonal hw h

theorem compact_tail_gram_range {r : ℕ} (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (D s : ℕ)
    (htr : ∀ w, D ≤ w.length → residualCoeff a0 Ares w=0) :
    (compactTailGram a0 Ares D s).toEuclideanLin.range=responseTail (residualCoeff a0 Ares) s := by
  have hh := (compact_tail_gram_psd a0 Ares D s).isHermitian
  have ha : (compactTailGram a0 Ares D s).toEuclideanLin.adjoint=(compactTailGram a0 Ares D s).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hh.eq]
  have ho := (compactTailGram a0 Ares D s).toEuclideanLin.orthogonal_ker
  rw [ha,compact_tail_kernel_orthogonal a0 Ares D s htr,Submodule.orthogonal_orthogonal] at ho
  exact ho.symm
end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
variable {J : Type} [Fintype J]

omit [Fintype J] in
private theorem compact_response_tail_map {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (L : E →ₗ[ℂ] F) (H : List J → E) (s : ℕ) :
    responseTail (fun w => L (H w)) s=(responseTail H s).map L := by
  unfold responseTail
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨H w,⟨w,hw,rfl⟩,rfl⟩
  · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,hw,rfl⟩

theorem compact_response_tail_range {r : ℕ} {X : Type} [Fintype X] [_unusedDecidableEqX : DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (a0 : EuclideanSpace ℂ (Fin r))
    (Ares : J → Matrix (Fin r) (Fin r) ℂ) (D s : ℕ)
    (htr : ∀ w, D ≤ w.length → residualCoeff a0 Ares w=0) :
    (Q*compactTailGram a0 Ares D s).toEuclideanLin.range=responseTail (compactResponse Q a0 Ares) s := by
  rw [Matrix.toLpLin_mul_same,LinearMap.range_comp,compact_tail_gram_range a0 Ares D s htr]
  exact (compact_response_tail_map Q.toEuclideanLin (residualCoeff a0 Ares) s).symm
end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder
/-- Compact finite Grams give every complete response tail, including singular Q. -/
theorem compact_response_tail_gram : ∀ (J : Type) [Fintype J] (r D : ℕ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ),
  (∀ w : List J, w.length=D → matrixWord Ares w=0) →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ) (s : ℕ),
    (compactTailGram a0 Ares D s).PosSemidef ∧
    (Q*compactTailGram a0 Ares D s).toEuclideanLin.range=
      responseTail (compactResponse Q a0 Ares) s := by
  intro J _ r D a0 Ares hn X _ _ Q s
  exact ⟨compact_tail_gram_psd a0 Ares D s,
    compact_response_tail_range Q a0 Ares D s (residualCoeff_truncate a0 Ares D hn)⟩
end QuantumAlgorithmResearch.MultivarNorm
