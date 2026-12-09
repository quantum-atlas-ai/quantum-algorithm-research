module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import QuantumAlgorithmResearch.HamTExtension.Obstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
-/

open Matrix
open scoped Matrix.Norms.L2Operator Interval

namespace HamTExtension

@[expose] public noncomputable section

/-- The Hermitian completion of a real sampled scalar, in the block qubit basis. -/
def sampleCompletion (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑r, ↑(√(1-r^2)); ↑(√(1-r^2)), -↑r]

/-- The sample is the upper-left block of the completion. -/
theorem sample_completion_corner (r : ℝ) : sampleCompletion r 0 0 = (r : ℂ) := by
  simp [sampleCompletion]

/-- The explicit real symmetric completion is Hermitian. -/
theorem sample_completion_hermitian (r : ℝ) : (sampleCompletion r)ᴴ = sampleCompletion r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleCompletion, Matrix.conjTranspose_apply]

/-- For a legal block value the Hermitian completion is its own inverse. -/
theorem sample_completion_mul (r : ℝ) (hr : |r| ≤ 1) :
    sampleCompletion r * sampleCompletion r = 1 := by
  have hr' : 0 ≤ 1-r^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hs : (↑(√(1-r^2)) : ℂ) * ↑(√(1-r^2)) = 1 - (r : ℂ)*(r : ℂ) := by
    have h := Real.sq_sqrt hr'
    push_cast [pow_two] at h ⊢
    exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleCompletion, Matrix.mul_apply, Fin.sum_univ_two, hs] <;> ring

/-- Apply a sampled completion on every coherent address and system eigenlabel. -/
def coherentCompletion {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.blockDiagonal fun i => sampleCompletion (r i)

/-- Coherent selection preserves Hermiticity and the self-inverse property. -/
theorem coherent_completion_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    (coherentCompletion r)ᴴ = coherentCompletion r ∧
      (coherentCompletion r)ᴴ * coherentCompletion r = 1 := by
  have he : (coherentCompletion r)ᴴ = coherentCompletion r := by
    simp only [coherentCompletion, Matrix.blockDiagonal_conjTranspose, sample_completion_hermitian]
  refine ⟨he, ?_⟩
  rw [he, coherentCompletion, ← Matrix.blockDiagonal_mul]
  have h : (fun i => sampleCompletion (r i) * sampleCompletion (r i)) =
      (1 : ι → Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i
    exact sample_completion_mul (r i) (hr i)
  rw [h, Matrix.blockDiagonal_one]

/-- For opposite signs the off-diagonal entries cancel, including in coherent superposition. -/
theorem coherent_completion_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (hr : ∀ i, |r i| ≤ μ) :
    ‖coherentCompletion r - coherentCompletion (fun i => -r i)‖ ≤ 2*μ := by
  let d : Fin 2 × ι → ℂ := fun i =>
    if i.1 = 0 then 2*(r i.2 : ℂ) else -(2*(r i.2 : ℂ))
  have he : coherentCompletion r - coherentCompletion (fun i => -r i) = Matrix.diagonal d := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hkl : k = l
    · subst l
      fin_cases i <;> fin_cases j <;>
        simp [coherentCompletion, Matrix.blockDiagonal_apply_eq, d,
          sampleCompletion, pow_two, two_mul]
      ring
    · simp [coherentCompletion, Matrix.blockDiagonal_apply_ne _ _ _ hkl,
        d, Prod.mk.injEq, hkl]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ⟨i,k⟩
  have h : ‖2*(r k : ℂ)‖ ≤ 2*μ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hr k) (by norm_num)
  by_cases hi : i = 0 <;> simpa [d, hi] using h

/-- Signed sampled block for the commuting Pauli-(Z) witness.
The first index is the legal half-open address and the second is a system eigenlabel. -/
def coarseSample (J n : ℕ) (A ε P : ℝ) (i : Fin J × Fin 2) : ℝ :=
  let I_h := ∫ s in (0 : ℝ)..1, coarseBump J n P s
  let v := (2*ε/(A*I_h))*coarseBump J n P ((i.1.val : ℝ)/J)
  if i.2 = 0 then v else -v

/-- The actual coherent oracle pair realizes the sampled bound used in the hybrid argument. -/
theorem coarse_coherent_pair {J n : ℕ} {A ε P : ℝ}
    (hJ : n < J) (hA : 0 < A) (hε : 0 < ε) (hP : 0 < P)
    (hI : 0 < ∫ s in (0 : ℝ)..1, coarseBump J n P s)
    (hlegal : 2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P) ≤ 1) :
    let r := coarseSample J n A ε P
    let plus := coherentCompletion r
    let minus := coherentCompletion (fun i => -r i)
    plusᴴ = plus ∧ plusᴴ * plus = 1 ∧ minusᴴ = minus ∧ minusᴴ * minus = 1 ∧
      ‖plus - minus‖ ≤ 2*(2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P)) := by
  let μ := 2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P)
  let r := coarseSample J n A ε P
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hs (i : Fin J × Fin 2) : |r i| ≤ μ := by
    have hh := (coarse_bump_contract hJ hA hε hP hI).2 i.1.val i.1.isLt
    by_cases hi : i.2 = 0 <;> simpa [r, coarseSample, hi, μ] using hh
  obtain ⟨hp₁,hp₂⟩ := coherent_completion_unitary r (fun i => (hs i).trans hlegal)
  obtain ⟨hm₁,hm₂⟩ := coherent_completion_unitary (fun i => -r i)
    (fun i => by simpa only [abs_neg] using (hs i).trans hlegal)
  exact ⟨hp₁,hp₂,hm₁,hm₂,coherent_completion_difference r hμ hs⟩

end

end HamTExtension
