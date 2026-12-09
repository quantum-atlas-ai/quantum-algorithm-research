module

public import QuantumAlgorithmResearch.QlsParallelDepth.ActiveFrame

/-!

Embedding the finite walk workspace into the binary register for SELECT
preserves both signed evolutions on the active frame.
-/

@[expose] public section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SpectralPadding

variable {W R K : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype K] [DecidableEq K]

/-- The inclusion of valid basis addresses into the padded register. -/
noncomputable def inclusion (e : W ↪ R) : Matrix R W ℂ :=
  Matrix.of fun r w => if r = e w then 1 else 0

omit [Fintype W] in
/-- Padding is an isometric embedding. -/
theorem inclusion_gram (e : W ↪ R) : (inclusion e)ᴴ * inclusion e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion, Matrix.of_apply]
  rw [Fintype.sum_eq_single (e i)]
  · simp [Matrix.one_apply, e.injective.eq_iff]
  · intro k hk
    simp [hk]

/-- Add an identity action precisely on basis states outside the included
walk workspace. -/
noncomputable def extend (J : Matrix R W ℂ) (V : Matrix W W ℂ) : Matrix R R ℂ :=
  J * V * Jᴴ + (1 - J * Jᴴ)

/-- The padded matrix transports every vector in the image as prescribed. -/
theorem extend_intertwines (J : Matrix R W ℂ) (V : Matrix W W ℂ) (hJ : Jᴴ * J = 1) :
    extend J V * J = J * V := by
  unfold extend
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc (J * V), hJ, Matrix.mul_one,
    Matrix.mul_assoc J, hJ, Matrix.mul_one, Matrix.one_mul, sub_self, add_zero]

omit [DecidableEq W] [Fintype R] in
/-- Extension commutes with the actual inverse gate on a unitary walk. -/
theorem extend_adjoint (J : Matrix R W ℂ) (V : Matrix W W ℂ) :
    (extend J V)ᴴ = extend J Vᴴ := by
  simp only [extend, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Identity padding preserves unitarity on the entire binary register,
including the part never visited by signal inputs. -/
theorem extend_unitary (J : Matrix R W ℂ) (V : Matrix W W ℂ)
    (hJ : Jᴴ * J = 1) (hV : V ∈ Matrix.unitaryGroup W ℂ) :
    extend J V ∈ Matrix.unitaryGroup R ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, extend_adjoint]
  have hv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hL : extend J Vᴴ * (J * V * Jᴴ) = J * Jᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, extend_intertwines J Vᴴ hJ,
      Matrix.mul_assoc J Vᴴ V, hv, Matrix.mul_one]
  have hR : extend J Vᴴ * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, extend_intertwines J Vᴴ hJ]
    unfold extend
    abel
  change extend J Vᴴ * (J * V * Jᴴ + (1 - J * Jᴴ)) = 1
  rw [Matrix.mul_add, hL, hR, add_comm, sub_add_cancel]

/-- Both forward and reverse operations of the padded walk inherit the
same active coordinates, including the zero-phase columns. -/
theorem lift_modes (J : Matrix R W ℂ) (V : Matrix W W ℂ) (B : Matrix W K ℂ)
    (z : K → ℂ) (hJ : Jᴴ * J = 1) (hB : Bᴴ * B = 1)
    (hV : V * B = B * diagonal z)
    (hV' : Vᴴ * B = B * diagonal (fun i => star (z i))) :
    let L := J * B
    Lᴴ * L = 1 ∧ extend J V * L = L * diagonal z ∧
      (extend J V)ᴴ * L = L * diagonal (fun i => star (z i)) := by
  have hL : (J * B)ᴴ * (J * B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Jᴴ, hJ,
      Matrix.one_mul, hB]
  have h (A : Matrix W W ℂ) (d : K → ℂ) (hA : A * B = B * diagonal d) :
      extend J A * (J * B) = (J * B) * diagonal d := by
    rw [← Matrix.mul_assoc, extend_intertwines J A hJ, Matrix.mul_assoc, hA,
      ← Matrix.mul_assoc]
  exact ⟨hL, h V z hV, by rw [extend_adjoint]; exact h _ _ hV'⟩

/-- The finite workspace has an embedding into the register whose width
is the ceiling binary logarithm of the workspace cardinality. -/
noncomputable def binaryEmbedding (W : Type) [Fintype W] :
    W ↪ Fin (2 ^ max 1 (Nat.clog 2 (Fintype.card W))) := by
  refine (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb ?_)
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end QuantumAlgorithmResearch.QlsParallelDepth.SpectralPadding
