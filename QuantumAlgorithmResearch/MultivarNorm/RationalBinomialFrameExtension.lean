module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalData
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Exact numerical embedding without a second dilation or a chosen basis -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The extension acts on the specified frame exactly as its small matrix. -/
theorem binomial_extension_frame (E : Matrix A B ℂ) (V : Matrix B B ℂ)
    (hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E) : binomialFrameExtension E V * E = E * V := by
  have he : Eᴴ * E = 1 := hE
  simp only [binomialFrameExtension, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc, he, Matrix.mul_one, sub_self, add_zero]

/-- Its full row annihilates the unused complement; no signal-dependent gate is introduced. -/
theorem binomial_extension_row (E : Matrix A B ℂ) (V : Matrix B B ℂ)
    (hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E) : Eᴴ * binomialFrameExtension E V = V * Eᴴ := by
  have he : Eᴴ * E = 1 := hE
  simp only [binomialFrameExtension, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, he, Matrix.one_mul, sub_self, add_zero]

omit [DecidableEq B] in
/-- Every vector in the frame-orthogonal sector is fixed, including saved banks. -/
theorem binomial_extension_fixed {C : Type} [_unusedFintypeC : Fintype C]
    (E : Matrix A B ℂ) (V : Matrix B B ℂ) (F : Matrix A C ℂ) (hF : Eᴴ * F = 0) :
    binomialFrameExtension E V * F = F := by
  simp [binomialFrameExtension, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hF]

/-- A small unitary extends by identity on the orthogonal complement. -/
theorem binomial_extension_unitary (E : Matrix A B ℂ) (V : Matrix B B ℂ)
    (hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E) (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    binomialFrameExtension E V ∈ Matrix.unitaryGroup A ℂ := by
  have he : Eᴴ*E=1 := hE
  have hv : Vᴴ*V=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  let W := E*V*Eᴴ
  let Q : Matrix A A ℂ := 1-E*Eᴴ
  have hq : Qᴴ=Q := by simp [Q]
  have heq : Eᴴ*Q=0 := by simp [Q, Matrix.mul_sub, ← Matrix.mul_assoc, he]
  have hqe : Q*E=0 := by simp [Q, Matrix.sub_mul, Matrix.mul_assoc, he]
  have hqq : Q*Q=Q := by
    dsimp [Q]
    have hproj : E*Eᴴ*(E*Eᴴ)=E*Eᴴ := by
      calc
        _ = E*(Eᴴ*E)*Eᴴ := by simp [Matrix.mul_assoc]
        _ = E*Eᴴ := by rw [he, Matrix.mul_one]
    noncomm_ring [hproj]
  have hew : Eᴴ*W=V*Eᴴ := by simp [W, ← Matrix.mul_assoc, he]
  have hww : Wᴴ*W=E*Eᴴ := by
    calc
      _ = E*Vᴴ*(Eᴴ*W) := by simp [W, Matrix.mul_assoc]
      _ = E*Vᴴ*(V*Eᴴ) := by rw [hew]
      _ = E*(Vᴴ*V)*Eᴴ := by simp [Matrix.mul_assoc]
      _ = E*Eᴴ := by rw [hv, Matrix.mul_one]
  have hwq : Wᴴ*Q=0 := by
    calc
      _ = E*Vᴴ*(Eᴴ*Q) := by simp [W, Matrix.mul_assoc]
      _ = 0 := by rw [heq, Matrix.mul_zero]
  have hqw : Q*W=0 := by
    calc
      _ = (Q*E)*V*Eᴴ := by simp [W, Matrix.mul_assoc]
      _ = 0 := by rw [hqe, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (W+Q)ᴴ*(W+Q)=1
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hq, hww, hwq, hqw, hqq]
  simp [Q]

end QuantumAlgorithmResearch.MultivarNorm
