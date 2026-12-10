module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateSynthesisDefs
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge

/-! The actual one-data-wire, one-clean-wire register of the Frozen contract. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.MatrixAccess.RitzPipeline
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def paddedOne (x : Reg 1) : Reg 2 :=
  fun i => if h : i.val < 1 then x ⟨i.val,h⟩ else false

private theorem paddedOne_injective : Function.Injective paddedOne := by
  intro x y h
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  have hh := congrFun h (0 : Fin 2)
  simpa [paddedOne] using! hh

private theorem cleanEmbed_one_two_isometry :
    (cleanEmbed 1 2)ᴴ * cleanEmbed 1 2 = (1 : Matrix (Reg 1) (Reg 1) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  change (∑ p : Reg 2, star (if p=paddedOne x then (1 : ℂ) else 0)*
    (if p=paddedOne y then (1 : ℂ) else 0))=(1 : Matrix (Reg 1) (Reg 1) ℂ) x y
  simp [Matrix.one_apply,paddedOne_injective.eq_iff,eq_comm]

theorem cleanEmbed_one_two_norm : ‖cleanEmbed 1 2‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (cleanEmbed 1 2)
  rw [cleanEmbed_one_two_isometry,norm_one] at h
  have hn := norm_nonneg (cleanEmbed 1 2)
  nlinarith

private theorem cleanEmbed_one_two_outside (z : Reg 2)
    (hz : auxBits 1 z ≠ ZeroStr (2-1)) (x : Reg 1) : cleanEmbed 1 2 z x=0 := by
  change (if z=paddedOne x then (1 : ℂ) else 0)=0
  apply if_neg
  intro he
  apply hz
  subst z
  funext i
  fin_cases i
  simp [auxBits,ZeroStr,paddedOne]

theorem cleanEmbed_one_two_neg_restored :
    ancillaRestored 1 ((-1 : Matrix (Reg 2) (Reg 2) ℂ)*cleanEmbed 1 2) 0 := by
  intro ψ _hψ
  have he : (fun z : Reg 2 =>
      if auxBits 1 z=ZeroStr (2-1) then 0 else
        (((-1 : Matrix (Reg 2) (Reg 2) ℂ)*cleanEmbed 1 2) *ᵥ ψ) z)=0 := by
    funext z
    by_cases hz : auxBits 1 z=ZeroStr (2-1)
    · simp only [hz,if_true,Pi.zero_apply]
    · simp [hz,Matrix.one_mul,Matrix.mulVec,dotProduct,
        cleanEmbed_one_two_outside z hz]
  rw [he]
  simp [toEuclidean_fromVec]

#print axioms cleanEmbed_one_two_norm
#print axioms cleanEmbed_one_two_neg_restored
end TrotterLongRangeResearch
