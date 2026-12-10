module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic

@[expose] public section
/-! Cyclic trace reductions for the actual fifth-order Lie polynomial. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
variable {I : Type} [Fintype I] [_decidableI : DecidableEq I]

theorem trace_mul_lie (A X Y : Matrix I I ℝ) :
    trace (A*⁅X,Y⁆) = trace (⁅A,X⁆*Y) := by
  simp only [Ring.lie_def, mul_sub, sub_mul, trace_sub]
  rw [trace_mul_cycle' A Y X]
  simp only [mul_assoc]

theorem trace_mul_self_lie (A X : Matrix I I ℝ) : trace (A*⁅A,X⁆) = 0 := by
  rw [trace_mul_lie]
  change Matrix.trace ((A*A-A*A)*X)=0
  simp

theorem cubic_ad_of_square (A B : Matrix I I ℝ)
    (hA : A^2 = (-4 : ℝ) • (1 : Matrix I I ℝ)) :
    ⁅A,⁅A,⁅A,B⁆⁆⁆ = (-16 : ℝ) • ⁅A,B⁆ := by
  have h : ⁅A,⁅A,⁅A,B⁆⁆⁆ =
      A^2*(A*B) - 3 • (A^2*(B*A)) + 3 • ((A*B)*A^2) - (B*A)*A^2 := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h,hA]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Ring.lie_def]
  module

theorem trace_commutator_square (A B : Matrix I I ℝ) :
    trace (⁅A,B⁆^2) = 2*trace (A*B*A*B) - 2*trace (A^2*B^2) := by
  have h : ⁅A,B⁆^2 = A*B*A*B - A*B^2*A - B*A^2*B + B*A*B*A := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h1 : trace (A*B^2*A) = trace (A^2*B^2) := by
    rw [trace_mul_cycle, ← pow_two]
  have h2 : trace (B*A^2*B) = trace (A^2*B^2) := by
    rw [trace_mul_cycle, ← pow_two, trace_mul_comm]
  have h3 : trace (B*A*B*A) = trace (A*B*A*B) := by
    simpa only [mul_assoc] using! trace_mul_cycle (B*A) B A
  rw [h,trace_add,trace_sub,trace_sub,h1,h2,h3]
  ring

theorem trace_third_lie_word (A B : Matrix I I ℝ)
    (hA : A^2 = (-4 : ℝ) • (1 : Matrix I I ℝ)) :
    trace (A*⁅⁅A,⁅A,B⁆⁆,⁅A,B⁆⁆) =
      -32*trace (A*B*A*B) - 128*trace (B^2) := by
  rw [trace_mul_lie, cubic_ad_of_square A B hA, smul_mul_assoc,
    ← pow_two, trace_smul, trace_commutator_square, hA]
  simp only [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  ring

theorem fourth_ad_of_cube (A B : Matrix I I ℝ)
    (hB : B^3 = (-4 : ℝ) • B) :
    ⁅⁅⁅⁅A,B⁆,B⁆,B⁆,B⁆ =
      (-4 : ℝ) • (A*B^2) + (32 : ℝ) • (B*A*B) +
        (6 : ℝ) • (B^2*A*B^2) - (4 : ℝ) • (B^2*A) := by
  have h4 : B^4 = (-4 : ℝ) • B^2 := by
    rw [show (4 : ℕ)=3+1 by rfl,pow_succ,hB,smul_mul_assoc,←pow_two]
  have h : ⁅⁅⁅⁅A,B⁆,B⁆,B⁆,B⁆ =
      A*B^4 - 4 • (B*A*B^3) + 6 • (B^2*A*B^2) - 4 • (B^3*A*B) + B^4*A := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h,h4,hB]
  simp only [smul_mul_assoc,mul_smul_comm]
  module

theorem trace_sixth_lie_word (A B : Matrix I I ℝ)
    (hA : A^2 = (-4 : ℝ) • (1 : Matrix I I ℝ))
    (hB : B^3 = (-4 : ℝ) • B) :
    trace (A*⁅⁅⁅⁅A,B⁆,B⁆,B⁆,B⁆) =
      32*trace (B^2) + 32*trace (A*B*A*B) + 6*trace (A*B^2*A*B^2) := by
  have h1 : trace (A*(A*B^2)) = -4*trace (B^2) := by
    rw [← mul_assoc,← pow_two,hA,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul]
  have h2 : trace (A*(B^2*A)) = -4*trace (B^2) := by
    rw [trace_mul_cycle',← mul_assoc,← pow_two,hA,smul_mul_assoc,one_mul,
      trace_smul,smul_eq_mul]
  rw [fourth_ad_of_cube A B hB]
  simp only [mul_add,mul_sub,mul_smul_comm,trace_add,trace_sub,trace_smul,smul_eq_mul,h1,h2]
  simp only [← mul_assoc]
  ring

theorem trace_fifth_lie_word (A B : Matrix I I ℝ)
    (hA : A^2 = (-4 : ℝ) • (1 : Matrix I I ℝ))
    (hB : B^3 = (-4 : ℝ) • B) :
    trace (A*⁅⁅A,B⁆,⁅⁅A,B⁆,B⁆⁆) =
      4*trace ((A*B)^3) - 64*trace (A*B) := by
  have hAD : ⁅A,⁅A,B⁆⁆ = (-8 : ℝ) • B - (2 : ℝ) • (A*B*A) := by
    have h : ⁅A,⁅A,B⁆⁆ = A^2*B - 2 • (A*B*A) + B*A^2 := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [h,hA]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    module
  have hDB : ⁅⁅A,B⁆,B⁆ = A*B^2 - 2 • (B*A*B) + B^2*A := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h1 : trace (B*(A*B^2)) = trace (A*B^3) := by
    rw [trace_mul_cycle',← mul_assoc,←pow_succ,trace_mul_comm]
  have h2 : trace (B*(B*A*B)) = trace (A*B^3) := by
    calc
      _ = trace ((B*B)*(A*B)) := by simp only [mul_assoc]
      _ = trace ((A*B)*(B*B)) := trace_mul_comm _ _
      _ = _ := congrArg trace (by noncomm_ring)
  have h3 : trace (B*(B^2*A)) = trace (A*B^3) := by
    rw [← mul_assoc,trace_mul_comm]
    congr 2
    noncomm_ring
  have h4 : trace ((A*B*A)*(A*B^2)) = -4*trace (A*B^3) := by
    have h : (A*B*A)*(A*B^2) = A*B*A^2*B^2 := by noncomm_ring
    rw [h,hA]
    simp only [mul_smul_comm,mul_one,smul_mul_assoc,trace_smul,smul_eq_mul]
    congr 2
    noncomm_ring
  have h5 : trace ((A*B*A)*(B*A*B)) = trace ((A*B)^3) := by
    congr 1
    noncomm_ring
  have h6 : trace ((A*B*A)*(B^2*A)) = -4*trace (A*B^3) := by
    rw [trace_mul_cycle' (A*B*A) (B^2) A]
    have h : A*((A*B*A)*B^2) = A^2*B*A*B^2 := by noncomm_ring
    rw [h,hA]
    simp only [smul_mul_assoc,one_mul,trace_smul,smul_eq_mul]
    have ht : trace (B*A*B^2) = trace (A*B^3) := by
      simpa only [mul_assoc] using! h1
    rw [ht]
  rw [trace_mul_lie,hAD,hDB]
  simp only [sub_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm,
    trace_add,trace_sub,trace_smul,smul_eq_mul,h1,h2,h3,h4,h5,h6]
  rw [hB]
  simp only [mul_smul_comm,trace_smul,smul_eq_mul]
  ring

#print axioms trace_mul_lie
#print axioms trace_mul_self_lie
#print axioms cubic_ad_of_square
#print axioms trace_commutator_square
#print axioms trace_third_lie_word
#print axioms fourth_ad_of_cube
#print axioms trace_sixth_lie_word
#print axioms trace_fifth_lie_word
end TrotterConnectedIsingResearch
