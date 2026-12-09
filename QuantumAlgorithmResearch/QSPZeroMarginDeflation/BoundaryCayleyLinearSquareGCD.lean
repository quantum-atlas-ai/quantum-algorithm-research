module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring

/-! Exact Euclidean gcd degree of a double linear factor with a coprime
quotient. Only mutual divisibility is used; no normalized-gcd identification
or executable root/quotient certificate is introduced. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

private theorem linear_coprime_of_eval_ne (P : Polynomial ℝ) (r : ℝ)
    (hP : P.eval r ≠ 0) : IsCoprime (X-C r) P := by
  apply (irreducible_X_sub_C r).coprime_iff_not_dvd.mpr
  intro h
  exact hP (dvd_iff_isRoot.mp h)

/-- Complete frozen classification G3, for the actual EuclideanDomain gcd.
A quotient value and its derivative coprimality exclude every extra gcd factor. -/
theorem boundary_cayley_linear_square_gcd_certificate :
    ∀ (F K : Polynomial ℝ) (r : ℝ),
      F = (X-C r)^2*K → K.eval r ≠ 0 → IsCoprime K K.derivative →
      (EuclideanDomain.gcd F F.derivative).natDegree = 1 := by
  classical
  intro F K r hF hK hsep
  let L : Polynomial ℝ := X-C r
  let H : Polynomial ℝ := C 2*K+L*K.derivative
  have hFactor : F = L^2*K := hF
  have hder : F.derivative = L*H := by
    rw [hFactor, derivative_mul, derivative_sq]
    dsimp only [L, H]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    ring
  have hLK : IsCoprime L K := linear_coprime_of_eval_ne K r hK
  have hLH : IsCoprime L H := by
    apply linear_coprime_of_eval_ne H r
    simpa only [H, L, eval_add, eval_mul, eval_C, eval_sub, eval_X,
      sub_self, zero_mul, add_zero] using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hK
  have hKH : IsCoprime K H :=
    (hLK.symm.mul_right hsep).mul_add_right_right (C 2)
  obtain ⟨u, v, hbez⟩ := hLH.mul_left hKH
  have hcomb : u*F+v*F.derivative = L := by
    calc
      u*F+v*F.derivative = L*(u*(L*K)+v*H) := by rw [hder, hFactor]; ring
      _ = L := by rw [hbez, mul_one]
  let g := EuclideanDomain.gcd F F.derivative
  have hgL : g ∣ L := by
    rw [← hcomb]
    exact dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left F F.derivative) u)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right F F.derivative) v)
  have hLg : L ∣ g := by
    apply EuclideanDomain.dvd_gcd
    · exact ⟨L*K, by rw [hFactor]; ring⟩
    · exact ⟨H, hder⟩
  have hLne : L ≠ 0 := X_sub_C_ne_zero r
  have hgne : g ≠ 0 := by
    intro hg
    have hz := hgL
    rw [hg, zero_dvd_iff] at hz
    exact hLne hz
  have hdeg : g.natDegree = L.natDegree :=
    le_antisymm (natDegree_le_of_dvd hgL hLne) (natDegree_le_of_dvd hLg hgne)
  simpa only [L, natDegree_X_sub_C] using hdeg

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
