module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyQuarticFactor
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyQuarticSquareScalar
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyStrictQuadratic
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSquareGCD
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyQuarticGCDMap

/-! Nonnegative integer quartics with a real root split into the old whole-square
class and rational gcd-degree-one class. Roots and gcds here are proof-side only. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

private theorem quotient_discriminant_nonneg (A b c : ℝ) (hA : 0 < A)
    (h : ∀ x : ℝ, 0 ≤ A*x^2+b*x+c) : 0 ≤ 4*A*c-b^2 := by
  have hx := h (-b/(2*A))
  have he : 4*A*(A*(-b/(2*A))^2+b*(-b/(2*A))+c) = 4*A*c-b^2 := by
    field_simp [ne_of_gt hA]
    ring
  have hh := mul_nonneg (by positivity : 0 ≤ 4*A) hx
  rwa [he] at hh

theorem boundary_cayley_quartic_classification_certificate :
    ∀ q : BoundaryCayleyQuartic, 0 < q.c4 →
    (∀ x : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) x) →
    (∃ x : ℝ, (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) x = 0) →
    boundaryCayleySquareTest q ∨
    (EuclideanDomain.gcd
      ((boundaryCayleyQuarticPolynomial q).map (Int.castRingHom ℚ))
      (((boundaryCayleyQuarticPolynomial q).map (Int.castRingHom ℚ)).derivative)).natDegree = 1 := by
  intro q hq hn hr
  let A : ℝ := q.c4
  let B : ℝ := q.c3
  let C : ℝ := q.c2
  let D : ℝ := q.c1
  let E : ℝ := q.c0
  let F : Polynomial ℝ := Polynomial.C E+Polynomial.C D*X+Polynomial.C C*X^2+
    Polynomial.C B*X^3+Polynomial.C A*X^4
  have hA : 0 < A := by
    change (0 : ℝ) < (q.c4 : ℝ)
    exact_mod_cast hq
  have hF (x : ℝ) : F.eval x =
      (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) x := by
    dsimp only [F,A,B,C,D,E]
    simp only [boundaryCayleyQuarticPolynomial,
      eval_add,eval_mul,eval_C,eval_pow,eval_X,eval₂_add,eval₂_mul,eval₂_C,
      eval₂_pow,eval₂_X,Int.coe_castRingHom]
  obtain ⟨r,hr⟩ := hr
  have hnF (x : ℝ) : 0 ≤ F.eval x := by rw [hF]; exact hn x
  have hrF : F.eval r = 0 := by rwa [hF]
  obtain ⟨hd,hfactor,hKn⟩ := boundary_cayley_quartic_factor_certificate
    A B C D E r hA hnF hrF
  let b := B+2*A*r
  let c := C+2*B*r+3*A*r^2
  let K : Polynomial ℝ := Polynomial.C c+Polynomial.C b*X+Polynomial.C A*X^2
  have hK : K = Polynomial.C A*X^2+Polynomial.C b*X+Polynomial.C c := by dsimp [K]; ring
  have hKnonneg (x : ℝ) : 0 ≤ A*x^2+b*x+c := by
    have hx := hKn x
    change 0 ≤ K.eval x at hx
    rw [hK] at hx
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using hx
  have hdisc := quotient_discriminant_nonneg A b c hA hKnonneg
  by_cases hz : 4*A*c-b^2 = 0
  · left
    have heval : A*r^4+B*r^3+C*r^2+D*r+E = 0 := by
      have hx := hrF
      simp only [F,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
      nlinarith only [hx]
    have hder : 4*A*r^3+3*B*r^2+2*C*r+D = 0 := by
      have hx := hd
      change F.derivative.eval r = 0 at hx
      simp [F, derivative_add, derivative_mul] at hx
      nlinarith only [hx]
    have hdelta : (B+2*A*r)^2-4*A*(C+2*B*r+3*A*r^2) = 0 := by
      dsimp [b,c] at hz
      linarith only [hz]
    obtain ⟨he1,he2,he3⟩ := boundary_cayley_quartic_square_scalar_certificate
      A B C D E r hA heval hder hdelta
    have hnon : 0 ≤ 3*B^2-8*A*C := by rw [he3]; exact sq_nonneg _
    dsimp only [A,B,C,D,E] at he1 he2 hnon
    exact ⟨hq,by exact_mod_cast he1,by exact_mod_cast he2,by exact_mod_cast hnon⟩
  · right
    have hp : 0 < 4*A*c-b^2 := lt_of_le_of_ne hdisc (Ne.symm hz)
    obtain ⟨hpos,hcop⟩ := boundary_cayley_strict_quadratic_certificate A b c hA hp
    have hKr : K.eval r ≠ 0 := by rw [hK]; exact ne_of_gt (hpos r)
    have hKcop : IsCoprime K K.derivative := by rw [hK]; exact hcop
    have hfac : F = (X-Polynomial.C r)^2*K := hfactor
    have hdeg := boundary_cayley_linear_square_gcd_certificate F K r hfac hKr hKcop
    let T := (boundaryCayleyQuarticPolynomial q).map (Int.castRingHom ℚ)
    have hm : T.map (Rat.castHom ℝ) = F := by
      simp [T,F,A,B,C,D,E,boundaryCayleyQuarticPolynomial]
    have hmap := boundary_cayley_quartic_gcd_map_natDegree T
    rw [hm] at hmap
    exact hmap.symm.trans hdeg

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
