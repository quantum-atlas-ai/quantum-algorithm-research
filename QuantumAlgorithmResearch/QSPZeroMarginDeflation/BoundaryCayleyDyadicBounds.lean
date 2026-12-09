module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! A unit-circle contact forces the original numerator words to carry the
expanded denominator's bits. This is output size, NOT an execution fee. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem dyadic_nat_abs_cast (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)

private theorem dyadic_scalar_norm_bound (b : ℕ) (x y : ℤ) :
    ‖(⟨(x:ℝ)/(2:ℝ)^b,(y:ℝ)/(2:ℝ)^b⟩ : ℂ)‖ ≤
      ((x.natAbs:ℝ)+(y.natAbs:ℝ))/(2:ℝ)^b := by
  have h := Complex.norm_le_abs_re_add_abs_im
    (⟨(x:ℝ)/(2:ℝ)^b,(y:ℝ)/(2:ℝ)^b⟩ : ℂ)
  simpa only [Complex.re, Complex.im, abs_div, abs_pow,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    dyadic_nat_abs_cast, add_div] using h

/-- Finite-list bit budget, including all-zero lists and empty lists. -/
theorem boundary_cayley_sum_lt_word_power (xs : List ℕ) :
    xs.sum < 2^((xs.map Nat.size).sum) := by
  induction xs with
  | nil => simp
  | cons n ns ih =>
    simp only [List.sum_cons, List.map_cons]
    have hn : n+1 ≤ 2^n.size := Nat.lt_size_self n
    have hs : ns.sum+1 ≤ 2^((ns.map Nat.size).sum) := ih
    calc
      n+ns.sum < (n+1)*(ns.sum+1) := by
        have hle := Nat.le_add_right (n+ns.sum+1) (n*ns.sum)
        have he : n+ns.sum+1+n*ns.sum = (n+1)*(ns.sum+1) := by ring
        rw [he] at hle
        exact (Nat.lt_succ_self _).trans_le hle
      _ ≤ 2^n.size * 2^((ns.map Nat.size).sum) := Nat.mul_le_mul hn hs
      _ = 2^(n.size+(ns.map Nat.size).sum) := (pow_add _ _ _).symm

/-- The original decoded polynomial is bounded by its actual finite word mass. -/
theorem boundary_cayley_dyadic_norm_le_mass (a : GaussianDyadicArray 2) (z : ℂ)
    (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyArrayPolynomial a).eval z‖ ≤
      (boundaryCayleyDyadicMass a : ℝ)/(2:ℝ)^a.precision := by
  have hsum := norm_sum_le (Finset.univ : Finset (Fin 3))
    (fun i => gaussianDyadicDecode (gaussianArrayInput a) i * z^i.val)
  have hterm (i : Fin 3) :
      ‖gaussianDyadicDecode (gaussianArrayInput a) i * z^i.val‖ ≤
        ((a.coefficients[i.val].1.natAbs:ℝ)+
          (a.coefficients[i.val].2.natAbs:ℝ))/(2:ℝ)^a.precision := by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    exact dyadic_scalar_norm_bound _ _ _
  have h := hsum.trans (Finset.sum_le_sum (fun i _ => hterm i))
  simpa [boundaryCayleyArrayPolynomial, generalFloorInput,
    laurentCoefficientPolynomial_eval, boundaryCayleyDyadicMass,
    boundaryCayleyDyadicMagnitudes, Fin.sum_univ_succ, add_div, add_assoc] using h

/-- A contact is used only as a source promise, never as a runtime root oracle. -/
theorem boundary_cayley_dyadic_contact_mass (a : GaussianDyadicArray 2)
    (hcontact : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1) :
    2^a.precision ≤ boundaryCayleyDyadicMass a := by
  obtain ⟨z,hz,hp⟩ := hcontact
  have h := boundary_cayley_dyadic_norm_le_mass a z hz
  rw [hp] at h
  have hpos : (0:ℝ) < 2^a.precision := by positivity
  have hh : (2:ℝ)^a.precision ≤ (boundaryCayleyDyadicMass a:ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hpos).mp h
  exact_mod_cast hh

/-- Complete new G2: a single true contact controls the explicitly expanded
input words. No execution, allocation or peak-space bound is inferred. -/
theorem boundary_cayley_dyadic_contact_size_certificate : ∀ a : GaussianDyadicArray 2,
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1) →
    2^a.precision ≤ boundaryCayleyDyadicMass a ∧
    (boundaryCayleyFromDyadic a).denominator.size ≤ boundaryCayleyDyadicNumeratorBits a ∧
    (boundaryCayleyFromDyadic a).denominator.size ≤ gaussianArrayPayload a ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) ≤ 2*gaussianArrayPayload a := by
  intro a hcontact
  have hm := boundary_cayley_dyadic_contact_mass a hcontact
  have hb : (boundaryCayleyDyadicMass a).size ≤ boundaryCayleyDyadicNumeratorBits a :=
    Nat.size_le.mpr (boundary_cayley_sum_lt_word_power (boundaryCayleyDyadicMagnitudes a))
  have hd : (boundaryCayleyFromDyadic a).denominator.size ≤
      boundaryCayleyDyadicNumeratorBits a := by
    change (2^a.precision).size ≤ boundaryCayleyDyadicNumeratorBits a
    exact (Nat.size_le_size hm).trans hb
  refine ⟨hm,hd,?_,?_⟩
  · rw [boundary_cayley_dyadic_payload_eq]
    omega
  · rw [boundary_cayley_explicit_payload_eq, boundary_cayley_dyadic_payload_eq]
    omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
