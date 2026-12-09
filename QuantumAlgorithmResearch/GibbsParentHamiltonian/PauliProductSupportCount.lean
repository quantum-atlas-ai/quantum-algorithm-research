module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidence

@[expose] public section

/-!
# Support-cardinality bounds for actual boolean affected proposals

For the actual `pauliProductFlip` parity of an arbitrary word, each local letter
at a fixed site toggles exactly two of the three axis flip bits, so the site's
flip parity is even. Hence the affected axes at a site number 0 or 2, and the
total affected-axis count is bounded by twice the word's site support.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

/-- At a fixed site, each letter of the word flips exactly two of the three
axis parities, so the xor of the three flip bits is even. -/
theorem pauliProductFlip_site_xor (L : List (Fin n × Fin 3)) (i : Fin n) :
    Bool.xor (pauliProductFlip (i, 0) L)
      (Bool.xor (pauliProductFlip (i, 1) L) (pauliProductFlip (i, 2) L)) = false := by
  have hletter (q : Fin n × Fin 3) :
      Bool.xor (decide (pauliLetterAnticommutes (i, 0) q))
        (Bool.xor (decide (pauliLetterAnticommutes (i, 1) q))
          (decide (pauliLetterAnticommutes (i, 2) q))) = false := by
    rcases q with ⟨j, γ⟩
    fin_cases γ <;> by_cases h : i = j <;>
      simp [pauliLetterAnticommutes, h]
  have hmerge (a b c d e f : Bool)
      (h1 : Bool.xor a (Bool.xor b c) = false)
      (h2 : Bool.xor d (Bool.xor e f) = false) :
      Bool.xor (Bool.xor a d) (Bool.xor (Bool.xor b e) (Bool.xor c f)) = false := by
    revert a b c d e f
    decide
  induction L with
  | nil => rfl
  | cons q L ih =>
      rw [pauliProductFlip, pauliProductFlip, pauliProductFlip]
      exact hmerge _ _ _ _ _ _ (hletter q) ih

/-- The affected axes at a site are 0 or 2, and vanish off the support. -/
theorem sum_pauliProductAffected_axes_le_support (L : List (Fin n × Fin 3)) (i : Fin n) :
    (∑ a : Fin 3, if pauliProductAffected (i, a) L then (1 : ℝ) else 0) ≤
      if i ∈ pauliProductSupport L then 2 else 0 := by
  have hx := pauliProductFlip_site_xor L i
  have hkey : ∀ b0 b1 b2 : Bool, Bool.xor b0 (Bool.xor b1 b2) = false →
      ((if b0 = true then (1 : ℝ) else 0) +
        (if b1 = true then (1 : ℝ) else 0) +
        (if b2 = true then (1 : ℝ) else 0)) ≤ 2 := by
    intro b0 b1 b2 h
    cases b0 <;> cases b1 <;> cases b2 <;> simp_all <;> norm_num
  have hcount : (∑ a : Fin 3, if pauliProductAffected (i, a) L then (1 : ℝ) else 0) ≤ 2 := by
    rw [Fin.sum_univ_three]
    exact hkey _ _ _ hx
  split_ifs with h
  · exact hcount
  · have hf (a : Fin 3) : pauliProductFlip (i, a) L = false :=
      pauliProductFlip_of_not_mem_support (i, a) L h
    simp [pauliProductAffected, hf]

/-- Total affected axes over all sites are at most twice the site support. -/
theorem sum_pauliProductAffected_le_support_card (L : List (Fin n × Fin 3)) :
    (∑ p : Fin n × Fin 3, if pauliProductAffected p L then (1 : ℝ) else 0) ≤
      2 * ((pauliProductSupport L).card : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hsite := Finset.sum_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) =>
    sum_pauliProductAffected_axes_le_support L i)
  calc
    _ ≤ ∑ i : Fin n, if i ∈ pauliProductSupport L then 2 else 0 := hsite
    _ = 2 * ((pauliProductSupport L).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
        ring

variable {ι : Type*} [Fintype ι]

/-- Support-cardinality version of the weighted affected-term count. -/
theorem sum_pauliProductAffectedTerms_weights_le_support_card
    (w : ι → List (Fin n × Fin 3)) (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k) :
    (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p, v j) ≤
      2 * (k : ℝ) * ∑ j, v j := by
  simp only [pauliProductAffectedTerms, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have heq : (∑ p : Fin n × Fin 3, if pauliProductAffected p (w j) then v j else 0) =
      (∑ p : Fin n × Fin 3, if pauliProductAffected p (w j) then (1 : ℝ) else 0) * v j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (hv j)
  exact (sum_pauliProductAffected_le_support_card (w j)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk j)) (by norm_num))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
