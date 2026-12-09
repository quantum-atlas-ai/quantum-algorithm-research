module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexModel
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.NormNum
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Correctness of the coefficient-derived convex profile

The literal coefficients of each geometric square are `gap - l`.  We obtain
this identity by scaling the existing normalized Fejér identity, and then
zero-pad its `Fin gap` coefficient vector to `Fin (n + 1)`.  Interchanging the
finite coefficient and input-index sums identifies the computed rational
coefficients with the same geometric-square profile.  No acceptance,
nonnegativity, completion, or unknown spectral-factor hypothesis is used.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators


/-- The central Laurent basis vector is one; all others pair the two signs. -/
private def symmetricLaurentBasis (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else z ^ (k : ℤ) + z ^ (-(k : ℤ))

private theorem laurentEval_eq_basis {N : ℕ} (c : Fin N → ℝ) (z : ℂ) :
    laurentEval c z =
      ∑ l : Fin N, (c l : ℂ) * symmetricLaurentBasis z l.val := by
  classical
  unfold laurentEval
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l.val = 0 <;> simp [symmetricLaurentBasis, hl]

private theorem laurentEval_mul {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (z : ℂ) :
    laurentEval (fun l => a * c l) z = (a : ℂ) * laurentEval c z := by
  classical
  rw [laurentEval_eq_basis, laurentEval_eq_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Complex.ofReal_mul, mul_assoc]

/-- This sum interchange does not require signs or normalized input weights. -/
private theorem laurentEval_sum {N : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → Fin N → ℝ) (z : ℂ) :
    laurentEval (fun l => ∑ i, c i l) z = ∑ i, laurentEval (c i) z := by
  classical
  simp only [laurentEval_eq_basis, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Explicit `Fin`/`range` bridge: all added coefficients vanish, including when
`m = 0`.  Thus the literal `m - l` coefficients can use a larger common window. -/
private theorem laurentEval_natSub_padding {m N : ℕ} (hmN : m ≤ N) (z : ℂ) :
    laurentEval (fun l : Fin N => ((m - l.val : ℕ) : ℝ)) z =
      laurentEval (fun l : Fin m => ((m - l.val : ℕ) : ℝ)) z := by
  classical
  rw [laurentEval_eq_basis, laurentEval_eq_basis,
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (((m - k : ℕ) : ℝ) : ℂ) * symmetricLaurentBasis z k) N,
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (((m - k : ℕ) : ℝ) : ℂ) * symmetricLaurentBasis z k) m]
  symm
  apply Finset.sum_subset (Finset.range_mono hmN)
  intro k _ hk
  have hmk : m ≤ k := by
    simp only [Finset.mem_range] at hk
    omega
  simp [Nat.sub_eq_zero_of_le hmk]

/-- Multiplying the normalized Fejér kernel by its length gives exactly the
literal natural-subtraction coefficients of the geometric square. -/
private theorem laurentEval_natSub {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ‖z‖ = 1) :
    laurentEval (fun l : Fin m => ((m - l.val : ℕ) : ℝ)) z =
      ((‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 : ℝ) : ℂ) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hc : (fun l : Fin m => ((m - l.val : ℕ) : ℝ)) =
      (fun l => (m : ℝ) * fejerCoeffs m l) := by
    funext l
    have hl : l.val ≤ m := Nat.le_of_lt l.isLt
    simp only [fejerCoeffs, Nat.cast_sub hl]
    rw [mul_div_cancel₀ _ hmR]
  rw [hc, laurentEval_mul, fejer_eq_abs_dirichlet_sq hz]
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hmR,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => z ^ k) m]

private theorem laurentEval_natSub_padded {m N : ℕ} (hm : 0 < m)
    (hmN : m ≤ N) {z : ℂ} (hz : ‖z‖ = 1) :
    laurentEval (fun l : Fin N => ((m - l.val : ℕ) : ℝ)) z =
      ((‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 : ℝ) : ℂ) := by
  rw [laurentEval_natSub_padding hmN, laurentEval_natSub hm hz]

/-- G5: the actually computed finite rational Laurent coefficients represent
exactly the specified convex profile on the circle, for arbitrary rational
input coefficients.  This is independent of the accepted-input certificate. -/
theorem convex_profile_coefficients_correct
    (n : ℕ) (p : Fin (n + 2) → ℚ) (z : ℂ) (hz : ‖z‖ = 1) :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval
      (fun l => (convexProfileCoefficients p l : ℝ)) z =
      ((convexProfile p z : ℝ) : ℂ) := by
  classical
  have hc : (fun l => (convexProfileCoefficients p l : ℝ)) =
      (fun l : Fin (n + 1) => ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        if i.val < j.val then
          (p i : ℝ) * (p j : ℝ) * ((j.val - i.val - l.val : ℕ) : ℝ)
        else 0) := by
    funext l
    simp only [convexProfileCoefficients, Rat.cast_sum, apply_ite,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero]
  rw [hc]
  simp_rw [laurentEval_sum]
  simp only [convexProfile, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < j.val
  · simp only [hij, if_true]
    have hgap : 0 < j.val - i.val := by omega
    have hbound : j.val - i.val ≤ n + 1 := by
      have hj := j.isLt
      omega
    rw [laurentEval_mul, laurentEval_natSub_padded hgap hbound hz]
    simp only [Complex.ofReal_mul]
  · simp [hij, laurentEval]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
