module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpacePlainEntry
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechSchur
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceComparison
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceSechSchur
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! # Exact local-Z dephasing inside the complete Pauli parent

The actual computational-basis Z matrices give a diagonal source Gram,
with mass `2 C` per disagreeing physical bit. This identity holds at every
real temperature parameter and for every kernel normalized at zero.
The full X/Y/Z family splits into the three actual proposal families;
positivity of X and Y therefore leaves this exact Z mass as a lower bound
on every complex quadratic form, including all coherence coordinates.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- Number of physical sites on which two computational states disagree. -/
noncomputable def fullPauliMismatchCount (n : ℕ)
    (a b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b).card

theorem fullPauliMismatchCount_eq_zero_iff (n : ℕ)
    (a b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPauliMismatchCount n a b = 0 ↔ a = b := by
  classical
  constructor
  · intro h
    have he : (Finset.univ.filter fun i : Fin n =>
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b) = ∅ :=
      Finset.card_eq_zero.mp h
    apply (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)).symm.injective
    funext i
    change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i a = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i b
    by_contra hbit
    have hm : i ∈ (Finset.univ.filter fun j : Fin n =>
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j a ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbit⟩
    rw [he] at hm
    simp at hm
  · rintro rfl
    simp [fullPauliMismatchCount]

theorem fullPauliMismatchCount_pos (n : ℕ)
    (a b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hab : a ≠ b) :
    0 < fullPauliMismatchCount n a b := by
  exact Nat.pos_of_ne_zero fun h => hab
    ((fullPauliMismatchCount_eq_zero_iff n a b).mp h)

private theorem dephasing_phase_mass (a b : ZMod 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * phaseOfBit a * phaseOfBit b =
      if a ≠ b then ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) : ℂ) else 0 := by
  have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    norm_num [phaseOfBit] <;> ring

private theorem dephasing_theta (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (a b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPlainTheta lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) a b =
      if a = b then ∑ _i : Fin n, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 : ℝ) : ℂ) else 0 := by
  classical
  have hsite (i : Fin n) :
      (∑ r : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam r - lam a) (lam r - lam b) / 2 *
          Real.exp (-(β * (2 * lam r - lam a - lam b)) / 4) : ℝ) : ℂ) *
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i a r * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i r b) =
        if a = b then ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst b
        have he : 2 * lam a - lam a - lam a = 0 := by ring
        simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, he, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self,
          mul_assoc, phaseOfBit_mul_self]
      · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, hab]
    · intro r _ hra
      simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, Ne.symm hra]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  unfold fullPlainTheta
  simp_rw [hsite]
  by_cases hab : a = b <;> simp [hab]

private theorem dephasing_plain_gram (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) =
      Matrix.diagonal (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) =>
        ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (fullPauliMismatchCount n p.1 p.2 : ℝ) : ℝ) : ℂ)) := by
  classical
  ext p q
  rw [fullGramMatrix_plain_entry lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_isHermitian n),
    dephasing_theta, dephasing_theta]
  by_cases hpq : p = q
  · subst q
    have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0 = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by
      simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self]
    simp only [ite_true, sub_self, mul_zero, zero_div,
      Real.cosh_zero, hw, mul_one,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, Matrix.diagonal_apply_eq]
    calc
      _ = ∑ i : Fin n, (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 : ℝ) : ℂ) + ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 : ℝ) : ℂ) -
          (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * (phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1) *
            phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, if Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2
          then ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← dephasing_phase_mass]
        push_cast
        ring
      _ = (fullPauliMismatchCount n p.1 p.2 : ℂ) * ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) : ℂ) := by
        rw [← Finset.sum_filter]
        simp [fullPauliMismatchCount, nsmul_eq_mul]
      _ = _ := by push_cast; ring
  · have hparts : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext h.1 h.2)
    rcases hparts with h₁ | h₂
    · simp [h₁, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, hpq]
    · simp [h₂, Ne.symm h₂, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply, hpq]

/-- Exact source-derived local-Z mass on the full complex operator space.
No assumptions on the energy table or on the sign of `β` are needed. -/
theorem fullPauliZ_gram_eq_diagonal
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) =
      Matrix.diagonal (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) =>
        ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (fullPauliMismatchCount n p.1 p.2 : ℝ) : ℝ) : ℂ)) := by
  classical
  ext p q
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_kernel_entry, dephasing_plain_gram]
  by_cases hpq : p = q
  · subst q
    simp [hkern]
  · simp [hpq]

/-- The actual Z source acts by the computed bit-disagreement mass. -/
theorem fullPauliZ_gram_mulVec
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) *ᵥ z) p =
      ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (fullPauliMismatchCount n p.1 p.2 : ℝ) : ℝ) : ℂ) * z p := by
  rw [fullPauliZ_gram_eq_diagonal lam β kern hkern]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- Exact complex quadratic form of the actual dephasing source. -/
theorem fullPauliZ_gram_rayleigh
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)) z =
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ p, (fullPauliMismatchCount n p.1 p.2 : ℝ) *
        Complex.normSq (z p) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh dotProduct
  simp only [fullPauliZ_gram_mulVec lam β kern hkern, Pi.star_apply,
    Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : star (z p) *
      (((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (fullPauliMismatchCount n p.1 p.2 : ℝ) : ℝ) : ℂ) * z p) =
      ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (fullPauliMismatchCount n p.1 p.2 : ℝ) : ℝ) : ℂ) *
        (z p * star (z p)) := by ring
  rw [he, Complex.star_def, Complex.mul_conj]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The genuine complete Pauli assembly is the sum of its X, Y, and Z
proposal assemblies, for arbitrary real damping kernels. -/
theorem fullPauliXYZ_gram_split
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n) := by
  classical
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_y,
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_z, Finset.sum_add_distrib]

/-- Removing the actual Z source leaves the two positive actual X/Y
source assemblies, on the entire complex operator space. -/
theorem fullPauliXYZ_plain_sub_Z_posSemidef
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)).PosSemidef := by
  rw [fullPauliXYZ_gram_split, add_sub_cancel_right]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n)).add
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n))

theorem fullPauliXYZ_damped_sub_Z_posSemidef
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)).PosSemidef := by
  rw [fullPauliXYZ_gram_split, add_sub_cancel_right]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_posSemidef hβ lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n)).add
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_posSemidef hβ lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n))

/-- On a fixed disagreement-count sector the actual Z quadratic form
is exactly a scalar multiple of the full complex squared norm. -/
theorem fullPauliZ_fixedMismatch_rayleigh
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) (k : ℕ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, z p ≠ 0 → fullPauliMismatchCount n p.1 p.2 = k) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)) z =
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (k : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  rw [fullPauliZ_gram_rayleigh lam β kern hkern, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
  calc
    _ = 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ p, (k : ℝ) * Complex.normSq (z p) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : z p = 0
      · simp [hp]
      · rw [hz p hp]
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- A vector supported on coordinates with at least `k` differing bits
receives at least `2 C k` from the actual Z source. -/
theorem fullPauliZ_mismatch_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) (k : ℕ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, z p ≠ 0 → k ≤ fullPauliMismatchCount n p.1 p.2) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (k : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)) z := by
  rw [fullPauliZ_gram_rayleigh lam β kern hkern, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, mul_assoc,
    Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : z p = 0
  · simp [hp]
  · have hc : (k : ℝ) ≤ (fullPauliMismatchCount n p.1 p.2 : ℝ) := by
      exact_mod_cast hz p hp
    exact mul_le_mul_of_nonneg_right hc (Complex.normSq_nonneg (z p))

theorem fullPauliXYZ_plain_mismatch_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, z p ≠ 0 → k ≤ fullPauliMismatchCount n p.1 p.2) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (k : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hZ := fullPauliZ_mismatch_lowerBound lam β (fun _ => 1) rfl k z hz
  have hXY := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg (fullPauliXYZ_plain_sub_Z_posSemidef lam hβ) z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub] at hXY
  linarith

theorem fullPauliXYZ_damped_mismatch_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ p, z p ≠ 0 → k ≤ fullPauliMismatchCount n p.1 p.2) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (k : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hk : (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) 0 = 1 := by
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  have hZ := fullPauliZ_mismatch_lowerBound lam β
    (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) hk k z hz
  have hXY := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg (fullPauliXYZ_damped_sub_Z_posSemidef lam hβ) z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub] at hXY
  linarith

/-- Every coherence vector receives at least one site's exact `2 C` mass
from the actual Z proposals. -/
theorem fullPauliZ_coherence_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (hkern : kern 0 = 1) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ a, z (a, a) = 0) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n)) z := by
  rw [fullPauliZ_gram_rayleigh lam β kern hkern, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
  apply Finset.sum_le_sum
  rintro ⟨a, b⟩ _
  by_cases hab : a = b
  · subst b
    simp [hz]
  · have hc : (1 : ℝ) ≤ (fullPauliMismatchCount n a b : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr (fullPauliMismatchCount_pos n a b hab)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc (Complex.normSq_nonneg (z (a, b)))

theorem fullPauliXYZ_plain_coherence_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (hz : ∀ a, z (a, a) = 0) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hZ := fullPauliZ_coherence_lowerBound lam β (fun _ => 1) rfl z hz
  have hXY := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg (fullPauliXYZ_plain_sub_Z_posSemidef lam hβ) z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub] at hXY
  linarith

theorem fullPauliXYZ_damped_coherence_lowerBound
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (hz : ∀ a, z (a, a) = 0) :
    2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z := by
  have hk : (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) 0 = 1 := by
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  have hZ := fullPauliZ_coherence_lowerBound lam β
    (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) hk z hz
  have hXY := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg (fullPauliXYZ_damped_sub_Z_posSemidef lam hβ) z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub] at hXY
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
