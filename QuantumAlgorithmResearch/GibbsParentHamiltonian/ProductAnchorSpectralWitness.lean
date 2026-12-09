module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
public import Mathlib.Tactic

@[expose] public section

/-! # The last possible dark line of a product-ground two-qubit cell
In the energy coordinates orthogonal to a product ground state, let z be
the doubly flipped product vector. If z sees at least two energy levels
on the same (positive) side of the anchor, its inverse-filtered column
cannot be an eigenline of the actual Gaussian filter of z z*. Energy zero,
degeneracies and vanishing coordinates are allowed. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Complex Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem anchor_gaussian_ratio (β x y : ℝ) :
    dllGaussianFilter β x * dllGaussianFilter β (x-y) / dllGaussianFilter β y =
      Real.exp ((β^2/4)*x*(y-x)) := by
  simp only [dllGaussianFilter,← Real.exp_add,← Real.exp_sub]
  congr 1; ring

/-- Two populated extremal support energies give strictly different scalar
averages; no lower bound on an energy spacing or a spectral weight is used. -/
theorem anchor_extreme_average_lt {ι : Type*} [Fintype ι] (w e : ι → ℝ)
    (hw : ∀ i, 0≤w i) {α : ℝ} (hα : 0<α) (lo hi : ι)
    (hl : 0≤e lo) (hgap : e lo < e hi) (hwlo : 0<w lo)
    (hband : ∀ i, w i ≠ 0 → e lo ≤ e i ∧ e i ≤ e hi) :
    (∑ i, w i*Real.exp (α*e hi*(e i-e hi))) <
      ∑ i, w i*Real.exp (α*e lo*(e i-e lo)) := by
  have hh : 0<e hi := lt_of_le_of_lt hl hgap
  calc
    _ < ∑ i, w i := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hz : w i=0
        · simp [hz]
        have hx := (hband i hz).2
        nth_rw 2 [← mul_one (w i)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le hh.le) (sub_nonpos.mpr hx))) (hw i)
      · refine ⟨lo,Finset.mem_univ _,?_⟩
        nth_rw 2 [← mul_one (w lo)]
        exact mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr
          (mul_neg_of_pos_of_neg (mul_pos hα hh) (sub_neg.mpr hgap))) hwlo
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      by_cases hz : w i=0
      · simp [hz]
      have hx := (hband i hz).1
      nth_rw 1 [← mul_one (w i)]
      exact mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
        (mul_nonneg (mul_nonneg hα.le hl) (sub_nonneg.mpr hx))) (hw i)

variable {D : ℕ}

noncomputable def anchorInverseColumn (e : Fin D → ℝ) (β : ℝ) (z : Fin D → ℂ) (i : Fin D) : ℂ :=
  z i / (dllGaussianFilter β (e i) : ℂ)

private theorem anchor_eigen_average (e : Fin D → ℝ) (β : ℝ) (z : Fin D → ℂ) (c : ℂ)
    (he : (bohrMultiplier e (fun t => (dllGaussianFilter β t : ℂ))
      (fun i j => z i * starRingEnd ℂ (z j))).mulVec (anchorInverseColumn e β z) =
        c • anchorInverseColumn e β z) (i : Fin D) (hz : z i ≠ 0) :
    (∑ j, Complex.normSq (z j)*Real.exp ((β^2/4)*e i*(e j-e i))) = c.re := by
  let g := dllGaussianFilter β
  have hg (x : ℝ) : (g x : ℂ)≠0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have hh := congrFun he i
  change (∑ j, ((g (e i-e j) : ℂ)*(z i*starRingEnd ℂ (z j))) *
      (z j/(g (e j) : ℂ))) = c*(z i/(g (e i) : ℂ)) at hh
  have h1 (j : Fin D) : ((g (e i-e j) : ℂ)*(z i*starRingEnd ℂ (z j)))*(z j/(g (e j) : ℂ)) =
      (z i/(g (e i) : ℂ)) * ((Complex.normSq (z j) * Real.exp ((β^2/4)*e i*(e j-e i)) : ℝ) : ℂ) := by
    rw [← anchor_gaussian_ratio]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    have hgi : (dllGaussianFilter β (e i) : ℂ) ≠ 0 := hg _
    have hgj : (dllGaussianFilter β (e j) : ℂ) ≠ 0 := hg _
    dsimp only [g]
    field_simp [hgi,hgj]
  simp_rw [h1] at hh
  rw [← Finset.mul_sum,mul_comm c] at hh
  have hcancel := mul_left_cancel₀ (div_ne_zero hz (hg _)) hh
  have hr := congrArg Complex.re hcancel
  simpa only [Complex.re_sum,Complex.ofReal_re] using hr

/-- A matrix statement for the genuine entrywise DLL filter of a rank-one
operator; the surrounding physical coordinates are precisely those of
hermEnergyCoordinates_physicalFilteredProposal. -/
theorem anchor_inverseColumn_not_eigen (e : Fin D → ℝ) {β : ℝ} (hβ : 0<β)
    (z : Fin D → ℂ) (lo hi : Fin D) (hl : 0≤e lo) (hgap : e lo<e hi)
    (hlo : z lo≠0) (hhi : z hi≠0)
    (hband : ∀ i, z i≠0 → e lo≤e i ∧ e i≤e hi) :
    ¬∃ c : ℂ, (bohrMultiplier e (fun t => (dllGaussianFilter β t : ℂ))
      (fun i j => z i*starRingEnd ℂ (z j))).mulVec (anchorInverseColumn e β z) =
        c • anchorInverseColumn e β z := by
  rintro ⟨c,he⟩
  have h := anchor_extreme_average_lt (fun i => Complex.normSq (z i)) e
    (fun _ => Complex.normSq_nonneg _) (α:=β^2/4) (by positivity) lo hi hl hgap
    (Complex.normSq_pos.mpr hlo) (fun i hi => hband i (fun hz => hi (by simp [hz])))
  rw [anchor_eigen_average e β z c he hi hhi,anchor_eigen_average e β z c he lo hlo] at h
  exact lt_irrefl _ h

#print axioms anchor_inverseColumn_not_eigen
end QuantumAlgorithmResearch.GibbsParentHamiltonian
