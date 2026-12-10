module

public import QuantumAlgorithmResearch.MultivarNorm.TriangularBoundaryData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
/-! # Saturation rigidity for every finite triangular contraction word

This proves the finite-word core of the forward-query boundary obstruction.
It does not identify an inverse query with its designated corner, nor assume
that arbitrary quantum circuits have already been mapped to this model.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
variable {E : Type*} [NormedAddCommGroup E]

private theorem tri_boundary0_contractive (s : TriState E) :
    triEnergy (triQueryBoundary0 s) ≤ triEnergy s := by
  simp only [triEnergy, triQueryBoundary0, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  nlinarith [sq_nonneg ‖s.left‖]

private theorem tri_run_energy_le (q : TriState E → TriState E)
    (hq : ∀ s, triEnergy (q s) ≤ triEnergy s)
    (cs : List (TriStep E)) (s : TriState E) :
    triEnergy (triRun q cs s) ≤ triEnergy s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | gate g => exact (ih (g.apply s)).trans (g.contractive s)
    | query => exact (ih (q s)).trans (hq s)

variable [NormedSpace ℝ E]

private theorem tri_boundary_half_contractive (s : TriState E) :
    triEnergy (triQueryBoundaryHalf s) ≤ triEnergy s := by
  have hs : ‖(1/2 : ℝ) • s.left + (3/4 : ℝ) • s.right‖ ≤
      (1/2 : ℝ) * ‖s.left‖ + (3/4 : ℝ) * ‖s.right‖ := by
    calc
      _ ≤ ‖(1/2 : ℝ) • s.left‖ + ‖(3/4 : ℝ) • s.right‖ := norm_add_le _ _
      _ = _ := by norm_num [norm_smul, Real.norm_eq_abs]
  have hs2 : ‖(1/2 : ℝ) • s.left + (3/4 : ℝ) • s.right‖ ^ 2 ≤
      ((1/2 : ℝ) * ‖s.left‖ + (3/4 : ℝ) * ‖s.right‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hs
  have hr : ‖(1/2 : ℝ) • s.right‖ = (1/2 : ℝ) * ‖s.right‖ := by
    norm_num [norm_smul, Real.norm_eq_abs]
  simp only [triEnergy, triQueryBoundaryHalf]
  rw [hr]
  nlinarith [sq_nonneg (‖s.left‖ - (1/2 : ℝ) * ‖s.right‖)]

private theorem tri_boundary_rigid (s : TriState E)
    (h0 : triEnergy (triQueryBoundary0 s) = triEnergy s)
    (hh : triEnergy (triQueryBoundaryHalf s) = triEnergy s) :
    triQueryBoundary0 s = s ∧ triQueryBoundaryHalf s = s ∧ triQueryZero s = s := by
  have hl : s.left = 0 := by
    have hn : ‖s.left‖ = 0 := by
      simp only [triEnergy, triQueryBoundary0, norm_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero] at h0
      nlinarith [norm_nonneg s.left]
    exact norm_eq_zero.mp hn
  have hr : s.right = 0 := by
    have hn : ‖s.right‖ = 0 := by
      norm_num [triEnergy, triQueryBoundaryHalf, hl, norm_smul, Real.norm_eq_abs] at hh
      nlinarith [norm_nonneg s.right]
    exact norm_eq_zero.mp hn
  constructor
  · cases s; simp_all [triQueryBoundary0]
  constructor
  · cases s; simp_all [triQueryBoundaryHalf]
  · cases s; simp_all [triQueryZero]

/-- If both boundary instances preserve the initial energy, every query also
acts as the zero-active query on this input, for arbitrary finite word length. -/
theorem triangular_boundary_word_rigidity (cs : List (TriStep E)) (s : TriState E)
    (h0 : triEnergy (triRun triQueryBoundary0 cs s) = triEnergy s)
    (hh : triEnergy (triRun triQueryBoundaryHalf cs s) = triEnergy s) :
    triRun triQueryZero cs s = triRun triQueryBoundary0 cs s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | gate g =>
      have hle0 := tri_run_energy_le triQueryBoundary0 tri_boundary0_contractive cs (g.apply s)
      have hleh := tri_run_energy_le triQueryBoundaryHalf tri_boundary_half_contractive cs (g.apply s)
      have hg := g.contractive s
      simp only [triRun] at h0 hh ⊢
      apply ih
      · linarith
      · linarith
    | query =>
      have hle0 := tri_run_energy_le triQueryBoundary0 tri_boundary0_contractive cs
        (triQueryBoundary0 s)
      have hleh := tri_run_energy_le triQueryBoundaryHalf tri_boundary_half_contractive cs
        (triQueryBoundaryHalf s)
      have hfirst0 := tri_boundary0_contractive s
      have hfirsth := tri_boundary_half_contractive s
      have heq0 : triEnergy (triQueryBoundary0 s) = triEnergy s := by
        simp only [triRun] at h0
        linarith
      have heqh : triEnergy (triQueryBoundaryHalf s) = triEnergy s := by
        simp only [triRun] at hh
        linarith
      obtain ⟨hz, hhalf, hzero⟩ := tri_boundary_rigid s heq0 heqh
      simp only [triRun, hz, hhalf, hzero] at h0 hh ⊢
      exact ih s h0 hh

/-- A finite word fixing a nonzero initial state at both boundary instances
cannot send it to zero for the zero-active instance. -/
theorem triangular_boundary_no_zero (cs : List (TriStep E)) (s : TriState E)
    (hs : 0 < triEnergy s)
    (h0 : triRun triQueryBoundary0 cs s = s)
    (hh : triRun triQueryBoundaryHalf cs s = s) :
    triRun triQueryZero cs s ≠ triZeroState E := by
  have he := triangular_boundary_word_rigidity cs s
    (by rw [h0]) (by rw [hh])
  rw [he, h0]
  intro hz
  have hez : triEnergy s = 0 := by rw [hz]; simp [triEnergy, triZeroState]
  linarith

end QuantumAlgorithmResearch.MultivarNorm
