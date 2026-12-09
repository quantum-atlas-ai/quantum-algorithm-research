import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechGaussianOverlap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-! Spectral algebra for a clock acting on a disjoint ZZ dimer. The spectral set
is the input from the explicit XOR block computation; this file does not identify
the full physical parent with that matrix by definition. -/
open Set
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def dimerRawGap (a : ℝ) : ℝ := 8 * Real.exp (-(a^2)) * Real.exp (-|a|)

/-- The union of the raw dimer-block spectral values from the XOR decomposition;
multiplicity does not affect the positive spectral gap. q is the phase modulus. -/
def dimerRawSpectrum (a q : ℝ) : Set ℝ :=
  let g := Real.exp (-(a^2))
  let c := Real.cosh a
  {v | v=0 ∨ v=8*g*Real.exp a ∨ v=8*g*Real.exp (-a) ∨ v=16*g*c ∨
    v=4+8*g*c-4*g*c*q ∨ v=4+8*g*c+4*g*c*q ∨
    v=8+8*g*Real.exp a ∨ v=8+8*g*Real.exp (-a)}

/-- Clock-independent strict positive floor, attained in the population block. -/
theorem dimerRawGap_isLeast (a q : ℝ) (hq0 : 0≤q) (hq : q≤1) :
    IsLeast {v : ℝ | v ∈ dimerRawSpectrum a q ∧ 0<v} (dimerRawGap a) := by
  let g := Real.exp (-(a^2))
  let c := Real.cosh a
  let e := Real.exp (-|a|)
  have hg : 0<g := Real.exp_pos _
  have hgle : g≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a])
  have he : 0<e := Real.exp_pos _
  have hele : e≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg a))
  have hc : 1≤c := Real.one_le_cosh a
  have hE : 0 < g*e := mul_pos hg he
  have hE1 : g*e ≤ 1 := (mul_le_mul hgle hele he.le zero_le_one).trans_eq (one_mul 1)
  have hEC : g*e ≤ g*c := mul_le_mul_of_nonneg_left (hele.trans hc) hg.le
  have hp : e ≤ Real.exp a := Real.exp_le_exp.mpr (neg_abs_le a)
  have hm : e ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg (le_abs_self a))
  have hP := mul_le_mul_of_nonneg_left hp hg.le
  have hM := mul_le_mul_of_nonneg_left hm hg.le
  have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg hg.le (zero_le_one.trans hc))
  have hq'' := mul_nonneg (mul_nonneg hg.le (zero_le_one.trans hc)) hq0
  change IsLeast {v : ℝ | (v=0 ∨ v=8*g*Real.exp a ∨ v=8*g*Real.exp (-a) ∨ v=16*g*c ∨
    v=4+8*g*c-4*g*c*q ∨ v=4+8*g*c+4*g*c*q ∨
    v=8+8*g*Real.exp a ∨ v=8+8*g*Real.exp (-a)) ∧ 0<v} (8*g*e)
  refine ⟨⟨?_, by positivity⟩, ?_⟩
  · by_cases h : 0≤a
    · exact Or.inr (Or.inr (Or.inl (by simp [e, abs_of_nonneg h])))
    · exact Or.inr (Or.inl (by simp [e, abs_of_nonpos (le_of_not_ge h)]))
  · rintro y ⟨hy, hy0⟩
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith

theorem dimerRawGap_pos (a : ℝ) : 0 < dimerRawGap a := by unfold dimerRawGap; positivity

/-- Larger absolute dimer coupling yields the smaller positive raw gap. -/
theorem dimerRawGap_antitone_abs {a b : ℝ} (h : |a| ≤ |b|) : dimerRawGap b ≤ dimerRawGap a := by
  have h2 : a^2 ≤ b^2 := sq_le_sq.mpr h
  simp only [dimerRawGap, mul_assoc, ← Real.exp_add, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<8),
    Real.exp_le_exp]
  linarith

/-- The published 1/(6n)=1/(12m) normalization and scalar C0, for n=2m
sites. This is an exact algebraic identification, not an extra normalization. -/
theorem dimerRawGap_normalize (a : ℝ) (m : ℕ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(12*(m:ℝ)) * dimerRawGap a =
      (2*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(3*(m:ℝ))) * Real.exp (-(a^2)-|a|) := by
  rw [sub_eq_add_neg, Real.exp_add]
  unfold dimerRawGap
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp
    ring

#print axioms dimerRawGap_isLeast

open Matrix Polynomial
open scoped ComplexConjugate

/-- Population XOR block in computational-index order 00,01,10,11. -/
def dimerPopulationMatrix (A B r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A, -r, -r, 0;
    -r, B, 0, -r;
    -r, 0, B, -r;
    0, -r, -r, A]

/-- Symbolic determinant before using the physical identity AB=4r². -/
theorem dimerPopulation_charpoly_eval (A B r x : ℝ) :
    (dimerPopulationMatrix A B r).charpoly.eval x =
    (x-A)*(x-B)*((x-A)*(x-B)-4*r^2) := by
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, dimerPopulationMatrix, Fin.succAbove]
  ring

/-- One coherence XOR block: diagonal d and off-diagonal entries
-κz and -κconj(z). The clock may be asymmetric. -/
noncomputable def dimerCoherenceMatrix (d κ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(d:ℂ), -(κ:ℂ)*z; -(κ:ℂ)*conj z, (d:ℂ)]

theorem dimerCoherence_charpoly_eval (d κ : ℝ) (z x : ℂ) :
    (dimerCoherenceMatrix d κ z).charpoly.eval x =
    (x - ((d:ℂ) + (κ:ℂ)*(‖z‖:ℂ))) * (x - ((d:ℂ) - (κ:ℂ)*(‖z‖:ℂ))) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp [Matrix.scalar_apply, dimerCoherenceMatrix]
  have hz : z*conj z = (‖z‖ : ℂ)^2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination -((κ:ℂ)^2)*hz

#print axioms dimerPopulation_charpoly_eval
#print axioms dimerCoherence_charpoly_eval

/-- Physical population parameters obey A*B=4r²; all four roots are
displayed including zero. -/
theorem dimerPopulation_physical_roots (a x : ℝ) :
    let g := Real.exp (-(a^2))
    let A := 8*g*Real.exp a
    let B := 8*g*Real.exp (-a)
    (dimerPopulationMatrix A B (4*g)).charpoly.eval x =
      (x-A)*(x-B)*x*(x-16*g*Real.cosh a) := by
  dsimp only
  rw [dimerPopulation_charpoly_eval, Real.cosh_eq]
  have h : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (64 * Real.exp (-(a^2))^2 *
    (x-8*Real.exp (-(a^2))*Real.exp a) * (x-8*Real.exp (-(a^2))*Real.exp (-a))) * h

/-- All XOR block eigenvalue candidates are nonnegative for every probability
clock, and hence also for an arbitrary admissible phase |z|≤1. -/
theorem dimerRawSpectrum_nonneg {a q y : ℝ} (hq0 : 0≤q) (hq : q≤1)
    (hy : y ∈ dimerRawSpectrum a q) : 0 ≤ y := by
  let g := Real.exp (-(a^2))
  let c := Real.cosh a
  have hgc : 0 ≤ g*c := mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hqm := mul_le_mul_of_nonneg_left hq hgc
  change y=0 ∨ y=8*g*Real.exp a ∨ y=8*g*Real.exp (-a) ∨ y=16*g*c ∨
    y=4+8*g*c-4*g*c*q ∨ y=4+8*g*c+4*g*c*q ∨
    y=8+8*g*Real.exp a ∨ y=8+8*g*Real.exp (-a) at hy
  have hg : 0<g := Real.exp_pos _
  have hc : 0<c := Real.cosh_pos _
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> first | positivity | nlinarith

/-- Eigenvalue sums for a tensor sum of disjoint blocks. Passing from an actual
tensor parent to this set requires the corresponding Kronecker-sum identity. -/
def dimerClockSumSpectrum {m : ℕ} (a q : Fin m → ℝ) : Set ℝ :=
  {y | ∃ v : Fin m → ℝ, (∀ j, v j ∈ dimerRawSpectrum (a j) (q j)) ∧ ∑ j, v j = y}

theorem dimerClockSumGap_isLeast {m : ℕ} (a q : Fin m → ℝ) (hq0 : ∀ j, 0≤q j)
    (hq : ∀ j, q j ≤ 1) (j : Fin m) (hmax : ∀ i, |a i| ≤ |a j|) :
    IsLeast {y : ℝ | y ∈ dimerClockSumSpectrum a q ∧ 0<y} (dimerRawGap (a j)) := by
  classical
  have hgap (i : Fin m) := dimerRawGap_isLeast (a i) (q i) (hq0 i) (hq i)
  refine ⟨⟨?_, dimerRawGap_pos _⟩, ?_⟩
  · refine ⟨Pi.single j (dimerRawGap (a j)), ?_, by simp⟩
    intro i
    by_cases h : i = j
    · subst i; simpa using (hgap j).1.1
    · simp [Pi.single_eq_of_ne h, dimerRawSpectrum]
  · rintro y ⟨⟨v, hv, rfl⟩, hy⟩
    have hnon (i : Fin m) := dimerRawSpectrum_nonneg (hq0 i) (hq i) (hv i)
    obtain ⟨i, hi⟩ : ∃ i, 0<v i := by
      by_contra! hn
      exact hy.not_ge (Finset.sum_nonpos (fun i _ => hn i))
    exact (dimerRawGap_antitone_abs (hmax i)).trans (((hgap i).2 ⟨hv i, hi⟩).trans
      (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_univ i)))

/-- Scaling the literal eigenvalue-sum spectrum by the true clock constant
C0/(12m) gives the normalized minimum positive eigenvalue. -/
theorem dimerClockNormalizedGap_isLeast {m : ℕ} (a q : Fin m → ℝ) (hq0 : ∀ j, 0≤q j)
    (hq : ∀ j, q j ≤ 1) (j : Fin m) (hmax : ∀ i, |a i| ≤ |a j|) :
    IsLeast {y : ℝ | y ∈ (fun x : ℝ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(12*(m:ℝ))*x) '' dimerClockSumSpectrum a q ∧ 0<y}
      ((2*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(3*(m:ℝ)))*Real.exp (-(a j)^2-|a j|)) := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hC : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(12*(m:ℝ)) := div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by positivity)
  have h := dimerClockSumGap_isLeast a q hq0 hq j hmax
  rw [← dimerRawGap_normalize]
  refine ⟨⟨⟨_, h.1.1, rfl⟩, mul_pos hC h.1.2⟩, ?_⟩
  rintro y ⟨⟨x, hx, rfl⟩, hxy⟩
  exact mul_le_mul_of_nonneg_left (h.2 ⟨hx, (mul_pos_iff_of_pos_left hC).mp hxy⟩) hC.le

#print axioms dimerPopulation_physical_roots
#print axioms dimerClockNormalizedGap_isLeast

end QuantumAlgorithmResearch.GibbsParentHamiltonian
