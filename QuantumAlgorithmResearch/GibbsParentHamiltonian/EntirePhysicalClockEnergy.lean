import QuantumAlgorithmResearch.GibbsParentHamiltonian.ComplexGaussianClock
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Entire extension of the same all-input energy. The holomorphic pairing
uses the reflected parameter in its conjugate-linear slot. -/
open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*} [Fintype P]

theorem differentiable_complexClockProposal (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Differentiable ℂ (fun z => complexClockProposal H hH β z A) := by
  simp only [complexClockProposal,bohrMultiplier_eq_sum,hermPhysicalCoordinates_sum,hermPhysicalCoordinates_smul]
  apply Differentiable.fun_sum
  intro i _
  fun_prop

noncomputable def holomorphicClockFamily (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (Y : Operator D) (z : ℂ) : EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  kmsCommutatorVector (hermGibbs H hH β) (fun p => complexClockProposal H hH β z (A p)) Y

theorem differentiable_holomorphicClockFamily (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (Y : Operator D) : Differentiable ℂ (holomorphicClockFamily H hH β A Y) := by
  have h : Differentiable ℂ (fun z : ℂ => fun p => complexClockProposal H hH β z (A p)) :=
    differentiable_pi.mpr fun p => differentiable_complexClockProposal H hH β (A p)
  have h' := (kmsCommutatorVectorCLM (P:=P) (hermGibbs H hH β) Y).differentiable.comp h
  simpa only [Function.comp_def,kmsCommutatorVectorCLM_apply,holomorphicClockFamily] using! h'

noncomputable def entirePauliClockEnergy {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (z : ℂ) : ℂ :=
  let V := holomorphicClockFamily H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (thermalUnSandwich (hermGibbs H hH β) X)
  ((1/(6*(n:ℝ)):ℝ):ℂ)*inner ℂ (V (conj z)) (V z)

theorem differentiable_entirePauliClockEnergy {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : Differentiable ℂ (entirePauliClockEnergy H hH β X) := by
  let V := holomorphicClockFamily H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (thermalUnSandwich (hermGibbs H hH β) X)
  have hV : Differentiable ℂ V := differentiable_holomorphicClockFamily _ _ _ _ _
  have hcoord := (differentiable_piLp 2).mp hV
  unfold entirePauliClockEnergy
  change Differentiable ℂ (fun z => _ * inner ℂ (V (conj z)) (V z))
  apply Differentiable.const_mul
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  apply Differentiable.fun_sum
  intro i _
  apply (hcoord i).mul
  intro z
  exact differentiableAt_conj_conj_iff.mpr (hcoord i (conj z))

/-- The complex continuation agrees with the actual original energy on
the entire real line. -/
theorem entirePauliClockEnergy_real {n : ℕ} (hn : 0<n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (u : ℝ) :
    entirePauliClockEnergy H hH β X (u:ℂ) =
      (physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X : ℂ) := by
  rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]
  simp only [entirePauliClockEnergy,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,
    holomorphicClockFamily,complexClockProposal_real,filteredClockJet,hamiltonianCommutatorIterate,
    pow_zero,one_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

/-- Bound on the full holomorphic energy on every horizontal line. Both
retained KMS vector factors cost exp(2y²); the physical real F(u) appears at
the corresponding real coordinate, not an absolute n-dependent matrix norm. -/
theorem entirePauliClockEnergy_strip_oneTenth {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0<n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0<β) (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hs : |β| * (k:ℝ)*K ≤ 1/10)
    (u y : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖entirePauliClockEnergy (pauliProductHamiltonian w J) hH β X ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (21/10:ℝ)^2 * Real.exp (4*y^2) *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let Y := thermalUnSandwich (hermGibbs H hH β) X
  let V := holomorphicClockFamily H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  let s : ℝ := 1/(6*(n:ℝ))
  have hs0 : 0≤s := by dsimp [s]; positivity
  have hp (t : ℝ) : ‖V ((u:ℂ)+(t:ℂ)*Complex.I)‖ ≤
      (21/10:ℝ)*Real.exp (2*t^2)*‖V (u:ℂ)‖ :=
    complexClockProposal_family_norm_oneTenth w J hH hβ K hK0 k hk1 hk hK hs u t Y
  have hr : physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      s*‖V (u:ℂ)‖^2 := by
    rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]
    simp only [s,V,holomorphicClockFamily,complexClockProposal_real,filteredClockJet,
      hamiltonianCommutatorIterate,pow_zero,one_smul]
    rfl
  have hn' : ‖V (conj ((u:ℂ)+(y:ℂ)*Complex.I))‖ ≤ (21/10:ℝ)*Real.exp (2*y^2)*‖V (u:ℂ)‖ := by
    simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul,neg_sq] using hp (-y)
  change ‖(s:ℂ)*inner ℂ (V _) (V _)‖ ≤ _ * physicalDllTimePlainEnergy H hH β (β*u) _ X
  rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
  apply le_trans (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul hn' (hp y) (norm_nonneg _) (by positivity))) hs0)
  have he : Real.exp (2*y^2)*Real.exp (2*y^2)=Real.exp (4*y^2) := by rw [←Real.exp_add]; congr 1; ring
  rw [←he]
  exact le_of_eq (by ring)

#print axioms differentiable_entirePauliClockEnergy
#print axioms entirePauliClockEnergy_real
#print axioms entirePauliClockEnergy_strip_oneTenth
end QuantumAlgorithmResearch.GibbsParentHamiltonian
