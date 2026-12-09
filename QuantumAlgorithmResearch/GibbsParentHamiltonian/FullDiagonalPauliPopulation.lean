module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationGroundTransform
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationPairBound
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! # Actual Pauli population form and a dimension-independent gap upper bound

The X/Y entries are consumed from the actual local Pauli matrices. Their
population form is the complete weighted hypercube edge form; Z contributes
zero on diagonal inputs. A centered one-bit test vector eliminates every
other site, so the genuine population Rayleigh infimum is at most `4 C`.
No locality or bound on the real energy table is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- Contribution of one actual pair of X/Y proposals to the population form.
The sum is directed, so each undirected edge occurs twice. -/
noncomputable def fullPauliPopulationSiteEnergy
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (i : Fin n) : ℝ :=
  ∑ x, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
    (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) *
      Complex.normSq (fullPopulationAmplitude lam β z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x))

/-- Exact assembly of the actual complete Pauli population compression. -/
theorem fullDiagonalPauli_population_dirichlet
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z =
      ∑ i : Fin n, fullPauliPopulationSiteEnergy lam β z i := by
  classical
  rw [fullPopulationMatrix_rayleigh_eq_dirichlet_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_y, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_z,
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_normSq, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_normSq, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_normSq]
  have hxy : (∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 2) *
        (if a.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i a.2 then 1 else 0) *
        Complex.normSq (fullPopulationAmplitude lam β z a)) =
        fullPauliPopulationSiteEnergy lam β z i / 2 := by
    unfold fullPauliPopulationSiteEnergy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hz : (∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) / 2) *
        (if a.1 = a.2 then 1 else 0) *
        Complex.normSq (fullPopulationAmplitude lam β z a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a.1 = a.2
    · simp [h, fullPopulationAmplitude, Qatlib.Concepts.GibbsSource.SourceForms.fullNu]
    · simp [h]
  rw [hxy, hz]
  ring

/-- One site's complete X/Y population contribution is bounded by `4 C`
on every complex population vector. -/
theorem fullPauliPopulationSiteEnergy_le_fourC
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (i : Fin n) :
    fullPauliPopulationSiteEnergy lam β z i ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  have hterm (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) *
        Complex.normSq (fullPopulationAmplitude lam β z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) ≤
      2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Complex.normSq (z x) + Complex.normSq (z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))) := by
    have h := fullPopulation_edge_energy_le_fourC β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) (z x) (z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))
    change 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) *
        Complex.normSq (fullPopulationAmplitude lam β z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x)) ≤
      4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Complex.normSq (z x) + Complex.normSq (z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))) at h
    linarith
  have hperm : (∑ x, Complex.normSq (z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))) =
      ∑ x, Complex.normSq (z x) := by
    simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv_apply] using
      Equiv.sum_comp (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n i) (fun x => Complex.normSq (z x))
  calc
    _ ≤ ∑ x, 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC *
        (Complex.normSq (z x) + Complex.normSq (z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))) :=
      Finset.sum_le_sum fun x _ => hterm x
    _ = 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hperm, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
      ring

/-- A single physical site supplies a nonconstant Gibbs-weighted test
function. After its exact Gibbs projection only that site's energy remains. -/
theorem fullDiagonalPauli_populationGap_le_fourC_of_site
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (j : Fin n) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by
  classical
  let g := fullPopulationGibbsVector lam β
  let f : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ := fun x => phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x)
  let v : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ := fun x => g x * f x
  let c : ℂ := (star g ⬝ᵥ v) / (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq g : ℂ)
  let z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ := fun x => g x * (f x - c)
  have hgx (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : g x ≠ 0 := by
    dsimp only [g]
    rw [fullPopulationGibbsVector_apply]
    exact_mod_cast Real.exp_ne_zero (-(β * lam x) / 2)
  let x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) := ⟨0, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_pos n⟩
  have hg : g ≠ 0 := by
    intro h
    exact hgx x (congrFun h x)
  have hzproj : z = Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement g *ᵥ v := by
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement_mulVec]
    funext x
    change g x * (f x - c) = g x * f x - c * g x
    ring
  have horth : star g ⬝ᵥ z = 0 := by
    rw [hzproj]
    exact Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement_orthogonal g v hg
  have hflip : f (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) = -(f x) := by
    dsimp only [f]
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, phaseOfBit_add, phaseOfBit_one, mul_neg_one]
  have hz0 : z ≠ 0 := by
    intro hzero
    have hfx : f x = c := by
      have he : g x * (f x - c) = 0 := congrFun hzero x
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hgx x))
    have hfy : f (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) = c := by
      have he : g (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) * (f (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) - c) = 0 :=
        congrFun hzero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hgx _))
    have heq := hfy.trans hfx.symm
    rw [hflip] at heq
    have hf0 : f x = 0 := by linear_combination -(1 / 2 : ℂ) * heq
    have hn := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliPhase_normSq (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x)
    change Complex.normSq (f x) = 1 at hn
    rw [hf0] at hn
    norm_num at hn
  have henergy : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z =
      fullPauliPopulationSiteEnergy lam β z j := by
    rw [fullDiagonalPauli_population_dirichlet]
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hij
      unfold fullPauliPopulationSiteEnergy
      refine Finset.sum_eq_zero fun y _ => ?_
      have hf : f (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y) = f y := by
        dsimp only [f]
        rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n i j (Ne.symm hij)]
      have ha : fullPopulationAmplitude lam β z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y, y) = 0 := by
        dsimp only [z, g]
        rw [fullPopulationAmplitude_gibbs_centered]
        simp only [hf, sub_self, mul_zero]
      rw [ha, Complex.normSq_zero, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hgap := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_mul_normSq_le
    (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) g z horth
  change fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z at hgap
  rw [henergy] at hgap
  have hbound := hgap.trans (fullPauliPopulationSiteEnergy_le_fourC lam β z j)
  by_contra h
  have hlt : 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC < fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := lt_of_not_ge h
  have hp := mul_pos (sub_pos.mpr hlt) (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_pos z hz0)
  nlinarith

/-- The actual arbitrary-size complete Pauli population gap is at most `4 C`.
The statement permits arbitrary real beta; positivity is a separate theorem. -/
theorem fullDiagonalPauli_populationGap_le_fourC (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC :=
  fullDiagonalPauli_populationGap_le_fourC_of_site lam β ⟨0, hn⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian
