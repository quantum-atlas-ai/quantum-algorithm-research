module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.RealExpPolyZeros
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! Injectivity of an exponential-polynomial observation fails at only finitely
many real parameters if it holds at zero.  The codomain may be rectangular. -/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators

private theorem expPoly_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ)
    (h : ∀ i j, (fun t => A t i j) ∈ realExpPolyAlg) :
    (fun t => (A t).det) ∈ realExpPolyAlg := by
  let C : Matrix ι ι realExpPolyAlg := fun i j => ⟨_, h i j⟩
  have he (t : ℝ) : (↑C.det : ℝ → ℂ) t = (A t).det := by
    let φ := (Pi.evalRingHom (fun _ : ℝ => ℂ) t).comp realExpPolyAlg.val.toRingHom
    exact φ.map_det C
  rw [← funext he]
  exact C.det.property

variable {E F ι : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
  [Module ℂ F] [Fintype ι]

noncomputable def expLinearObservation (pin : E →ₗ[ℂ] F) (A : ι → E →ₗ[ℂ] F)
    (b : ι → ℝ) (t : ℝ) : E →ₗ[ℂ] F :=
  pin + ∑ j, (Real.exp (b j*t) : ℂ) • A j

theorem finite_bad_expLinearObservation [FiniteDimensional ℂ E]
    (pin : E →ₗ[ℂ] F) (A : ι → E →ₗ[ℂ] F) (b : ι → ℝ)
    (hinj : Function.Injective (expLinearObservation pin A b 0)) :
    {t : ℝ | ¬ Function.Injective (expLinearObservation pin A b t)}.Finite := by
  classical
  let T := expLinearObservation pin A b
  obtain ⟨B, hB⟩ := (T 0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let e := Module.finBasis ℂ E
  let m := fun t => LinearMap.toMatrix e e (B.comp (T t))
  have hc (c : ℂ) : (fun _ : ℝ => c) ∈ realExpPolyAlg := realExpPolyAlg.algebraMap_mem c
  have hm (i j) : (fun t => m t i j) ∈ realExpPolyAlg := by
    let l : F →ₗ[ℂ] ℂ := (e.coord i).comp B
    let d := fun k => l ((A k) (e j))
    let c := l (pin (e j))
    let g := fun k (t : ℝ) => (Real.exp (b k*t) : ℂ) * d k
    have hg (k) : g k ∈ realExpPolyAlg :=
      realExpPolyAlg.mul_mem (realExpPolyAlg_exp (b k)) (hc (d k))
    have he : (fun t => m t i j) = (fun _ : ℝ => c) + ∑ k, g k := by
      funext t
      simp only [m, LinearMap.toMatrix_apply, LinearMap.comp_apply]
      change l ((expLinearObservation pin A b t) (e j)) = _
      simp [expLinearObservation, LinearMap.sum_apply, Finset.sum_apply, c, d, g]
    rw [he]
    exact realExpPolyAlg.add_mem (hc c) (realExpPolyAlg.sum_mem fun k _ => hg k)
  have hz : (m 0).det = 1 := by
    simp [m, hB]
  apply (realExpPolyAlg_finite_zeros (expPoly_det m hm) hz).subset
  intro t ht
  change (m t).det = 0
  rw [LinearMap.det_toMatrix, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  apply ht
  intro x y hxy
  exact (LinearMap.ker_eq_bot.mp hk) (congrArg B hxy)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
