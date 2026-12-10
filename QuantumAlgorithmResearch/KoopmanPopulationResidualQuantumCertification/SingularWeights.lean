module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MargulisFrequency
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The measured spectral weights come from the single uniform input state.
Their complement is the mean-zero mass in the proved Margulis gap.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device

open scoped BigOperators ComplexConjugate InnerProductSpace
open Real

noncomputable section

/-- Equal amplitudes on the vertices of the original population. -/
def uniform {V : Type*} [Fintype V] : V → ℂ :=
  fun _ => (↑((1 : ℝ)/√(Fintype.card V : ℝ)) : ℂ)

theorem uniform_unit {V : Type*} [Fintype V] [Nonempty V] :
    coeffNorm (uniform : V → ℂ) = 1 := by
  have hm : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  simp only [coeffNorm, uniform, Complex.normSq_ofReal, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← pow_two, div_pow, one_pow, sq_sqrt hm.le]
  exact mul_one_div_cancel hm.ne'

/-- The Born weight of the actual uniform state in this spectral basis. -/
def singularMass {V I : Type*} [Fintype V]
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (i : I) : ℝ :=
  Complex.normSq (basis uniform i)

theorem singularMass_total {V I : Type*} [Fintype V] [Fintype I] [Nonempty V]
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f) :
    ∑ i, singularMass basis i = 1 :=
  (hiso uniform).trans uniform_unit

theorem singularMass_unit {V I : Type*} [Fintype V] [Fintype I] [Nonempty V]
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f)
    (i : I) : 0 ≤ singularMass basis i ∧ singularMass basis i ≤ 1 := by
  refine ⟨Complex.normSq_nonneg _, ?_⟩
  rw [← singularMass_total basis hiso]
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (basis uniform j))
    (Finset.mem_univ i)

/-- Inner product preservation follows from norm preservation on the finite
    spaces. This holds for all pairs of columns, including degeneracies. -/
theorem inner_basis {V I : Type*} [Fintype V] [Fintype I]
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f)
    (f g : V → ℂ) :
    (∑ i, conj (basis f i) * basis g i) = ∑ v, conj (f v) * g v := by
  let B := ((WithLp.linearEquiv 2 ℂ (V → ℂ)).trans basis).trans
    (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm
  have hn (x : EuclideanSpace ℂ V) : ‖B x‖ = ‖x‖ := by
    have h : ‖B x‖^2 = ‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq]
      exact hiso (WithLp.ofLp x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  let F : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ I := ⟨B, hn⟩
  have he := F.inner_map_map (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  rw [PiLp.inner_apply, PiLp.inner_apply] at he
  change (∑ i, basis g i * conj (basis f i)) = ∑ v, g v * conj (f v) at he
  simpa only [mul_comm] using he

/-- Remove the uniform part and keep the exact orthogonal population energy. -/
theorem centered_energy {V : Type*} [Fintype V] [Nonempty V] (f : V → ℂ) :
    coeffNorm (centered f) = coeffNorm f -
      Complex.normSq (∑ v, f v)/(Fintype.card V : ℝ) := by
  let m := mean f
  let d : ℝ := Fintype.card V
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Fintype.card_pos (α := V)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hs : (∑ v, f v) = (d : ℂ)*m := by
    change (∑ v, f v) = (d : ℂ)*((∑ v, f v)/(Fintype.card V : ℂ))
    rw [show (Fintype.card V : ℂ) = (d : ℂ) by simp [d]]
    field_simp
  have hsR : (∑ v, (f v).re) = d*m.re := by
    have h := congrArg (RCLike.reLm (K := ℂ)) hs
    rw [map_sum] at h
    change (∑ v, (f v).re) = ((d : ℂ)*m).re at h
    simpa [Complex.mul_re] using h
  have hsI : (∑ v, (f v).im) = d*m.im := by
    have h := congrArg (RCLike.imLm (K := ℂ)) hs
    rw [map_sum] at h
    change (∑ v, (f v).im) = ((d : ℂ)*m).im at h
    simpa [Complex.mul_im] using h
  have hterm (v : V) :
      Complex.normSq (centered f v) =
      Complex.normSq (f v) + Complex.normSq m -
        2*((f v).re*m.re + (f v).im*m.im) := by
    simp only [centered, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, m]
    ring
  rw [coeffNorm, Finset.sum_congr rfl fun v _ => hterm v]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hsR, hsI, coeffNorm, hs, map_mul, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  change _ = _ - (d*d*(m.re*m.re + m.im*m.im))/d
  field_simp
  ring

/-- The actual Born weight has exactly the complement supplied to the
    Margulis mean-zero bound. -/
theorem singularMass_centered {V I : Type*} [Fintype V] [Nonempty V] [Fintype I] [DecidableEq I]
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f)
    (i : I) :
    1 - singularMass basis i = coeffNorm (centered (basis.symm (coordinate i))) := by
  let f := basis.symm (coordinate i)
  have hf : coeffNorm f = 1 := by
    rw [← hiso]
    simp [f, coeffNorm, coordinate, apply_ite Complex.normSq]
  have ho := inner_basis basis hiso f (uniform : V → ℂ)
  have hx : basis uniform i =
      (↑((1 : ℝ)/√(Fintype.card V : ℝ)) : ℂ) * conj (∑ v, f v) := by
    rw [show basis f = coordinate i by exact basis.apply_symm_apply _] at ho
    change (∑ j, conj (coordinate i j) * basis uniform j) =
      ∑ v, conj (f v) * (↑((1 : ℝ)/√(Fintype.card V : ℝ)) : ℂ) at ho
    rw [mul_comm]
    simpa [coordinate, apply_ite (starRingEnd ℂ), ite_mul, ← Finset.sum_mul, map_sum] using ho
  have hd : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  rw [centered_energy, hf, singularMass, hx, map_mul, Complex.normSq_ofReal,
    Complex.normSq_conj, ← pow_two, div_pow, one_pow, sq_sqrt hd.le, one_div_mul_eq_div]

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
