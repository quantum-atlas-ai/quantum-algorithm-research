import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralTranslation
import Mathlib.Data.Finset.Max
/-! # Fixed-diagonal rigidity for the original general lift -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false
open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The maximum principle uses actual positive-transition reachability. -/
theorem kernel_harmonic_constant (S : CouplingSource Ω) (hi : Irreducible S)
    (f : Ω → ℝ) (hf : ∀ x, ∑ a, S.kernel a x * f a = f x) (x y : Ω) :
    f x = f y := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f ⟨x, Finset.mem_univ x⟩
  have step (u v : Ω) (hu : f u = f m) (huv : 0 < S.kernel v u) : f v = f m := by
    have hz : ∑ a, S.kernel a u * (f m - f a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.stochastic,
        one_mul, hf, hu, sub_self]
    have term : S.kernel v u * (f m - f v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => mul_nonneg (kernel_nonneg S a u) (sub_nonneg.mpr
          (hm a (Finset.mem_univ a))))).mp hz v (Finset.mem_univ v)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left (ne_of_gt huv))).symm
  have all (u : Ω) : f u = f m := by
    have path := hi m u
    induction path with
    | refl => rfl
    | @tail u v _ huv ih => exact step u v ih huv
  exact (all x).trans (all y).symm

theorem kernel_complex_harmonic_constant (S : CouplingSource Ω) (hi : Irreducible S)
    (f : Ω → ℂ) (hf : ∀ x, ∑ a, (S.kernel a x : ℂ) * f a = f x) (x y : Ω) :
    f x = f y := by
  apply Complex.ext
  · exact kernel_harmonic_constant S hi (fun a => (f a).re)
      (fun u => by simpa using congrArg Complex.re (hf u)) x y
  · exact kernel_harmonic_constant S hi (fun a => (f a).im)
      (fun u => by simpa using congrArg Complex.im (hf u)) x y

/-- Every fixed complex matrix has diagonal π times its trace, without CP. -/
theorem weightedLift_fixed_diagonal {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (A : Matrix Ω Ω ℂ) (hA : weightedLift S π A = A) (x : Ω) :
    A x x = (π.prob x : ℂ) * Matrix.trace A := by
  let f : Ω → ℂ := fun a => A a a / (π.prob a : ℂ)
  have hp (a : Ω) : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
  have harmonic (u : Ω) : ∑ a, (S.kernel a u : ℂ) * f a = f u := by
    have hu := congrFun (congrFun hA u) u
    rw [weightedLift_diagonal] at hu
    apply (mul_left_cancel₀ (hp u))
    calc
      (π.prob u : ℂ) * (∑ a, (S.kernel a u : ℂ) * f a) =
          ∑ a, (π.prob u : ℂ) / (π.prob a : ℂ) * (S.kernel a u : ℂ) * A a a := by
        simp only [Finset.mul_sum, f]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = A u u := hu
      _ = (π.prob u : ℂ) * f u := by dsimp [f]; field_simp [hp]
  have constant (a : Ω) : f a = f x := kernel_complex_harmonic_constant S hi f harmonic a x
  have diag (a : Ω) : A a a = (π.prob a : ℂ) * f x := by
    rw [← constant a]
    dsimp [f]
    field_simp [hp]
  have tr : Matrix.trace A = f x := by
    simp only [Matrix.trace, Matrix.diag_apply, diag, ← Finset.sum_mul,
      ← Complex.ofReal_sum, π.normalized, Complex.ofReal_one, one_mul]
  rw [diag, tr]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
