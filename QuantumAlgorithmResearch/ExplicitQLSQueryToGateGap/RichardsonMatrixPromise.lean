module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.GuardedProcess
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

The guarded iteration uses the actual matrix and its transpose. Its
contraction comes from the two-sided Euclidean norm promise.
-/

@[expose] public section

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.RichardsonMatrixPromise

/-- Interpret the real matrix as its Euclidean continuous linear operator. -/
noncomputable def euclideanOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toFun A

/-- The exact matrix operation on explicit real coordinates. -/
theorem euclideanOp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp (euclideanOp A v) = A.mulVec (WithLp.ofLp v) := rfl

/-- The dual query in the normal equations acts by the actual transpose. -/
theorem euclideanOp_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    euclideanOp A.transpose = (euclideanOp A)† := by
  have he : A.transpose = star A := by
    ext i j
    simp
  rw [he]
  exact map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A

/-- A contraction has a contractive adjoint in the same Euclidean norm. -/
theorem adjoint_contractive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (v : E) :
    ‖(A†) v‖ ≤ ‖v‖ := by
  have hnorm : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one (by simpa only [one_mul] using hA)
  have he : ‖A†‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
  exact ((A†).le_opNorm v).trans (by
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))

/-- The two-sided norm promise gives the sharp `1 - c²` bound for the
normal-equation error operator, using real polarization. -/
theorem normal_contraction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hmin : ∀ x, c * ‖x‖ ≤ ‖A x‖) (v : E) :
    ‖v - (A†) (A v)‖ ≤ (1 - c ^ 2) * ‖v‖ := by
  let S : E →L[ℝ] E := 1 - (A†).comp A
  let k := 1 - c ^ 2
  have hk : 0 ≤ k := by
    dsimp [k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1 + c by linarith)]
  have hform (x y : E) : ⟪S x, y⟫ = ⟪x, y⟫ - ⟪A x, A y⟫ := by
    simp [S, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have hquad (x : E) : 0 ≤ ⟪S x, x⟫ ∧ ⟪S x, x⟫ ≤ k * ‖x‖ ^ 2 := by
    rw [hform, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hA x) 2
    have h₂ := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg x)) (hmin x) 2
    rw [mul_pow] at h₂
    exact ⟨sub_nonneg.mpr h₁, by dsimp [k]; nlinarith only [h₂]⟩
  have hsymmetric (x y : E) : ⟪S x, y⟫ = ⟪S y, x⟫ := by
    rw [hform, hform, real_inner_comm x y, real_inner_comm (A x) (A y)]
  have hnorm : ‖S‖ ≤ k := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le hk
    intro x y hx hy
    change ⟪S x, y⟫ ≤ k
    have hid : 4 * ⟪S x, y⟫ = ⟪S (x + y), x + y⟫ - ⟪S (x - y), x - y⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsymmetric y x]
      ring
    have hsum : ‖x + y‖ ≤ 2 := by
      have := norm_add_le x y
      linarith only [this, hx, hy]
    have hsq : ‖x + y‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have hupper := (hquad (x + y)).2.trans (mul_le_mul_of_nonneg_left hsq hk)
    have hlower := (hquad (x - y)).1
    linarith only [hid, hupper, hlower]
  have h := (S.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
  exact h

/-- The exact matrix and transpose provide all three deterministic
contraction inequalities required by the guarded controller. -/
theorem matrix_guard_contract {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hupper : ∀ v, ‖euclideanOp A v‖ ≤ ‖v‖)
    (hlower : ∀ v, c * ‖v‖ ≤ ‖euclideanOp A v‖) :
    (∀ v, ‖euclideanOp A.transpose v‖ ≤ ‖v‖) ∧
      ∀ v, ‖v - euclideanOp A.transpose (euclideanOp A v)‖ ≤ (1 - c ^ 2) * ‖v‖ := by
  rw [euclideanOp_transpose]
  exact ⟨adjoint_contractive _ hupper, normal_contraction _ c hc hc1 hupper hlower⟩

/-- Every right-hand side has a solution under the positive lower singular-value bound. -/
theorem matrix_solution_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hc : 0 < c) (hlower : ∀ v, c * ‖v‖ ≤ ‖euclideanOp A v‖)
    (rhs : EuclideanSpace ℝ (Fin n)) : ∃ target, euclideanOp A target = rhs := by
  apply LinearMap.surjective_of_injective (f := (euclideanOp A).toLinearMap)
  intro x y he
  have hz : euclideanOp A (x - y) = 0 := by
    rw [map_sub, show euclideanOp A x = euclideanOp A y from he, sub_self]
  have hm := hlower (x - y)
  rw [hz, norm_zero] at hm
  have hv : ‖x - y‖ ≤ 0 := le_of_not_gt fun hv => (not_lt_of_ge hm) (mul_pos hc hv)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))

open scoped Classical in
/-- Guarded Richardson for actual matrices satisfying the singular-value promise.
The radius and relative error budgets are independent of the unknown solution.
The two multiplication decoders use the same sampled history as the guard. -/
theorem matrix_guarded_joint_accuracy {n : ℕ} {Ω : Type} [Fintype Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (rhs rhsApprox target : EuclideanSpace ℝ (Fin n))
    (hsolution : euclideanOp A target = rhs)
    (hupper : ∀ v, ‖euclideanOp A v‖ ≤ ‖v‖)
    (law : ℕ → GuardedProcess.History (EuclideanSpace ℝ (Fin n)) → Ω → ℝ)
    (decode : ℕ → GuardedProcess.History (EuclideanSpace ℝ (Fin n)) →
      Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (rounds : ℕ) {c η R δ ε : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hlower : ∀ v, c * ‖v‖ ≤ ‖euclideanOp A v‖)
    (hη : 0 ≤ η) (hrhs : ‖rhs‖ = 1) (hround : ‖rhsApprox - rhs‖ ≤ η)
    (hprob : δ ≤ 1) (hbudget : (rounds : ℝ) * δ ≤ 1 / 3)
    (hR : 1 + 2 / c + 3 * η / c ^ 2 + 2 * η ≤ R)
    (herr : (1 - c ^ 2) ^ rounds + 3 * η / c ^ 2 ≤ ε)
    (hlaw : ∀ k h o, 0 ≤ law k h o) (hnorm : ∀ k h, ∑ o, law k h o = 1)
    (hgood : ∀ k h, (∀ j < k, GuardedProcess.Accurate
        (euclideanOp A).toLinearMap.toAddMonoidHom
        (euclideanOp A.transpose).toLinearMap.toAddMonoidHom rhsApprox η h j (h j)) →
      1 - δ ≤ ∑ o, if GuardedProcess.Accurate (euclideanOp A).toLinearMap.toAddMonoidHom
        (euclideanOp A.transpose).toLinearMap.toAddMonoidHom rhsApprox η h k (decode k h o)
        then law k h o else 0) :
    let next := fun k h o => Function.update h k (decode k h o)
    let event := fun h => if ∃ result, GuardedProcess.guarded R rhsApprox h rounds = some result ∧
      ‖result - target‖ ≤ ε * ‖target‖ then (1 : ℝ) else 0
    AdaptiveReadout.mass law next event rounds 0 (fun _ => (0, 0)) ∈ Set.Icc (2 / 3 : ℝ) 1 := by
  have hlow : 1 ≤ ‖target‖ := by simpa only [hsolution, hrhs] using hupper target
  have hhigh : ‖target‖ ≤ 1 / c := (le_div_iff₀ hc).2 (by
    rw [mul_comm]
    simpa only [hsolution, hrhs] using hlower target)
  have hR' : 1 + 2 * ‖target‖ + 3 * η / c ^ 2 + 2 * η ≤ R := by
    have h := mul_le_mul_of_nonneg_left hhigh (show (0 : ℝ) ≤ 2 by norm_num)
    rw [mul_one_div] at h
    linarith only [h, hR]
  have herr' : (1 - c ^ 2) ^ rounds * ‖target‖ + 3 * η / c ^ 2 ≤ ε * ‖target‖ := by
    have h := mul_le_mul_of_nonneg_right herr (norm_nonneg target)
    rw [add_mul] at h
    have heta : 0 ≤ 3 * η / c ^ 2 := by positivity
    have hbias := mul_le_mul_of_nonneg_left hlow heta
    rw [mul_one] at hbias
    linarith only [h, hbias]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc1), hc1]
  obtain ⟨hadj, hcontract⟩ := matrix_guard_contract A c hc.le hc1 hupper hlower
  exact GuardedProcess.guarded_joint_accuracy (euclideanOp A).toLinearMap.toAddMonoidHom
    (euclideanOp A.transpose).toLinearMap.toAddMonoidHom rhs rhsApprox target
    hsolution hupper hadj law decode rounds (pow_pos hc 2) hc2 hη hrhs hround hprob hbudget
    hR' hcontract herr' hlaw hnorm hgood

end ExplicitQLS.RichardsonMatrixPromise
