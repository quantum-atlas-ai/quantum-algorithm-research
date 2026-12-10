module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Derivatives of purified query slots
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Filter Finset NormedSpace
open scoped BigOperators ContDiff Topology

@[expose] public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A slot has a skew-adjoint generator of norm at most one and a fixed contraction. -/
structure QuerySlot (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  generator : H →L[ℂ] H
  skew : generator ∈ skewAdjoint (H →L[ℂ] H)
  generator_bound : ‖generator‖ ≤ 1
  gate : H →L[ℂ] H
  gate_bound : ‖gate‖ ≤ 1

/-- Apply one rotation slot and then its fixed gate. -/
noncomputable def QuerySlot.operator (slot : QuerySlot H) (θ : ℝ) : H →L[ℂ] H :=
  slot.gate * exp (θ • slot.generator)

/-- Evaluate the purified sequence, with the head of the list applied last. -/
noncomputable def purifiedState (ψ : H) (θ : ℝ) : List (QuerySlot H) → H
  | [] => ψ
  | slot :: slots => slot.operator θ (purifiedState ψ θ slots)

/-- Operator differentiation of an exponential inserts one generator per derivative. -/
private theorem iteratedDeriv_exp_generator (G : H →L[ℂ] H) (n : ℕ) (θ : ℝ) :
    iteratedDeriv n (fun t : ℝ => exp (t • G)) θ = G ^ n * exp (θ • G) := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun t : ℝ => exp (t • G)) =
      (fun t : ℝ => G ^ n * exp (t • G)) from funext ih]
    rw [(HasDerivAt.const_mul (G ^ n) (hasDerivAt_exp_smul_const' G θ)).deriv,
      pow_succ, mul_assoc]

/-- Restricting a continuous linear map to real scalars commutes with differentiation. -/
private theorem iteratedDeriv_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    (n : ℕ) (θ : ℝ) (hf : ContDiffAt ℝ n f θ) :
    iteratedDeriv n (fun t => L (f t)) θ = L (iteratedDeriv n f θ) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun t => L (f t)) = L ∘ f from rfl, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

/-- Query rotations are smooth by the operator exponential series. -/
private theorem generator_smooth (G : H →L[ℂ] H) :
    ContDiff ℝ ⊤ (fun t : ℝ => exp (t • G)) := by
  have he : ContDiff ℝ ⊤ (exp : (H →L[ℂ] H) → (H →L[ℂ] H)) :=
    AnalyticOnNhd.contDiff (fun x _ => exp_analytic (𝕂 := ℝ) x)
  exact he.comp (contDiff_id.smul contDiff_const)

/-- Appending a fixed linear gate preserves smoothness. -/
private theorem slot_smooth (slot : QuerySlot H) : ContDiff ℝ ⊤ slot.operator :=
  contDiff_const.mul (generator_smooth slot.generator)

/-- The real-linear operator curve uses the same action on complex amplitudes. -/
private theorem real_slot_smooth (slot : QuerySlot H) :
    ContDiff ℝ ⊤ (fun t => (slot.operator t).restrictScalars ℝ) :=
  (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).contDiff.comp (slot_smooth slot)

/-- The fixed gate and every derivative of a single query are contractions. -/
private theorem slot_derivative (slot : QuerySlot H) [Nontrivial H] (n : ℕ) (θ : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t => (slot.operator t).restrictScalars ℝ) θ‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  let L := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  change ‖iteratedDeriv n (fun t => L (slot.operator t)) θ‖ ≤ 1
  have he := generator_smooth slot.generator
  have hs := slot_smooth slot
  rw [iteratedDeriv_linear L n θ (hs.of_le (by simp)).contDiffAt]
  change ‖(iteratedDeriv n slot.operator θ).restrictScalars ℝ‖ ≤ 1
  rw [ContinuousLinearMap.norm_restrictScalars]
  unfold QuerySlot.operator
  rw [iteratedDeriv_const_mul _ (he.of_le (by simp)).contDiffAt, iteratedDeriv_exp_generator]
  have hg : θ • slot.generator ∈ skewAdjoint (H →L[ℂ] H) := by
    rw [skewAdjoint.mem_iff]
    simp only [star_smul, star_trivial, skewAdjoint.mem_iff.mp slot.skew, smul_neg]
  let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hu : exp (θ • slot.generator) ∈ unitary (H →L[ℂ] H) :=
    exp_mem_unitary_of_mem_skewAdjoint hg
  rw [← mul_assoc, CStarRing.norm_mul_mem_unitary _ hu]
  exact (norm_mul_le _ _).trans (by
    simpa only [mul_one] using mul_le_mul slot.gate_bound
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) slot.generator_bound))
      (norm_nonneg _) zero_le_one)

/-- The purified state depends smoothly on the angle. -/
theorem purifiedState_smooth (ψ : H) (slots : List (QuerySlot H)) :
    ContDiff ℝ ⊤ (fun t => purifiedState ψ t slots) := by
  induction slots with
  | nil => exact contDiff_const
  | cons slot slots ih =>
    exact (real_slot_smooth slot).clm_apply ih

/-- A sequence of Q purified slots has k-th amplitude derivative bounded by Q to the k. -/
theorem purifiedState_derivative_bound [Nontrivial H] (ψ : H) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot H)) (k : ℕ) (θ : ℝ) :
    ‖iteratedDeriv k (fun t => purifiedState ψ t slots) θ‖ ≤ (slots.length : ℝ) ^ k := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction slots generalizing k with
  | nil =>
    cases k with
    | zero => simpa [purifiedState]
    | succ k => simp [purifiedState, iteratedFDeriv_succ_const]
  | cons slot slots ih =>
    simp only [purifiedState, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hh := norm_iteratedFDeriv_clm_apply (real_slot_smooth slot) (purifiedState_smooth ψ slots) θ
      (show (k : ℕ∞ω) ≤ ⊤ by simp)
    refine hh.trans ?_
    rw [show (slots.length : ℝ) + 1 = 1 + (slots.length : ℝ) by ring, add_pow]
    apply sum_le_sum
    intro j _
    rw [one_pow, one_mul, mul_comm ((slots.length : ℝ) ^ (k - j))]
    calc
      _ ≤ (k.choose j : ℝ) * 1 * (slots.length : ℝ) ^ (k - j) := by
        gcongr
        · exact slot_derivative slot j θ
        · exact ih (k - j)
      _ = _ := by ring

section Density

open Qatlib.Concepts.MixedFidelity.FidelityMetric

variable {I : Type*} [Fintype I]

/-- The density curve of a finite purified state, in the computational basis. -/
noncomputable def stateDensity (φ : ℝ → EuclideanSpace ℂ I) (t : ℝ) : Matrix I I ℂ :=
  Matrix.vecMulVec (φ t) (star (φ t : I → ℂ))

/-- The binomial expansion of the derivative, with conjugation taken on the real axis. -/
theorem stateDensity_derivative (φ : ℝ → EuclideanSpace ℂ I) (hφ : ContDiff ℝ ⊤ φ)
    (k : ℕ) (θ : ℝ) :
    (fun i j => iteratedDeriv k (fun t => stateDensity φ t i j) θ) =
      ∑ l : Fin (k + 1), ((k.choose l : ℝ) : ℂ) •
        Matrix.vecMulVec (fun i => iteratedDeriv (l : ℕ) φ θ i)
          (star (fun i => iteratedDeriv (k - (l : ℕ)) φ θ i)) := by
  ext i j
  let L := (EuclideanSpace.proj i : EuclideanSpace ℂ I →L[ℂ] ℂ).restrictScalars ℝ
  let R := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj j : EuclideanSpace ℂ I →L[ℂ] ℂ).restrictScalars ℝ)
  have hL : ContDiff ℝ ⊤ (fun t => L (φ t)) := L.contDiff.comp hφ
  have hR : ContDiff ℝ ⊤ (fun t => R (φ t)) := R.contDiff.comp hφ
  change iteratedDeriv k (fun t => L (φ t) * R (φ t)) θ = _
  rw [iteratedDeriv_fun_mul (hL.of_le (by simp)).contDiffAt (hR.of_le (by simp)).contDiffAt]
  simp only [Matrix.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ => (k.choose l : ℂ) *
      iteratedDeriv l (fun t => L (φ t)) θ * iteratedDeriv (k - l) (fun t => R (φ t)) θ) (k + 1)]
  apply sum_congr rfl
  intro l hl
  rw [iteratedDeriv_linear L l θ (hφ.of_le (by simp)).contDiffAt,
    iteratedDeriv_linear R (k - l) θ (hφ.of_le (by simp)).contDiffAt]
  simp [L, R, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]

/-- The trace norm of a bipartite outer product is the product of the two amplitude norms. -/
private theorem vecMulVec_traceNorm [DecidableEq I] (u v : EuclideanSpace ℂ I) :
    (Matrix.vecMulVec u (star (v : I → ℂ))).traceNorm = ‖u‖ * ‖v‖ := by
  rw [traceNorm_rankOne_eq]
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [EuclideanSpace.norm_eq u, EuclideanSpace.norm_eq v]

/-- The k-th derivative of the purified density for Q slots has trace norm at most (2Q)^k. -/
theorem purifiedDensity_derivative_bound [DecidableEq I] [Nonempty I]
    (ψ : EuclideanSpace ℂ I) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ I))) (k : ℕ) (θ : ℝ) :
    Matrix.traceNorm (fun i j =>
      iteratedDeriv k (fun t => stateDensity (fun x => purifiedState ψ x slots) t i j) θ) ≤
      (2 * (slots.length : ℝ)) ^ k := by
  let φ (t : ℝ) := purifiedState ψ t slots
  rw [stateDensity_derivative φ (purifiedState_smooth ψ slots) k θ]
  calc
    _ ≤ ∑ l : Fin (k + 1), (k.choose l : ℝ) *
        (Matrix.vecMulVec (fun i => iteratedDeriv (l : ℕ) φ θ i)
          (star (fun i => iteratedDeriv (k - (l : ℕ)) φ θ i))).traceNorm :=
      traceNorm_weighted_sum_le _ (fun _ => by positivity) _
    _ ≤ ∑ l : Fin (k + 1), (k.choose l : ℝ) *
        ((slots.length : ℝ) ^ (l : ℕ) * (slots.length : ℝ) ^ (k - (l : ℕ))) := by
      apply sum_le_sum
      intro l _
      rw [vecMulVec_traceNorm]
      gcongr
      · exact purifiedState_derivative_bound ψ hψ slots l θ
      · exact purifiedState_derivative_bound ψ hψ slots (k - (l : ℕ)) θ
    _ = _ := by
      rw [two_mul, add_pow, ← Fin.sum_univ_eq_sum_range
        (fun l : ℕ => (slots.length : ℝ) ^ l * (slots.length : ℝ) ^ (k - l) * (k.choose l : ℝ))
        (k + 1)]
      apply sum_congr rfl
      intro l hl
      ring

end Density

section Records

variable {Y J : Type*} [Fintype Y] [Fintype J]

/-- Dephase the record and trace the unobserved coordinates. The identity permutation reads
the record mass, and the two-mode swap on the output coordinate reads its coherence. -/
noncomputable def recordCoefficient (σ : Equiv.Perm J)
    (A : Matrix (Y × J) (Y × J) ℂ) (y : Y) : ℝ :=
  ∑ j, (A (y, j) (y, σ j)).re

/-- The sum of absolute dephased rank-one coefficients is bounded by the Euclidean norms. -/
private theorem record_rankOne_bound (σ : Equiv.Perm J) (u v : EuclideanSpace ℂ (Y × J)) :
    (∑ y, |recordCoefficient σ
      (Matrix.vecMulVec (fun p => u p) (star (fun p => v p))) y|) ≤ ‖u‖ * ‖v‖ := by
  let f (p : Y × J) := ‖u p‖
  let g (p : Y × J) := ‖v (p.1, σ p.2)‖
  have hg : (∑ p, g p ^ 2) = ∑ p : Y × J, ‖v p‖ ^ 2 := by
    exact Equiv.sum_comp (Equiv.prodCongr (Equiv.refl Y) σ) (fun p => ‖v p‖ ^ 2)
  calc
    _ ≤ ∑ y : Y, ∑ j : J, f (y, j) * g (y, j) := by
      apply sum_le_sum
      intro y _
      unfold recordCoefficient
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      change |(u (y, j) * (star (v (y, σ j)))).re| ≤ _
      exact (Complex.abs_re_le_norm _).trans (by simp [f, g])
    _ = ∑ p, f p * g p := (Fintype.sum_prod_type (fun p => f p * g p)).symm
    _ ≤ Real.sqrt (∑ p, f p ^ 2) * Real.sqrt (∑ p, g p ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [hg, EuclideanSpace.norm_eq u, EuclideanSpace.norm_eq v]

/-- Summing the absolute record mass or coherence derivatives retains the (2Q)^k bound
after discarding hidden registers. -/
theorem purifiedRecord_coefficient_bound [Nonempty (Y × J)]
    (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (k : ℕ) (θ : ℝ) :
    (∑ y, |recordCoefficient σ (fun i j => iteratedDeriv k
      (fun t => stateDensity (fun x => purifiedState ψ x slots) t i j) θ) y|) ≤
      (2 * (slots.length : ℝ)) ^ k := by
  let φ (t : ℝ) := purifiedState ψ t slots
  rw [stateDensity_derivative φ (purifiedState_smooth ψ slots) k θ]
  let U (l : Fin (k + 1)) := iteratedDeriv (l : ℕ) φ θ
  let V (l : Fin (k + 1)) := iteratedDeriv (k - (l : ℕ)) φ θ
  let A (l : Fin (k + 1)) := Matrix.vecMulVec (fun p => U l p) (star (fun p => V l p))
  let c (l : Fin (k + 1)) : ℝ := k.choose l.val
  have hcoef (y : Y) :
      recordCoefficient σ (∑ l, (c l : ℂ) • A l) y = ∑ l, c l * recordCoefficient σ (A l) y := by
    simp only [recordCoefficient, Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul]
    rw [sum_comm]
    simp only [mul_sum]
  change (∑ y, |recordCoefficient σ (∑ l, (c l : ℂ) • A l) y|) ≤ _
  simp_rw [hcoef]
  calc
    _ ≤ ∑ y : Y, ∑ l, c l * |recordCoefficient σ (A l) y| := by
      apply sum_le_sum
      intro y _
      refine (abs_sum_le_sum_abs (fun l => c l * recordCoefficient σ (A l) y) univ).trans_eq ?_
      apply sum_congr rfl
      intro l _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ c l by positivity)]
    _ = ∑ l, c l * ∑ y, |recordCoefficient σ (A l) y| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ l, c l * ((slots.length : ℝ) ^ (l : ℕ) * (slots.length : ℝ) ^ (k - (l : ℕ))) := by
      apply sum_le_sum
      intro l _
      refine mul_le_mul_of_nonneg_left ((record_rankOne_bound σ (U l) (V l)).trans ?_) (by positivity)
      gcongr
      · exact purifiedState_derivative_bound ψ hψ slots l θ
      · exact purifiedState_derivative_bound ψ hψ slots (k - (l : ℕ)) θ
    _ = _ := by
      rw [two_mul, add_pow, ← Fin.sum_univ_eq_sum_range
        (fun l : ℕ => (slots.length : ℝ) ^ l * (slots.length : ℝ) ^ (k - l) * (k.choose l : ℝ))
        (k + 1)]
      apply sum_congr rfl
      intro l _
      simp only [c]
      ring

/-- A record's coherence or mass is the indicated finite linear readout of the density curve. -/
noncomputable def recordFunction (σ : Equiv.Perm J)
    (φ : ℝ → EuclideanSpace ℂ (Y × J)) (y : Y) (θ : ℝ) : ℝ :=
  recordCoefficient σ (stateDensity φ θ) y

/-- Density entries are analytic as functions of the real query angle. -/
private theorem density_entry_smooth {I : Type*} [Fintype I] {φ : ℝ → EuclideanSpace ℂ I}
    (hφ : ContDiff ℝ ⊤ φ) (i j : I) : ContDiff ℝ ⊤ (fun t => stateDensity φ t i j) := by
  let L := (EuclideanSpace.proj i : EuclideanSpace ℂ I →L[ℂ] ℂ).restrictScalars ℝ
  let R := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj j : EuclideanSpace ℂ I →L[ℂ] ℂ).restrictScalars ℝ)
  exact (L.contDiff.comp hφ).mul (R.contDiff.comp hφ)

/-- A fixed finite record readout preserves smoothness of the query curve. -/
theorem recordFunction_smooth (σ : Equiv.Perm J) {φ : ℝ → EuclideanSpace ℂ (Y × J)}
    (hφ : ContDiff ℝ ⊤ φ) (y : Y) : ContDiff ℝ ⊤ (recordFunction σ φ y) := by
  unfold recordFunction recordCoefficient
  exact ContDiff.sum fun j _ =>
    Complex.reCLM.contDiff.comp (density_entry_smooth hφ (y, j) (y, σ j))

/-- Differentiation commutes with the fixed record projection and the finite partial trace. -/
theorem recordFunction_derivative (σ : Equiv.Perm J) {φ : ℝ → EuclideanSpace ℂ (Y × J)}
    (hφ : ContDiff ℝ ⊤ φ) (y : Y) (k : ℕ) (θ : ℝ) :
    iteratedDeriv k (recordFunction σ φ y) θ =
      recordCoefficient σ (fun i j => iteratedDeriv k (fun t => stateDensity φ t i j) θ) y := by
  unfold recordFunction recordCoefficient
  rw [iteratedDeriv_fun_sum]
  · apply sum_congr rfl
    intro j _
    exact iteratedDeriv_linear Complex.reCLM k θ
      ((density_entry_smooth hφ (y, j) (y, σ j)).of_le (by simp)).contDiffAt
  · intro j _
    exact ((Complex.reCLM.contDiff.comp (density_entry_smooth hφ (y, j) (y, σ j))).of_le
      (by simp)).contDiffAt

/-- The absolute record derivatives after tracing out hidden coordinates sum to at most
(2Q)^k. -/
theorem purifiedRecord_derivative_bound [Nonempty (Y × J)]
    (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (k : ℕ) (θ : ℝ) :
    (∑ y, |iteratedDeriv k (recordFunction σ (fun t => purifiedState ψ t slots) y) θ|) ≤
      (2 * (slots.length : ℝ)) ^ k := by
  simp_rw [recordFunction_derivative σ (purifiedState_smooth ψ slots)]
  exact purifiedRecord_coefficient_bound σ ψ hψ slots k θ

/-- A stopped purified protocol that never reports overflow on an open smooth interval
also has zero overflow probability at the rough endpoint. -/
theorem no_overflow_of_open_interval (ψ : EuclideanSpace ℂ (Y × J))
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (overflow : Y) {h : ℝ}
    (hh : 0 < h)
    (hBudget : ∀ θ ∈ Set.Ioo (-h) h,
      recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) overflow θ = 0) :
    ∀ θ, recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) overflow θ = 0 := by
  let f := recordFunction (Equiv.refl J) (fun t => purifiedState ψ t slots) overflow
  have ha : AnalyticOnNhd ℝ f Set.univ :=
    (recordFunction_smooth _ (purifiedState_smooth ψ slots) overflow).analyticOnNhd
  have hz : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hh) hh] with θ hθ
    exact hBudget θ hθ
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hz)

/-- The same Taylor center bounds the sum of the absolute record remainders at any
point to its right. -/
theorem purifiedRecord_taylor_error [Nonempty (Y × J)]
    (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) (n : ℕ) {a x : ℝ} (hx : a < x) :
    let f := recordFunction σ (fun t => purifiedState ψ t slots)
    (∑ y, |f y x - ∑ k ∈ range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) * iteratedDeriv k (f y) a|) ≤
      (2 * (slots.length : ℝ)) ^ (n + 1) * (x - a) ^ (n + 1) / n.factorial := by
  let f := recordFunction σ (fun t => purifiedState ψ t slots)
  let F (t : ℝ) : PiLp 1 (fun _ : Y => ℝ) := WithLp.toLp 1 (fun y => f y t)
  have hF : ContDiff ℝ ⊤ F := contDiff_piLp' 1 (fun y =>
    recordFunction_smooth σ (purifiedState_smooth ψ slots) y)
  have hCoord (k : ℕ) (t : ℝ) (y : Y) :
      iteratedDeriv k F t y = iteratedDeriv k (f y) t := by
    exact (iteratedDeriv_linear (PiLp.proj 1 (fun _ : Y => ℝ) y) k t
      (hF.of_le (by simp)).contDiffAt).symm
  have hWithin (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a x) :
      iteratedDerivWithin k F (Set.Icc a x) t = iteratedDeriv k F t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
      (hF.of_le (by simp)).contDiffAt ht
  have hb (t : ℝ) (ht : t ∈ Set.Icc a x) :
      ‖iteratedDerivWithin (n + 1) F (Set.Icc a x) t‖ ≤ (2 * (slots.length : ℝ)) ^ (n + 1) := by
    rw [hWithin _ ht, PiLp.norm_eq_of_L1]
    simp_rw [hCoord, Real.norm_eq_abs]
    exact purifiedRecord_derivative_bound σ ψ hψ slots (n + 1) t
  have h := taylor_mean_remainder_bound hx.le (hF.of_le (by simp)).contDiffOn
    (Set.right_mem_Icc.2 hx.le) hb
  rw [taylor_within_apply, PiLp.norm_eq_of_L1] at h
  have hSum (G : ℕ → PiLp 1 (fun _ : Y => ℝ)) (y : Y) :
      (∑ k ∈ range (n + 1), G k) y = ∑ k ∈ range (n + 1), G k y :=
    map_sum (PiLp.proj 1 (fun _ : Y => ℝ) y : PiLp 1 (fun _ : Y => ℝ) →L[ℝ] ℝ)
      G (range (n + 1))
  simp_rw [hWithin _ (Set.left_mem_Icc.2 hx.le), PiLp.sub_apply, hSum,
    PiLp.smul_apply, smul_eq_mul, hCoord, Real.norm_eq_abs] at h
  exact h

/-- Evaluating the zeroth-order remainder bounds the change of all record coefficients
between two angles. -/
theorem purifiedRecord_lipschitz [Nonempty (Y × J)]
    (σ : Equiv.Perm J) (ψ : EuclideanSpace ℂ (Y × J)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Y × J)))) {a x : ℝ} (hax : a ≤ x) :
    let f := recordFunction σ (fun t => purifiedState ψ t slots)
    (∑ y, |f y x - f y a|) ≤ 2 * (slots.length : ℝ) * (x - a) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · simpa [Finset.range_one] using purifiedRecord_taylor_error σ ψ hψ slots 0 hlt

end Records

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
