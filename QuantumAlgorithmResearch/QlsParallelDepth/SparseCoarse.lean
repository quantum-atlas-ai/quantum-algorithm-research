module

public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseDensity
public import QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement

/-!

The original matrix prep supplies the coarse trial input; the same
masked walk supplies its coarse filter. The output density is the
conditional trial state mixed with the finite-batch fallback.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical InnerProductSpace ComplexOrder
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SparseCoarse

open SparsePointWalk WindowOnWalk

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem apply_norm (M : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) M).le_opNorm v

private theorem projector_action (x z : EuclideanSpace ℂ I) :
    (Postselection.solutionProjector x.ofLp).toEuclideanLin z = ⟪x, z⟫_ℂ • x := by
  apply WithLp.ofLp_injective
  change Postselection.solutionProjector x.ofLp *ᵥ z.ofLp = (⟪x, z⟫_ℂ • x).ofLp
  rw [Postselection.solutionProjector, Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm z.ofLp (star x.ofLp)]
  exact op_smul_eq_smul (star x.ofLp ⬝ᵥ z.ofLp) x.ofLp

/-- The seed of a coarse trial is the success vector of the original
normalized sparse block applied to the known right-hand basis state. -/
noncomputable def seed {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) :
    EuclideanSpace ℂ (BitVec aw) :=
  (MaskedFrame.scale slots : ℂ) • (decodedMatrix D).toEuclideanLin (WithLp.toLp 2 (Pi.single b 1))

/-- One coarse trial applies the same scheduled ideal filter at its
coarse truncation depth to the success vector from sparse preparation. -/
noncomputable def trial {aw slots ticks vw : ℕ} (γ : ℝ) (J : ℕ)
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) :
    EuclideanSpace ℂ (BitVec aw) :=
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  let u := FilterParameters.rate h J
  (SparseRefinement.idealBlock D b h u J).toEuclideanLin (seed D b)

/-- A perturbed scheduled block produces a valid coarse density when
its actual successful vector retains the error budget. -/
theorem uniform_coarse_block_at_rate {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u J budget : ℕ) (hu : 0 < u)
    (hr : PeriodicFilter.radius u J ≤ MaskedFrame.scale slots * γ / (2 * Real.pi) / 2) (hB : 0 < budget)
    (rounding : ℝ) (hJ : (1 / 4 : ℝ) ^ J + rounding ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)) (C : Matrix (BitVec aw) (BitVec aw) ℂ),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      ‖C‖ ≤ 1 →
      ‖C - SparseRefinement.idealBlock D b (MaskedFrame.scale slots * γ / (2 * Real.pi))
          u J‖ ≤ rounding →
      let ρ := CoarseDensity.output budget (C.toEuclideanLin (seed D b)) (WithLp.toLp 2 (Pi.single b 1))
      ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤ Postselection.solutionOverlap ρ (solution A b) := by
  intro D b A C he h0 hcover hherm hupper hlower hA hC hround
  let α := MaskedFrame.scale slots
  let h := α * γ / (2 * Real.pi)
  let mass := PeriodicFilter.filter h u J 0
  let x : EuclideanSpace ℂ (BitVec aw) := WithLp.toLp 2 (solution A b)
  let rhs : EuclideanSpace ℂ (BitVec aw) := WithLp.toLp 2 (Pi.single b 1)
  let z := seed D b
  let ν := (Real.sqrt (∑ i, ‖A.symm (Pi.single b 1) i‖ ^ 2))⁻¹
  let M := decodedMatrix D
  let P := SparseRefinement.idealBlock D b h u J
  let ideal := (mass : ℂ) • Postselection.solutionProjector x.ofLp
  let a := mass * (α * ν)
  have hα : 0 < α := by unfold α MaskedFrame.scale; positivity
  have hα' : α ≤ 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
    change (4 * (2 : ℝ) ^ slots)⁻¹ ≤ 1
    exact (inv_le_one₀ (by positivity)).2 (by linarith)
  have hx : ‖x‖ = 1 := by
    have hn : ‖x‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq x).trans (solution_norm A b)
    nlinarith [norm_nonneg x]
  have hb : ‖rhs‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖(Pi.single b (1 : ℂ) : BitVec aw → ℂ) i‖ ^ 2) = 1
    rw [Fintype.sum_eq_single b]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi]
  have hν : 0 ≤ ν := by unfold ν; positivity
  have hMx : M.toEuclideanLin x = (ν : ℂ) • rhs := by
    apply WithLp.ofLp_injective
    change M *ᵥ solution A b = (ν : ℂ) • Pi.single b 1
    rw [hA]
    change A ((ν : ℂ) • A.symm (Pi.single b 1)) = (ν : ℂ) • Pi.single b 1
    rw [map_smul, LinearEquiv.apply_symm_apply]
  have hνγ : γ ≤ ν := by
    have he := hlower x
    rwa [hx, mul_one, show (decodedMatrix D).toEuclideanLin x = (ν : ℂ) • rhs from hMx,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν, hb, mul_one] at he
  have hsym : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hherm
  have hinner : ⟪x, z⟫_ℂ = ((α * ν : ℝ) : ℂ) := by
    have hbb : ⟪rhs, rhs⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; norm_num
    change ⟪x, (α : ℂ) • M.toEuclideanLin rhs⟫_ℂ = _
    rw [inner_smul_right, CoarseTrials.seed_overlap M.toEuclideanLin hsym x rhs ν hbb hMx,
      Complex.ofReal_mul]
  have hz : ‖z‖ ≤ 1 := by
    change ‖(α : ℂ) • M.toEuclideanLin rhs‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    have hM : ‖M.toEuclideanLin rhs‖ ≤ 1 :=
      (apply_norm M rhs).trans (by rw [hb, mul_one]; exact hupper)
    exact (mul_le_mul_of_nonneg_left hM hα.le).trans (by simpa using hα')
  obtain ⟨hmass, _, _, hApprox⟩ :=
    SparseRefinement.uniform_ideal_at_rate γ hγ0 hγ1 u J hu hr D b A he h0 hcover hherm hupper hlower hA
  have hAz : ideal.toEuclideanLin z = (a : ℂ) • x := by
    unfold ideal
    rw [map_smul, LinearMap.smul_apply, projector_action, hinner, smul_smul, ← Complex.ofReal_mul]
  have hAmplitude : α * γ / 2 ≤ a := by
    have hαν := mul_le_mul_of_nonneg_left hνγ hα.le
    have hmul := mul_le_mul hmass hαν (mul_nonneg hα.le hγ0.le) (by linarith : 0 ≤ mass)
    linarith
  have hNorm : ‖C.toEuclideanLin z‖ ≤ 1 := by
    exact (apply_norm C z).trans (by
      have hh := mul_le_mul_of_nonneg_left hz (norm_nonneg C)
      linarith)
  have hError : ‖C.toEuclideanLin z - (a : ℂ) • x‖ ≤ a / 16 := by
    rw [← hAz, ← LinearMap.sub_apply, ← map_sub]
    calc
      _ ≤ ‖C - ideal‖ * ‖z‖ := apply_norm _ _
      _ ≤ ‖C - ideal‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ = ‖(C - P) + (P - ideal)‖ := by congr 1; abel
      _ ≤ ‖C - P‖ + ‖P - ideal‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) ^ J + rounding := (add_le_add hround hApprox).trans_eq (add_comm _ _)
      _ ≤ _ := hJ.trans (by linarith)
  exact CoarseDensity.output_contract budget hB x (C.toEuclideanLin z) rhs a hx hNorm hb
    (hBudget.trans hAmplitude) hError

/-- A perturbed scheduled block produces a valid coarse density when
its actual successful vector retains the error budget. -/
theorem uniform_coarse_block {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (J budget : ℕ) (hB : 0 < budget)
    (rounding : ℝ) (hJ : (1 / 4 : ℝ) ^ J + rounding ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)) (C : Matrix (BitVec aw) (BitVec aw) ℂ),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      ‖C‖ ≤ 1 →
      ‖C - SparseRefinement.idealBlock D b (MaskedFrame.scale slots * γ / (2 * Real.pi))
          (FilterParameters.rate (MaskedFrame.scale slots * γ / (2 * Real.pi)) J) J‖ ≤ rounding →
      let ρ := CoarseDensity.output budget (C.toEuclideanLin (seed D b)) (WithLp.toLp 2 (Pi.single b 1))
      ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤ Postselection.solutionOverlap ρ (solution A b) := by
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  have hh : 0 < h := by unfold h MaskedFrame.scale; positivity
  obtain ⟨hu, hr⟩ := FilterParameters.rate_support h hh J
  exact uniform_coarse_block_at_rate γ hγ0 hγ1 (FilterParameters.rate h J) J budget hu hr hB
    rounding hJ hBudget

/-- For the ideal scheduled coarse trial the density matrix is fixed
by the original point data and has sufficient overlap for refinement.
The batch and truncation depend only on the public original gap. -/
theorem uniform_coarse_state {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (J budget : ℕ) (hB : 0 < budget)
    (hJ : (1 / 4 : ℝ) ^ J ≤ MaskedFrame.scale slots * γ / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * γ / 2) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      let ρ := CoarseDensity.output budget (trial γ J D b) (WithLp.toLp 2 (Pi.single b 1))
      ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤ Postselection.solutionOverlap ρ (solution A b) := by
  intro D b A he h0 hcover hherm hupper hlower hA
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  let u := FilterParameters.rate h J
  let C := SparseRefinement.idealBlock D b h u J
  have hC := (SparseRefinement.uniform_ideal γ hγ0 hγ1 J D b A he h0 hcover hherm hupper hlower hA).2.1
  exact uniform_coarse_block γ hγ0 hγ1 J budget hB 0 (by simpa using hJ)
    hBudget D b A C he h0 hcover hherm hupper hlower hA hC (by simp [C, u, h])

end QuantumAlgorithmResearch.QlsParallelDepth.SparseCoarse
