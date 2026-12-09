module

public import QuantumAlgorithmResearch.QlsParallelDepth.NativePlan

/-!

The ticket arithmetic and cutoff are fixed before receiving any
sparse table. Both coarse attempts and refinement use the guarded
native success block.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativeRefinement

open NativePlan SparsePointWalk

/-- Gap of the masked sparse encoding, computed from a rational
lower bound on the original least singular value. -/
def gap (slots : ℕ) (γ : ℚ) : ℚ := γ / (4 * (2 : ℚ) ^ slots)

theorem gap_eq (slots : ℕ) (γ : ℚ) :
    (gap slots γ : ℝ) = MaskedFrame.scale slots * (γ : ℝ) := by
  unfold gap MaskedFrame.scale
  push_cast
  rw [div_eq_mul_inv, mul_comm]

private theorem gap_bounds (slots : ℕ) (γ : ℚ) (hg : 0 < γ) (hg1 : γ ≤ 1) :
    0 < gap slots γ ∧ gap slots γ ≤ 1 := by
  have hp : (1 : ℚ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
  exact ⟨div_pos hg (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩

/-- The uniform filter constructs counts, threshold guards and the
signed walk schedule from the public parameters. -/
noncomputable def block {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (γ : ℚ) (J precision : ℕ) : Matrix (BitVec aw) (BitVec aw) ℂ :=
  let g := gap slots γ
  let u := rate g J
  let s := stages u J precision
  NativeSparse.block D b g s (2 * s) u J (bits u J precision)

/-- The exact loss certificate is applied to the same compressed
guarded block that will be used in circuit postselection. -/
theorem block_bound {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (h0 : ∀ c, D.threshold 0 c = 0)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hherm : (decodedMatrix D)ᴴ = decodedMatrix D) (γ : ℚ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (J precision : ℕ) :
    let h := MaskedFrame.scale slots * (γ : ℝ) / (2 * Real.pi)
    let u := rate (gap slots γ) J
    let C := block D b γ J precision
    ‖C‖ ≤ 1 ∧ ‖C - SparseRefinement.idealBlock D b h u J‖ ≤
      2 * ((2 : ℝ) ^ precision)⁻¹ := by
  let g := gap slots γ
  let u := rate g J
  let s := stages u J precision
  let m := SparseRefinement.registerBits aw slots ticks
  obtain ⟨hg, hg1⟩ := gap_bounds slots γ hγ0 hγ1
  obtain ⟨hu, _⟩ := rate_support g hg J
  have hh1 : (g : ℝ) / (2 * Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : (g : ℝ) ≤ 1 := by exact_mod_cast hg1
    linarith [Real.two_le_pi]
  obtain ⟨ht, hLoss⟩ := certified g hg.le hg1 u m J precision hu
  obtain ⟨hC, hErr⟩ := NativeSparse.block_bound D b he h0 hcover hherm g hg
    s (2 * s) u J (bits u J precision) hu hh1 ht
  dsimp only
  rw [← gap_eq]
  refine ⟨hC, hErr.trans ?_⟩
  exact (add_le_add (CoarseTicket.rounding_bound u J precision) hLoss).trans_eq (by ring)

/-- The genuinely rounded and arithmetic-certified coarse success
vector seeds the batched refinement. -/
noncomputable def coarse {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (γ : ℚ) (J precision width budget : ℕ) : Matrix (BitVec aw) (BitVec aw) ℂ :=
  CoarseBatch.output width budget ((block D b γ J precision).toEuclideanLin (SparseCoarse.seed D b))
    (WithLp.toLp 2 (Pi.single b 1))

/-- A single native schedule serves every matrix with the public gap
promise. The returned state is calculated from the arithmetic-compiled
guarded block, with no free matrix approximation hypothesis. -/
theorem uniform_native {aw slots ticks vw : ℕ}
    (γ : ℚ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (precision J₀ coarseBits width budget : ℕ)
    (hB : 0 < budget)
    (hCoarse : (1 / 4 : ℝ) ^ J₀ + 2 * ((2 : ℝ) ^ coarseBits)⁻¹ ≤
      MaskedFrame.scale slots * (γ : ℝ) / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * (γ : ℝ) / 2) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), (γ : ℝ) * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      let ρ := coarse D b γ J₀ coarseBits width budget
      let C := block D b γ (precision + 4) (precision + 9)
      let p := Postselection.successMass C ρ
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ (1 / 2 : ℝ) ^ precision := by
  intro D b A he h0 hcover hherm hupper hlower hA
  let g := gap slots γ
  let h := MaskedFrame.scale slots * (γ : ℝ) / (2 * Real.pi)
  let J := precision + 4
  let u := rate g J
  let u₀ := rate g J₀
  let C₀ := block D b γ J₀ coarseBits
  let C := block D b γ J (precision + 9)
  let ρ := coarse D b γ J₀ coarseBits width budget
  let T := (PeriodicFilter.filter h u J 0 : ℂ) • Postselection.solutionProjector (WindowOnWalk.solution A b)
  let P := SparseRefinement.idealBlock D b h u J
  let ε := (1 / 2 : ℝ) ^ precision
  have hγ0' : 0 < (γ : ℝ) := by exact_mod_cast hγ0
  have hγ1' : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ1
  have hg := (gap_bounds slots γ hγ0 hγ1).1
  obtain ⟨hu, hr⟩ := rate_support g hg J
  obtain ⟨hu₀, hr₀⟩ := rate_support g hg J₀
  have heq : (g : ℝ) / (2 * Real.pi) = h := by unfold g h; rw [gap_eq]
  rw [heq] at hr hr₀
  obtain ⟨hNorm₀, hErr₀⟩ := block_bound D b he h0 hcover hherm γ hγ0 hγ1 J₀ coarseBits
  have hρ := SparseCoarse.uniform_coarse_block_at_rate (γ : ℝ) hγ0' hγ1' u₀ J₀ budget
    hu₀ hr₀ hB _ hCoarse hBudget D b A C₀ he h0 hcover hherm hupper hlower hA hNorm₀ hErr₀
  have hρ' : ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤
      Postselection.solutionOverlap ρ (WindowOnWalk.solution A b) := by
    unfold ρ coarse
    rwa [CoarseBatch.output_eq]
  obtain ⟨hmass, _, hT, hP⟩ := SparseRefinement.uniform_ideal_at_rate (γ : ℝ) hγ0' hγ1'
    u J hu hr D b A he h0 hcover hherm hupper hlower hA
  obtain ⟨hC, hErr⟩ := block_bound D b he h0 hcover hherm γ hγ0 hγ1 J (precision + 9)
  have hEta : 2 * ((2 : ℝ) ^ (precision + 9))⁻¹ = ε / 256 := by
    unfold ε
    rw [pow_add, mul_inv, ← inv_pow]
    norm_num [div_eq_mul_inv]
    ring
  have ht := FilterParameters.dyadic_truncation_budget precision (le_refl ε) hEta.le
  have htotal : ‖C - T‖ ≤ ε / 128 := by
    rw [← sub_add_sub_cancel C P]
    exact (norm_add_le _ _).trans ((add_le_add hErr hP).trans ht)
  exact Postselection.rankOne_filter_postselection C ρ (WindowOnWalk.solution A b)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hC hT hρ'.1 hρ'.2.1
    (WindowOnWalk.solution_norm A b) htotal hmass hρ'.2.2

end QuantumAlgorithmResearch.QlsParallelDepth.NativeRefinement
