import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTableDiscrepancy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Actual finite Gaussian projection and normalized directions

The complete fair-bit tape supplies every rational matrix coordinate through
`sampleMidpoint`. Exact rational matrix multiplication uses columns of the
supplied rational factor, in the same convention as `relaxationGramVec`.
On the bin-agreement event a column approximation to the actual positive
square root implies a Euclidean projection error. A lower bound on the ideal
projection then proves that the executed rational fallback test is false and
bounds the actual unit directions and their Bloch inner products.

The column approximation and the ideal projection lower bound are explicit
premises here. Neither a factor algorithm nor a small-ball probability bound
is asserted by this deterministic consumer. Numerical approximations of the
normalized inner products and gate synthesis are separate stages.
-/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection

open GaussianPairModel WholeGraphMatchingEnergy StarBoundsAndGramRounding MatchingRelaxationRounding
open CommonGaussianBitCoupling ActualFairBitCoupling Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling
open RationalGaussianDensity UniformGaussianBins GaussianTableDiscrepancy

/-- Exact rational coordinates read from the existing row-major full tape. -/
def sampleRows (T : ℚ) (N K : ℕ) (hN : 0 < N) (n b : ℕ)
    (bits : Reg (3 * n * b)) : Fin 3 → Fin n → ℚ :=
  fun a k => sampleMidpoint T N K hN b ((flattenBitsEquiv n b).symm bits a k)

/-- Exact rational matrix multiplication, with a column for each vertex. -/
def rationalProjection (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (v : Fin n) : Fin 3 → ℚ :=
  fun a => ∑ k : Fin n, sampleRows T N K hN n b bits a k * Bhat k v

/-- The rational quantity compared by the fallback test. -/
def projectionNormSq (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (v : Fin n) : ℚ :=
  ∑ a : Fin 3, (rationalProjection T N K hN b Bhat bits v a) ^ 2

/-- A single bounded test over the finite vertex set; there is no retry loop. -/
def fallbackNeeded (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (ρ : ℚ) : Bool :=
  decide (∃ v : Fin n, projectionNormSq T N K hN b Bhat bits v < ρ ^ 2 / 4)

noncomputable section

/-- The real Euclidean interpretation of an actual rational factor column. -/
def rationalGramCol {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (v : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => (Bhat k v : ℝ))

/-- The Euclidean interpretation of each rational sampled matrix row. -/
def sampleRowsReal (T : ℚ) (N K : ℕ) (hN : 0 < N) (n b : ℕ)
    (bits : Reg (3 * n * b)) : Fin 3 → EuclideanSpace ℝ (Fin n) :=
  fun a => WithLp.toLp 2 (fun k => (sampleRows T N K hN n b bits a k : ℝ))

/-- Exact real interpretation of the computed rational projection. -/
def projectedVector (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (v : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun a => (rationalProjection T N K hN b Bhat bits v a : ℝ))

/-- The exact unit target described by the finite rational projection. At zero
it uses the same total direction convention as the ideal Gaussian rounding. -/
def projectedBloch (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ)
    {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (v : Fin n) : Fin 3 → ℝ :=
  fun a => direction (projectedVector T N K hN b Bhat bits v) a

/-- The rational computation and the existing real Gram projection agree. -/
theorem projectedVector_eq_gramRowEval
    (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ}
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b)) (v : Fin n) :
    projectedVector T N K hN b Bhat bits v =
      gramRowEval (rationalGramCol Bhat v) (sampleRowsReal T N K hN n b bits) := by
  ext a
  simp [projectedVector, rationalProjection, gramRowEval, rationalGramCol,
    sampleRowsReal, EuclideanSpace.inner_toLp_toLp, dotProduct]

/-- The fallback quantity is exactly the squared Euclidean norm. -/
theorem projectedVector_norm_sq
    (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ}
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b)) (v : Fin n) :
    ‖projectedVector T N K hN b Bhat bits v‖ ^ 2 =
      (projectionNormSq T N K hN b Bhat bits v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [projectedVector, projectionNormSq]

/-- Physical unit length is a conclusion about the exact target, including on
bad samples; approximate inverse square roots are not used in this definition. -/
theorem projectedBloch_unit
    (T : ℚ) (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ}
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b)) (v : Fin n) :
    ∑ a : Fin 3, (projectedBloch T N K hN b Bhat bits v a) ^ 2 = 1 := by
  change ∑ a : Fin 3, (direction (projectedVector T N K hN b Bhat bits v) a) ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, norm_direction, one_pow]

/-- Coordinate bounds are converted to the Euclidean norm, not the Pi norm. -/
theorem norm_le_sqrt_card_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (hc : 0 ≤ c) (hx : ∀ k, |x k| ≤ c) :
    ‖x‖ ≤ Real.sqrt (n : ℝ) * c := by
  have hs : ‖x‖ ^ 2 ≤ (n : ℝ) * c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _k : Fin n, c ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have hh := (sq_le_sq₀ (abs_nonneg (x k)) hc).2 (hx k)
        simpa only [sq_abs] using hh
      _ = _ := by simp
  apply (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) hc)).1
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hs

/-- Deterministic transport of coordinate and column errors. The `h/2` input
is the actual midpoint estimate from the existing finite-tape coupling. -/
theorem projection_error_of_coordinate_bounds {n : ℕ}
    (u uhat : EuclideanSpace ℝ (Fin n))
    (Z Zhat : Fin 3 → EuclideanSpace ℝ (Fin n))
    (T h κ : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hκ : 0 ≤ κ)
    (hu : ‖u‖ = 1) (hκ1 : κ ≤ 1) (hfactor : ‖uhat - u‖ ≤ κ)
    (hZ : ∀ a k, |Z a k| ≤ T)
    (hcoord : ∀ a k, |Zhat a k - Z a k| ≤ h / 2) :
    ‖gramRowEval uhat Zhat - gramRowEval u Z‖ ≤
      Real.sqrt (3 * (n : ℝ)) * (κ * T + h) := by
  have hu2 : ‖uhat‖ ≤ 2 := by
    have ht := norm_add_le (uhat - u) u
    rw [sub_add_cancel, hu] at ht
    linarith
  have hrow (a : Fin 3) : ‖Z a‖ ≤ Real.sqrt (n : ℝ) * T :=
    norm_le_sqrt_card_mul (Z a) T hT (hZ a)
  have hdiff (a : Fin 3) : ‖Zhat a - Z a‖ ≤ Real.sqrt (n : ℝ) * (h / 2) :=
    norm_le_sqrt_card_mul (Zhat a - Z a) (h / 2) (by positivity) (hcoord a)
  have hcomponent (a : Fin 3) :
      |(gramRowEval uhat Zhat - gramRowEval u Z) a| ≤
        Real.sqrt (n : ℝ) * (κ * T + h) := by
    change |⟪uhat, Zhat a⟫ - ⟪u, Z a⟫| ≤ _
    have he : ⟪uhat, Zhat a⟫ - ⟪u, Z a⟫ =
        ⟪uhat - u, Z a⟫ + ⟪uhat, Zhat a - Z a⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [he]
    calc
      _ ≤ |⟪uhat - u, Z a⟫| + |⟪uhat, Zhat a - Z a⟫| := abs_add_le _ _
      _ ≤ ‖uhat - u‖ * ‖Z a‖ + ‖uhat‖ * ‖Zhat a - Z a‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ κ * (Real.sqrt (n : ℝ) * T) + 2 * (Real.sqrt (n : ℝ) * (h / 2)) :=
        add_le_add (mul_le_mul hfactor (hrow a) (norm_nonneg _) hκ)
          (mul_le_mul hu2 (hdiff a) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hc : 0 ≤ Real.sqrt (n : ℝ) * (κ * T + h) := by positivity
  have hn := norm_le_sqrt_card_mul (gramRowEval uhat Zhat - gramRowEval u Z)
    (Real.sqrt (n : ℝ) * (κ * T + h)) hc hcomponent
  simpa only [Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_assoc] using hn

/-- Agreement with a successful table bin bounds the original Gaussian
coordinate as well as the sampled midpoint. -/
theorem goodBins_gaussian_coordinate_bound
    (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N)
    (ω : SampleSpace n b)
    (hω : ω ∈ goodBins n (tableCDF T N K hN) b (uniformBin T N))
    (a : Fin 3) (k : Fin n) : |gaussianMatrix ω a k| ≤ (T : ℝ) := by
  have hagree := goodBins_fullSeed (tableCDF T N K hN) (uniformBin T N) ω hω a k
  let bits := (flattenBitsEquiv n b).symm (fullSeed ω) a k
  cases hj : (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted (tableCDF T N K hN) b bits).1 with
  | none => exact (tableCDF_no_rejection T N K hN b bits hj).elim
  | some j =>
    have hbin : uniformBin T N (gaussianMatrix ω a k) = some j := hagree.trans hj
    have hi := uniformCell_subset hT hN j ((uniformBin_some_iff hT hN _ j).1 hbin)
    exact abs_le.mpr ⟨hi.1, hi.2.le⟩

/-- Actual full-tape projection error, measured against the same positive
square-root columns as the ideal energy consumer. -/
theorem goodBins_projectedVector_error
    (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (hdiag : ∀ v, C v v = 1)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : ∀ v, ‖rationalGramCol Bhat v - relaxationGramVec C v‖ ≤ κ)
    (ω : SampleSpace n b)
    (hω : ω ∈ goodBins n (tableCDF T N K hN) b (uniformBin T N)) (v : Fin n) :
    ‖projectedVector T N K hN b Bhat (fullSeed ω) v -
        gramRowEval (relaxationGramVec C v) (gaussianMatrix ω)‖ ≤
      Real.sqrt (3 * (n : ℝ)) * (κ * (T : ℝ) + uniformWidth T N) := by
  rw [projectedVector_eq_gramRowEval]
  apply projection_error_of_coordinate_bounds
    (relaxationGramVec C v) (rationalGramCol Bhat v)
    (gaussianMatrix ω) (sampleRowsReal T N K hN n b (fullSeed ω))
    (T : ℝ) (uniformWidth T N) κ
    (by exact_mod_cast hT.le) (uniformWidth_pos hT hN).le hκ
    (relaxationGramVec_norm hC hdiag v) hκ1 (hfactor v)
  · exact goodBins_gaussian_coordinate_bound T hT n N K b hN ω hω
  · intro a k
    have he := goodBins_sampleMidpoint_error T hT n N K b hN ω hω a k
    simpa only [sampleRowsReal, sampleRows, PiLp.toLp_apply, abs_sub_comm] using he

/-- Away from zero, the existing total direction is the norm-normalization
used by Frozen's perturbation theorem. -/
theorem direction_eq_normalize (x : E) (hx : x ≠ 0) :
    direction x = NormedSpace.normalize x := by
  simp only [direction, if_neg hx, NormedSpace.normalize]

/-- The Bloch inner product on underlying coordinates is the Euclidean one. -/
theorem blochInner_eq_real_inner (x y : E) :
    blochInner (fun a => x a) (fun a => y a) = ⟪x, y⟫ := by
  unfold blochInner
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.inner_apply, mul_comm]

/-- Two unit direction errors add in the actual edge inner product. -/
theorem direction_inner_error (x y x' y' : E) (ε : ℝ)
    (hx : ‖direction x' - direction x‖ ≤ ε)
    (hy : ‖direction y' - direction y‖ ≤ ε) :
    |⟪direction x', direction y'⟫ - ⟪direction x, direction y⟫| ≤ 2 * ε := by
  have he : ⟪direction x', direction y'⟫ - ⟪direction x, direction y⟫ =
      ⟪direction x' - direction x, direction y'⟫ +
        ⟪direction x, direction y' - direction y⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |⟪direction x' - direction x, direction y'⟫| +
        |⟪direction x, direction y' - direction y⟫| := abs_add_le _ _
    _ ≤ ‖direction x' - direction x‖ * ‖direction y'‖ +
        ‖direction x‖ * ‖direction y' - direction y‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ε + ε := by simpa only [norm_direction, mul_one, one_mul] using add_le_add hx hy
    _ = _ := by ring

/-- R05's explicit parameter inequalities imply the actual projection error;
no projection-error premise is supplied. -/
theorem goodBins_projectedVector_r05_error
    (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N) (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (hdiag : ∀ v, C v v = 1)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (κ β ρ : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hfactor : ∀ v, ‖rationalGramCol Bhat v - relaxationGramVec C v‖ ≤ κ)
    (hκT : κ * (T : ℝ) ≤ β * ρ / (1000 * n))
    (hh : uniformWidth T N ≤ β * ρ / (10000 * n))
    (ω : SampleSpace n b)
    (hω : ω ∈ goodBins n (tableCDF T N K hN) b (uniformBin T N)) (v : Fin n) :
    ‖projectedVector T N K hN b Bhat (fullSeed ω) v -
        gramRowEval (relaxationGramVec C v) (gaussianMatrix ω)‖ ≤ β * ρ / 100 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : Real.sqrt (3 * (n : ℝ)) ≤ 2 * n := by
    have hsq := Real.sq_sqrt (show 0 ≤ 3 * (n : ℝ) by positivity)
    have hs0 := Real.sqrt_nonneg (3 * (n : ℝ))
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hk' := (le_div_iff₀ (show 0 < 1000 * (n : ℝ) by positivity)).1 hκT
  have hh' := (le_div_iff₀ (show 0 < 10000 * (n : ℝ) by positivity)).1 hh
  have hw := (uniformWidth_pos hT hN).le
  calc
    _ ≤ Real.sqrt (3 * (n : ℝ)) * (κ * (T : ℝ) + uniformWidth T N) :=
      goodBins_projectedVector_error T hT n N K b hN C hC hdiag Bhat κ hκ hκ1
        hfactor ω hω v
    _ ≤ (2 * n) * (κ * (T : ℝ) + uniformWidth T N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ β * ρ / 100 := by nlinarith [mul_nonneg hβ hρ]

/-- On the agreement event and outside the ideal small-ball event, the actual
finite projection passes its rational fallback test and supplies close unit
Bloch directions. Both coordinates and the complete seed are the executed ones. -/
theorem goodBins_projected_direction_accuracy
    (T : ℚ) (hT : 0 < T) (n N K b : ℕ) (hN : 0 < N) (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (hdiag : ∀ v, C v v = 1)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (κ β : ℝ) (ρ : ℚ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ)
    (hfactor : ∀ v, ‖rationalGramCol Bhat v - relaxationGramVec C v‖ ≤ κ)
    (hκT : κ * (T : ℝ) ≤ β * (ρ : ℝ) / (1000 * n))
    (hh : uniformWidth T N ≤ β * (ρ : ℝ) / (10000 * n))
    (ω : SampleSpace n b)
    (hω : ω ∈ goodBins n (tableCDF T N K hN) b (uniformBin T N))
    (hlower : ∀ v, (ρ : ℝ) < ‖gramRowEval (relaxationGramVec C v) (gaussianMatrix ω)‖) :
    fallbackNeeded T N K hN b Bhat (fullSeed ω) ρ = false ∧
      (∀ v, ‖direction (projectedVector T N K hN b Bhat (fullSeed ω) v) -
        direction (gramRowEval (relaxationGramVec C v) (gaussianMatrix ω))‖ ≤ β / 50) ∧
      (∀ v, ∑ a : Fin 3, (projectedBloch T N K hN b Bhat (fullSeed ω) v a) ^ 2 = 1) ∧
      (∀ u v,
        |blochInner (projectedBloch T N K hN b Bhat (fullSeed ω) u)
            (projectedBloch T N K hN b Bhat (fullSeed ω) v) -
          blochInner (gramRoundedBloch (relaxationGramVec C) (gaussianMatrix ω) u)
            (gramRoundedBloch (relaxationGramVec C) (gaussianMatrix ω) v)| ≤ β / 25) := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hβρ : β * (ρ : ℝ) ≤ (ρ : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ1 hρR.le
  have herr (v : Fin n) := goodBins_projectedVector_r05_error T hT n N K b hN hn C hC
    hdiag Bhat κ β (ρ : ℝ) hκ hκ1 hβ hρR.le hfactor hκT hh ω hω v
  have hη : β * (ρ : ℝ) / 100 < (ρ : ℝ) := by nlinarith
  have hnorm (v : Fin n) : (ρ : ℝ) / 2 ≤
      ‖projectedVector T N K hN b Bhat (fullSeed ω) v‖ := by
    have hh := norm_sub_norm_le
      (gramRowEval (relaxationGramVec C v) (gaussianMatrix ω))
      (projectedVector T N K hN b Bhat (fullSeed ω) v)
    rw [norm_sub_rev] at hh
    have he := herr v
    have hl := hlower v
    nlinarith
  have hdir (v : Fin n) :
      ‖direction (projectedVector T N K hN b Bhat (fullSeed ω) v) -
        direction (gramRowEval (relaxationGramVec C v) (gaussianMatrix ω))‖ ≤ β / 50 := by
    have hx : gramRowEval (relaxationGramVec C v) (gaussianMatrix ω) ≠ 0 := by
      exact norm_ne_zero_iff.mp (ne_of_gt (hρR.trans (hlower v)))
    have hs := Qatlib.Concepts.BlockEncoding.Postselection.normalize_error_of_gap (herr v)
      (hη.trans (hlower v))
    rw [direction_eq_normalize _ hs.1, direction_eq_normalize _ hx]
    apply hs.2.trans
    apply (div_le_iff₀ (hρR.trans (hlower v))).2
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr (hlower v).le)]
  refine ⟨?_, hdir, projectedBloch_unit T N K hN b Bhat (fullSeed ω), ?_⟩
  · unfold fallbackNeeded
    apply decide_eq_false_iff_not.mpr
    rintro ⟨v, hv⟩
    have hvR : (projectionNormSq T N K hN b Bhat (fullSeed ω) v : ℝ) <
        (ρ : ℝ) ^ 2 / 4 := by exact_mod_cast hv
    rw [← projectedVector_norm_sq] at hvR
    have hs := (sq_le_sq₀ (show (0 : ℝ) ≤ (ρ : ℝ) / 2 by positivity)
      (norm_nonneg (projectedVector T N K hN b Bhat (fullSeed ω) v))).2 (hnorm v)
    nlinarith
  · intro u v
    change |blochInner (fun a => direction (projectedVector T N K hN b Bhat (fullSeed ω) u) a)
        (fun a => direction (projectedVector T N K hN b Bhat (fullSeed ω) v) a) -
      blochInner (fun a => direction (gramRowEval (relaxationGramVec C u) (gaussianMatrix ω)) a)
        (fun a => direction (gramRowEval (relaxationGramVec C v) (gaussianMatrix ω)) a)| ≤ _
    rw [blochInner_eq_real_inner, blochInner_eq_real_inner]
    convert direction_inner_error
      (gramRowEval (relaxationGramVec C u) (gaussianMatrix ω))
      (gramRowEval (relaxationGramVec C v) (gaussianMatrix ω))
      (projectedVector T N K hN b Bhat (fullSeed ω) u)
      (projectedVector T N K hN b Bhat (fullSeed ω) v) (β / 50) (hdir u) (hdir v) using 1
    ring

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection
