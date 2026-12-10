import QuantumAlgorithmResearch.CouplingWarmStart.OperatorWarm
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-!
# A local-support certificate for coherent hard-core warm references

The Gibbs law is the actual occupation product over legal configurations.
The matrix U is unitary on that full legal space and preserves the bits outside
S on every nonzero matrix entry. This derives the full Loewner certificate;
neither a probability table nor the desired warmness inequality is an input.
Native-word embedding, repeated physical preparation, loading-record discard,
and its complete execution costs remain separate obligations.
-/

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem support_diagonal_certificate {N : ℕ} (π a : Fin N → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hlo : ∀ i, a i ≤ π i) (hhi : ∀ i, π i ≤ K * a i)
    (U : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hcomm : U * stationaryDiagonal a = stationaryDiagonal a * U) :
    ((K : ℂ) • stationaryDiagonal π - U * stationaryDiagonal π * Uᴴ).PosSemidef := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hfix : U * stationaryDiagonal a * Uᴴ = stationaryDiagonal a := by
    rw [hcomm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have h1 : ((K : ℂ) • stationaryDiagonal a - stationaryDiagonal π).PosSemidef := by
    rw [stationaryDiagonal, stationaryDiagonal, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (K : ℂ) * (a i : ℂ) - (π i : ℂ)
    exact_mod_cast sub_nonneg.mpr (hhi i)
  have h2 : ((K : ℂ) • stationaryDiagonal π - (K : ℂ) • stationaryDiagonal a).PosSemidef := by
    rw [stationaryDiagonal, stationaryDiagonal, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (K : ℂ) * (π i : ℂ) - (K : ℂ) * (a i : ℂ)
    exact_mod_cast sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hlo i) hK)
  have hconj := h1.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hfix] at hconj
  convert h2.add hconj using 1
  abel

private def outsideWeight {n : ℕ} (lam : ℝ) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ v ∈ Sᶜ, if x v = true then lam else 1

private theorem local_weight_bounds {n : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    outsideWeight lam S x * min 1 lam ^ S.card ≤ hcRawWeight lam x ∧
      hcRawWeight lam x ≤ outsideWeight lam S x * max 1 lam ^ S.card := by
  have ho : 0 ≤ outsideWeight lam S x := by
    apply Finset.prod_nonneg
    intro v _
    split_ifs <;> positivity
  have hlow : min 1 lam ^ S.card ≤ ∏ v ∈ S, if x v = true then lam else 1 := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro v _; exact le_min zero_le_one hlam.le
    · intro v _
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
  have hhigh : (∏ v ∈ S, if x v = true then lam else 1) ≤ max 1 lam ^ S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro v _; split_ifs <;> positivity
    · intro v _
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
  have hsplit : hcRawWeight lam x = outsideWeight lam S x *
      (∏ v ∈ S, if x v = true then lam else 1) := by
    rw [mul_comm]
    exact (Finset.prod_mul_prod_compl S _).symm
  rw [hsplit]
  exact ⟨mul_le_mul_of_nonneg_left hlow ho, mul_le_mul_of_nonneg_left hhigh ho⟩

private theorem ratio_times_min (lam : ℝ) (hlam : 0 < lam) :
    max lam lam⁻¹ * min 1 lam = max 1 lam := by
  by_cases h : 1 ≤ lam
  · have hi : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    rw [max_eq_left (hi.trans h), min_eq_left h, max_eq_right h, mul_one]
  · have hl : lam ≤ 1 := le_of_not_ge h
    have hi : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hl
    rw [max_eq_right (hl.trans hi), min_eq_right hl, max_eq_left hl,
      inv_mul_cancel₀ (ne_of_gt hlam)]

/-- The same rational parameter used by the paid coherent-input schedule.
It is computable from fugacity numerator/denominator and support size alone. -/
def hcCoherentWarmFactor (u v s : ℕ) : ℚ :=
  max ((u : ℚ) / v) (((u : ℚ) / v)⁻¹) ^ s

theorem hcCoherentWarmFactor_cast (u v s : ℕ) :
    (hcCoherentWarmFactor u v s : ℝ) = max ((u : ℝ) / v) (((u : ℝ) / v)⁻¹) ^ s := by
  simp only [hcCoherentWarmFactor, Rat.cast_pow, Rat.cast_max, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_inv]

/-- Full-matrix warmness of an arbitrary coherent unitary with local support.
The Gibbs partition function is a mathematical normalization, not runtime input.
No final-state warmness certificate is assumed. -/
theorem hcCoherentSupport_operator_warm {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (S : Finset (Fin n)) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hsupport : ∀ i j, U i j ≠ 0 → ∀ v ∉ S, (e i).val v = (e j).val v) :
    (((max lam lam⁻¹ ^ S.card : ℝ) : ℂ) • stationaryDiagonal (hcGibbsCode G e lam) -
      U * stationaryDiagonal (hcGibbsCode G e lam) * Uᴴ).PosSemidef := by
  let a : Fin N → ℝ := fun i =>
    outsideWeight lam S (e i).val * min 1 lam ^ S.card / hcPartition G lam
  have hz : 0 < hcPartition G lam := hcPartition_pos G lam hlam
  have hfactor (i : Fin N) :
      max lam lam⁻¹ ^ S.card * a i =
        outsideWeight lam S (e i).val * max 1 lam ^ S.card / hcPartition G lam := by
    dsimp [a]
    calc
      _ = outsideWeight lam S (e i).val *
          ((max lam lam⁻¹) ^ S.card * (min 1 lam) ^ S.card) / hcPartition G lam := by ring
      _ = _ := by rw [← mul_pow, ratio_times_min lam hlam]
  have hlo : ∀ i, a i ≤ hcGibbsCode G e lam i := by
    intro i
    exact div_le_div_of_nonneg_right (local_weight_bounds lam hlam S (e i).val).1 hz.le
  have hhi : ∀ i, hcGibbsCode G e lam i ≤ max lam lam⁻¹ ^ S.card * a i := by
    intro i
    rw [hfactor]
    exact div_le_div_of_nonneg_right (local_weight_bounds lam hlam S (e i).val).2 hz.le
  have hcomm : U * stationaryDiagonal a = stationaryDiagonal a * U := by
    ext i j
    simp only [stationaryDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : U i j = 0
    · simp [h]
    · have ha : a i = a j := by
        dsimp [a, outsideWeight]
        congr 2
        apply Finset.prod_congr rfl
        intro v hv
        rw [hsupport i j h v (Finset.mem_compl.mp hv)]
      rw [ha]
      ring
  exact support_diagonal_certificate (hcGibbsCode G e lam) a _
    (pow_nonneg (le_max_of_le_left hlam.le) _) hlo hhi U hU hcomm

private theorem support_conjugate_density {N : ℕ} (U A : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hA : IsDensityOperator A) :
    IsDensityOperator (U * A * Uᴴ) := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hA.2]

/-- The local-support certificate consumes the original hard-core coupling.
Its CP and weighted stationarity are derived from the actual graph/Gibbs source;
only the actual survival envelope is supplied at this endpoint. -/
theorem hcCoherentSupport_trace_bound {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (hn : 0 < n) (S : Finset (Fin n)) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hsupport : ∀ i j, U i j ≠ 0 → ∀ v ∉ S, (e i).val v = (e j).val v)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j, survival (hcCoupling G e (hcFugacityProbability lam)) m i j ≤ s) :
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) m
        (U * stationaryDiagonal (hcGibbsCode G e lam) * Uᴴ) -
          qsampleMatrix (hcGibbsCode G e lam)) / 2 ≤
      Real.sqrt ((max lam lam⁻¹) ^ S.card * s) := by
  have hp := (hcFugacityProbability_pos lam hlam).le
  have hp1 := (hcFugacityProbability_lt_one lam hlam).le
  exact operator_warm_coupling_trace_bound (hcGibbsCode G e lam)
    (hcGibbsCode_pos G e lam hlam) (hcGibbsCode_sum G e lam hlam)
    (hcCoupling G e (hcFugacityProbability lam)) (hcCoupling_stochastic G e _ hp hp1 hn)
    (hcQuantumChannel G e lam hlam hn).completelyPositive
    (grandKernel_weighted_diagonal_stationarity _ _ _ (hcMarginal_stationary G e lam hlam hn))
    _ (support_conjugate_density U _ hU
      (stationaryDiagonal_density _ (fun i => (hcGibbsCode_pos G e lam hlam i).le)
        (hcGibbsCode_sum G e lam hlam)))
    _ (pow_nonneg (le_max_of_le_left hlam.le) _)
    (hcCoherentSupport_operator_warm G e lam hlam S U hU hsupport) m s hs hsurvival

/-- A computable rational initial parameter for the same original channel,
with no Gibbs probability or partition sum as input to its computation. -/
theorem hcCoherentRationalSupport_trace_bound {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) (S : Finset (Fin n)) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hsupport : ∀ i j, U i j ≠ 0 → ∀ w ∉ S, (e i).val w = (e j).val w)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j,
      survival (hcCoupling G e (hcFugacityProbability ((u : ℝ) / v))) m i j ≤ s) :
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e ((u : ℝ) / v))
        (hcCoupling G e (hcFugacityProbability ((u : ℝ) / v))) m
        (U * stationaryDiagonal (hcGibbsCode G e ((u : ℝ) / v)) * Uᴴ) -
          qsampleMatrix (hcGibbsCode G e ((u : ℝ) / v))) / 2 ≤
      Real.sqrt ((hcCoherentWarmFactor u v S.card : ℝ) * s) := by
  rw [hcCoherentWarmFactor_cast]
  exact hcCoherentSupport_trace_bound G e _ (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv))
    hn S U hU hsupport m s hs hsurvival

end QuantumAlgorithmResearch.CouplingWarmStart
