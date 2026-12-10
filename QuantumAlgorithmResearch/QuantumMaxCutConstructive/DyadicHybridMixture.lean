import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteBinaryCoin
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-!
# Actual fair-bit outer hybrid mixture

The fixed rational CDF has masses 22/25 and 3/25. The existing counted
decoder reads the auxiliary Boolean tape without rejection. Its actual
fibers determine the conditional density, including the zero-bit case.
The inherited cost counts fair bits, and the scan counts comparisons;
neither is asserted to be the full Turing bit cost.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicHybridMixture

open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling FiniteSamplingEnergy

/-- The three actual cumulative endpoints of the outer branch sampler. -/
def hybridCDF : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2 where
  value j := if j.val = 0 then 0 else if j.val = 1 then 22 / 25 else 1
  monotone_value := by
    intro i j hij
    change i.val ≤ j.val at hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  first := by decide
  last := by decide

/-- The branch and comparison count are read from the actual decoder. -/
def mixCounted (a : ℕ) (bits : Reg a) : Bool × ℕ :=
  (decide ((Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted hybridCDF a bits).1 = some 0),
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted hybridCDF a bits).2)

theorem mixCounted_no_rejection (a : ℕ) (bits : Reg a) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted hybridCDF a bits).1 ≠ none :=
  Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_no_rejection hybridCDF a bits

theorem mixCounted_comparisons (a : ℕ) (bits : Reg a) : (mixCounted a bits).2 ≤ 2 :=
  (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_comparisons hybridCDF a bits).1

/-- The actual program retains the inherited fair-bit charge and scan count. -/
noncomputable def mixProgram (a : ℕ) : CostedLaw (Bool × ℕ) :=
  (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram hybridCDF a).map (fun z => ((decide (z.1.1 = some 0), z.1.2), z.2))

theorem mixProgram_paths (a : ℕ) (z : (Bool × ℕ) × ℕ)
    (hz : z ∈ (mixProgram a).support) : z.1.2 ≤ 2 ∧ z.2 = a := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram_paths hybridCDF a y hy
  exact ⟨h.2.1, h.2.2⟩

theorem hybridCDF_cumulative_one : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative hybridCDF 1 = 22 / 25 := by
  norm_num [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative, hybridCDF]

/-- The executed true fiber has the actual first-bucket cardinality. -/
theorem mixCounted_true_card (a : ℕ) :
    (Finset.univ.filter (fun bits : Reg a => (mixCounted a bits).1 = true)).card =
      Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff hybridCDF a 1 := by
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_fiber hybridCDF a (0 : Fin 2)
  simpa only [mixCounted, decide_eq_true_eq, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.bucketWeight, Fin.val_zero,
    zero_add, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff_zero, Nat.sub_zero] using h

/-- The exact rational frequency of the executed UPM branch. -/
def upmMass (a : ℕ) : ℚ := (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff hybridCDF a 1 : ℚ) / (2 : ℚ) ^ a

/-- A one-sided floor, with the original dyadic width, controls the mass. -/
theorem upmMass_bounds (a : ℕ) :
    0 ≤ upmMass a ∧ upmMass a ≤ 22 / 25 ∧
      (22 / 25 : ℚ) - upmMass a ≤ 1 / (2 : ℚ) ^ a := by
  have hD : (0 : ℚ) < 2 ^ a := by positivity
  have hlo := Nat.floor_le (show (0 : ℚ) ≤ (2 : ℚ) ^ a * (22 / 25) by positivity)
  have hhi := Nat.lt_floor_add_one ((2 : ℚ) ^ a * (22 / 25))
  have he : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff hybridCDF a 1 = ⌊(2 : ℚ) ^ a * (22 / 25)⌋₊ := by
    rw [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff, hybridCDF_cumulative_one]
  refine ⟨by unfold upmMass; positivity, ?_, ?_⟩
  · unfold upmMass
    apply (div_le_iff₀ hD).mpr
    rw [he]
    nlinarith
  · unfold upmMass
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne', he]
    linarith

/-- One branch density for the actual complete auxiliary tape. -/
def branchDensity {I : Type*} (a : ℕ) (upm sing : Matrix I I ℂ) (bits : Reg a) : Matrix I I ℂ :=
  if (mixCounted a bits).1 then upm else sing

noncomputable section

/-- The conditional density is determined by counts of actual Boolean
fibers, rather than by assuming a Bernoulli law. -/
theorem fairBitAverageDensity_branch_eq {I : Type*} (a : ℕ) (upm sing : Matrix I I ℂ) :
    fairBitAverageDensity a (branchDensity a upm sing) =
      (upmMass a : ℝ) • upm + (1 - (upmMass a : ℝ)) • sing := by
  exact FiniteBinaryCoin.average_branch_eq hybridCDF a upm sing

/-- The conditional average is physical whenever both branch targets are. -/
theorem branch_average_physical {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (upm sing : Matrix I I ℂ)
    (hu : upm.PosSemidef) (htu : Matrix.trace upm = 1)
    (hs : sing.PosSemidef) (hts : Matrix.trace sing = 1) :
    (fairBitAverageDensity a (branchDensity a upm sing)).PosSemidef ∧
      Matrix.trace (fairBitAverageDensity a (branchDensity a upm sing)) = 1 := by
  apply fairBitAverageDensity_physical
  · intro bits
    unfold branchDensity
    split_ifs <;> assumption
  · intro bits
    unfold branchDensity
    split_ifs <;> assumption

/-- A physical energy range controls the actual outer-coin approximation.
The interval bound is on the branch energies, not on a desired loss. -/
theorem branch_average_energy_error {I : Type*} [Fintype I]
    (H upm sing : Matrix I I ℂ) (a : ℕ) (W : ℝ)
    (hu : 0 ≤ (Matrix.trace (H * upm)).re) (huW : (Matrix.trace (H * upm)).re ≤ W)
    (hs : 0 ≤ (Matrix.trace (H * sing)).re) (hsW : (Matrix.trace (H * sing)).re ≤ W) :
    |(Matrix.trace (H * ((22 / 25 : ℝ) • upm + (3 / 25 : ℝ) • sing))).re -
        (Matrix.trace (H * fairBitAverageDensity a (branchDensity a upm sing))).re| ≤
      (1 / (2 ^ a : ℝ)) * W := by
  rw [fairBitAverageDensity_branch_eq]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  have hmass := upmMass_bounds a
  have hmhi : (upmMass a : ℝ) ≤ 22 / 25 := by
    have h : (upmMass a : ℝ) ≤ ((22 / 25 : ℚ) : ℝ) := by exact_mod_cast hmass.2.1
    norm_num at h
    exact h
  have hgap : (22 / 25 : ℝ) - (upmMass a : ℝ) ≤ 1 / (2 ^ a : ℝ) := by
    have h : (((22 / 25 : ℚ) - upmMass a : ℚ) : ℝ) ≤ ((1 / (2 : ℚ) ^ a : ℚ) : ℝ) := by
      exact_mod_cast hmass.2.2
    push_cast at h
    norm_num at h
    simpa only [one_div] using (sub_le_iff_le_add.mpr h)
  have hid : (22 / 25 : ℝ) * (Matrix.trace (H * upm)).re +
      (3 / 25 : ℝ) * (Matrix.trace (H * sing)).re -
      ((upmMass a : ℝ) * (Matrix.trace (H * upm)).re +
        (1 - (upmMass a : ℝ)) * (Matrix.trace (H * sing)).re) =
      ((22 / 25 : ℝ) - (upmMass a : ℝ)) *
        ((Matrix.trace (H * upm)).re - (Matrix.trace (H * sing)).re) := by ring
  rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmhi)]
  have he : |(Matrix.trace (H * upm)).re - (Matrix.trace (H * sing)).re| ≤ W := by
    rw [abs_le]
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hmhi)).trans
    (mul_le_mul_of_nonneg_right hgap (hu.trans huW))

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicHybridMixture
