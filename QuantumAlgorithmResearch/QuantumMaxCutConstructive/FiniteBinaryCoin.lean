import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! # Actual finite binary coins and their conditional density

Both the outer 22/25 coin and singleton 49/50 coins use this same two-bucket
decoder. The CDF is data; no Bernoulli law, numerical error or cost certificate
is supplied. All frequencies come from actual Boolean input fibers.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteBinaryCoin
open Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling FiniteSamplingEnergy

def counted (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) (bits : Reg a) : Bool × ℕ :=
  (decide ((Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C a bits).1 = some 0), (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C a bits).2)

theorem no_rejection (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) (bits : Reg a) :
    (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted C a bits).1 ≠ none := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_no_rejection C a bits

theorem comparisons (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) (bits : Reg a) :
    (counted C a bits).2 ≤ 2 := (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_comparisons C a bits).1

noncomputable def program (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) : CostedLaw (Bool × ℕ) :=
  (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram C a).map (fun z => ((decide (z.1.1 = some 0), z.1.2), z.2))

theorem program_paths (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) (z : (Bool × ℕ) × ℕ)
    (hz : z ∈ (program C a).support) : z.1.2 ≤ 2 ∧ z.2 = a := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleProgram_paths C a y hy
  exact ⟨h.2.1, h.2.2⟩

theorem true_card (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) :
    (Finset.univ.filter (fun bits : Reg a => (counted C a bits).1 = true)).card = Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff C a 1 := by
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_fiber C a (0 : Fin 2)
  simpa only [counted, decide_eq_true_eq, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.bucketWeight, Fin.val_zero,
    zero_add, Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff_zero, Nat.sub_zero] using h

def mass (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) : ℚ := (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff C a 1 : ℚ) / (2 : ℚ) ^ a

theorem mass_bounds (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) :
    0 ≤ mass C a ∧ mass C a ≤ Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative C 1 ∧
      Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative C 1 - mass C a ≤ 1 / (2 : ℚ) ^ a := by
  have hD : (0 : ℚ) < 2 ^ a := by positivity
  have hp := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative_nonneg C 1
  have hlo := Nat.floor_le (mul_nonneg hD.le hp)
  have hhi := Nat.lt_floor_add_one ((2 : ℚ) ^ a * Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative C 1)
  refine ⟨by unfold mass; positivity, ?_, ?_⟩
  · unfold mass Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff
    apply (div_le_iff₀ hD).mpr
    nlinarith
  · unfold mass
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    change Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative C 1 * (2 : ℚ) ^ a - (⌊(2 : ℚ) ^ a * Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative C 1⌋₊ : ℚ) ≤ 1
    linarith

theorem mass_le_one (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ) : mass C a ≤ 1 := by
  apply (mass_bounds C a).2.1.trans
  have h := Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative_mono C (show 1 ≤ 2 by omega)
  simpa only [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cumulative_last] using h

def branchDensity {I : Type*} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ)
    (first second : Matrix I I ℂ) (bits : Reg a) : Matrix I I ℂ :=
  if (counted C a bits).1 then first else second

noncomputable section

theorem average_branch_eq {I : Type*} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF 2) (a : ℕ)
    (first second : Matrix I I ℂ) :
    fairBitAverageDensity a (branchDensity C a first second) =
      (mass C a : ℝ) • first + (1 - (mass C a : ℝ)) • second := by
  let yes := Finset.univ.filter (fun bits : Reg a => (counted C a bits).1 = true)
  let no := Finset.univ.filter (fun bits : Reg a => ¬ (counted C a bits).1 = true)
  have hyes : yes.card = Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff C a 1 := true_card C a
  have hcard : yes.card + no.card = 2 ^ a := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Reg a))) (p := fun bits => (counted C a bits).1 = true)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hsum : (∑ bits : Reg a, branchDensity C a first second bits) =
      yes.card • first + no.card • second := by
    simp only [branchDensity, Finset.sum_ite, Finset.sum_const, yes, no]
  have hD : (2 ^ a : ℝ) ≠ 0 := by positivity
  have hcardR : (yes.card : ℝ) + (no.card : ℝ) = (2 ^ a : ℝ) := by exact_mod_cast hcard
  unfold fairBitAverageDensity
  rw [hsum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  have hm : (mass C a : ℝ) = (yes.card : ℝ) / (2 ^ a : ℝ) := by
    simp only [mass, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, hyes]
  rw [hm]
  congr 1
  · congr 1
    ring
  · congr 1
    field_simp
    nlinarith

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteBinaryCoin
