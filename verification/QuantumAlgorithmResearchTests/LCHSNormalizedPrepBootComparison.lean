module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.PointwiseCachedBootComparison
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.NativeTemplatePairLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! # Matched-mass comparison at the physical SELECT cache fee -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepBootComparison

open Turing Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.PointwiseCachedBootComparison

open scoped BigOperators

private theorem fixture_success_two : successMass (25 / 32) 2 = 975 / 1024 := by
  rw [successMass_eq]
  norm_num

private theorem fixture_first_use_two : adjointUseMass 1 0 2 = 1 := by
  simp [adjointUseMass, visitSum, Finset.sum_range_succ]

/-- The staged fixture installs the actual unequal bodies over their resident tails.
For repeated amplified trials at the same success mass, the inverse installation
alone has the sharp lower expected price given by its real backward-load charge. -/
theorem matched_physical_adjoint_price (front back : Bits)
    (hfront : front.length = 1021) (hback : back.length = 1065)
    (v : Symbol) (first : NativeSelectInstallation.PhysicalConfig)
    (linked : TrCfg (⟨some 0, v, NativeSelectInstallation.store front back [false, true] [true]⟩ :
      NativeSelectInstallation.Config) first)
    (weight : Fin 3 → ℝ) (hw : ∀ n, 0 ≤ weight n)
    (matched : ∑ n, weight n * successMass (25 / 32) n.val = 25 / 32) :
    (∃ last,
      TrCfg (⟨some 2, none, NativeSelectInstallation.store [] []
        (front.reverse ++ [false, true]) (back.reverse ++ [true])⟩ :
          NativeSelectInstallation.Config) last ∧
      SourceTrace (tr NativeSelectInstallation.program) first last 4369982 0) ∧
    (24276352 / 13 : ℝ) ≤
      ∑ n, weight n *
        ((↑(back.length * (2 * (back.length + 1) + 5) + 3) : ℝ) * adjointUseMass 1 0 n.val) := by
  constructor
  · obtain ⟨last, hf, ht⟩ :=
      NativeSelectInstallation.load_physical front back [false, true] [true] v first linked
    rw [hfront, hback] at ht
    exact ⟨last, hf, ht⟩
  · have h := expectedAdjointInstall_lower (p := 25 / 32) (b := 1) (q := 0)
        (price := 2275908) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) 2 weight hw
    rw [matched, fixture_success_two, fixture_first_use_two] at h
    have hfee : back.length * (2 * (back.length + 1) + 5) + 3 = 2275908 := by
      rw [hback]
    rw [hfee]
    push_cast
    linarith only [h]

/-- Skipping the run with probability `7/39` and making up to two actual
attempts otherwise attains both the approved mass and the inverse-installation bound. -/
theorem matched_fixture_two_cap_attains :
    (1 - 32 / 39) * successMass (25 / 32) 0 +
      (32 / 39) * successMass (25 / 32) 2 = (25 / 32 : ℝ) ∧
    (1 - 32 / 39) * (2275908 * adjointUseMass 1 0 0) +
      (32 / 39) * (2275908 * adjointUseMass 1 0 2) = (24276352 / 13 : ℝ) := by
  have hpos : 0 < successMass (25 / 32) 2 := by rw [fixture_success_two]; norm_num
  have hcap : (25 / 32 : ℝ) ≤ successMass (25 / 32) 2 := by rw [fixture_success_two]; norm_num
  obtain ⟨_, _, hmass, hfee⟩ :=
    zeroOrFull_attains (25 / 32) 1 0 2275908 (25 / 32) 2 hpos (by norm_num) hcap
  have hw : (25 / 32 : ℝ) / successMass (25 / 32) 2 = 32 / 39 := by
    rw [fixture_success_two]
    norm_num
  rw [hw] at hmass hfee
  exact ⟨hmass, by
    rw [fixture_success_two, fixture_first_use_two] at hfee
    rw [fixture_first_use_two]
    linarith only [hfee]⟩

/-- Eight unbiased bits can match the same accepted mass exactly. The winning
thresholds use 214 of the 256 outcomes to start, and no matched eight-bit sampler
at these three caps starts on fewer outcomes. -/
theorem matched_eight_bit_policy_optimal :
    (42 : ℕ) + 22 + 192 = 256 ∧
    (32 : ℕ) * 22 + 39 * 192 = 32 * 256 ∧
    ∀ n₀ n₁ n₂ : ℕ, n₀ + n₁ + n₂ = 256 → 32 * n₁ + 39 * n₂ = 32 * 256 →
      214 ≤ 256 - n₀ := by
  refine ⟨by decide, by decide, ?_⟩
  intro n₀ n₁ n₂ htot hmass
  exact matchedAmplifiedCapCounts_min_starts 256 n₀ n₁ n₂ htot hmass

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepBootComparison
