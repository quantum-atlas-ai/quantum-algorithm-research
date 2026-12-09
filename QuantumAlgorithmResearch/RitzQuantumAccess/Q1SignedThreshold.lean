import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonEncoding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurPerturbation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Executed signed Ritz entries as actual threshold comparison corners

This identifies the corner of the same G24 physical program, including negative
entries and the constant-label branch. It does not provide a free coherent
entry oracle or a circuit to prepare the data-dependent threshold frame.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

theorem q1_signed_threshold_value (b : ℕ) (z : ℤ) :
    (q1SignedThresholdScan b z).threshold = z + 32 * (2 : ℤ)^b := by
  change z + ((gaussianScanNatPow2 (b+5)).value : ℤ) = _
  rw [gaussian_scan_pow2_value]
  norm_num [pow_add]
  ring

theorem q1_signed_threshold_word (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let T := q1SignedThresholdScan b z
    0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      ((bitVecEquiv (b+6) (q1SignedThresholdWord b z)).val : ℤ) = T.threshold := by
  dsimp only
  have hp : (0 : ℤ) < (2 : ℤ)^b := by positivity
  have hlo : 0 ≤ (q1SignedThresholdScan b z).threshold := by
    rw [q1_signed_threshold_value]; linarith [hz.1]
  have hhi : (q1SignedThresholdScan b z).threshold < (2 : ℤ)^(b+6) := by
    rw [q1_signed_threshold_value]
    norm_num [pow_add]
    linarith [hz.2]
  refine ⟨hlo,hhi,?_⟩
  have hn : (q1SignedThresholdScan b z).threshold.toNat < 2^(b+6) := by
    have hc : ((q1SignedThresholdScan b z).threshold.toNat : ℤ) <
        ((2^(b+6) : ℕ) : ℤ) := by
      simpa only [Int.toNat_of_nonneg hlo,Nat.cast_pow,Nat.cast_ofNat] using hhi
    exact_mod_cast hc
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply]
  rw [Nat.mod_eq_of_lt hn,Int.toNat_of_nonneg hlo]

theorem q1_signed_threshold_charge (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let T := q1SignedThresholdScan b z
    T.threshold.natAbs.size ≤ b+6 ∧ T.charge ≤ 64*(b+8)^2 := by
  dsimp only
  obtain ⟨hlo,hhi,_⟩ := q1_signed_threshold_word b z hz
  have ht : (q1SignedThresholdScan b z).threshold.natAbs.size ≤ b+6 := by
    apply Nat.size_le.mpr
    have hc : ((q1SignedThresholdScan b z).threshold.natAbs : ℤ) <
        ((2^(b+6) : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs,abs_of_nonneg hlo,Nat.cast_pow,Nat.cast_ofNat] using hhi
    exact_mod_cast hc
  have hzword : z.natAbs.size ≤ b+6 := by
    apply Nat.size_le.mpr
    have habs : |z| ≤ 18*(2 : ℤ)^b := abs_le.mpr hz
    have hp : (0 : ℤ) < (2 : ℤ)^b := by positivity
    have hh : |z| < (2 : ℤ)^(b+6) := by
      norm_num [pow_add]; linarith
    have hc : (z.natAbs : ℤ) < ((2^(b+6) : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using hh
    exact_mod_cast hc
  have hpow : (gaussianScanNatPow2 (b+5)).value.size = b+6 := by
    rw [gaussian_scan_pow2_value,Nat.size_pow]
  have he : (b+5).size ≤ b+5 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hfee : (q1SignedThresholdScan b z).charge ≤ 13*b+90 := by
    change z.natAbs.size+1 + ((b+5)+(b+5).size+3) +
      ((gaussianScanNatPow2 (b+5)).value.size+1) +
      4*(z.natAbs.size+(gaussianScanNatPow2 (b+5)).value.size+2) +
      (z+((gaussianScanNatPow2 (b+5)).value : ℤ)).natAbs.size+1 ≤ _
    change (z+((gaussianScanNatPow2 (b+5)).value : ℤ)).natAbs.size ≤ b+6 at ht
    rw [hpow]
    omega
  refine ⟨ht,?_⟩
  nlinarith [sq_nonneg (b : ℤ)]

theorem q1_signed_threshold_mean (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let m := q1SignedThresholdWord b z
    q1ComparisonValue (b+6) m = (z : ℝ)/(32*(2 : ℝ)^b) ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m = (((z : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) := by
  dsimp only
  have hv := (q1_signed_threshold_word b z hz).2.2
  rw [q1_signed_threshold_value] at hv
  have hvR : ((bitVecEquiv (b+6) (q1SignedThresholdWord b z)).val : ℝ) =
      (z : ℝ)+32*(2 : ℝ)^b := by exact_mod_cast hv
  have hmean : q1ComparisonValue (b+6) (q1SignedThresholdWord b z) =
      (z : ℝ)/(32*(2 : ℝ)^b) := by
    unfold q1ComparisonValue
    rw [hvR]
    push_cast
    norm_num [pow_add]
    field_simp
    ring
  refine ⟨hmean,?_⟩
  rw [q1_comparison_mean_corner]
  simp only [Matrix.diagonal_apply,ite_true,hmean]

section ActualLabels
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
attribute [local irreducible] q1AngleAllRitzCorrectionScan q1SignedThresholdScan

theorem q1_angle_entry_threshold (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let q := 2*N.size+B+7
    let C := q1AngleAllRitzCorrectionScan N j l B d b
    let T := q1AngleEntryThresholdScan N j l B d b i k
    let m := q1SignedThresholdWord b (C.entries i k)
    0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      q1ComparisonValue (b+6) m = (C.entries i k : ℝ)/(32*(2 : ℝ)^b) ∧
      T.charge ≤ 536870912*(q+d+b+8)^3 ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m =
          (((C.entries i k : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) ∧
      (q1ComparisonMeanSteps (b+6)).length = 16*(b+6)^2+28*(b+6)+1 ∧
      QueryCount (reflectionCompile (q1ComparisonMeanSteps (b+6))) = 0 := by
  let q := 2*N.size+B+7
  let C := q1AngleAllRitzCorrectionScan N j l B d b
  obtain ⟨_,hbnd,_,_,hfee⟩ := q1_angle_executed_ritz_block_error N j l B d b
  have hz := hbnd i k
  obtain ⟨hlo,hhi,_⟩ := q1_signed_threshold_word b (C.entries i k) hz
  obtain ⟨hmean,hcorner⟩ := q1_signed_threshold_mean b (C.entries i k) hz
  have htf := (q1_signed_threshold_charge b (C.entries i k) hz).2
  dsimp only [q1AngleEntryThresholdScan]
  refine ⟨hlo,hhi,hmean,?_,hcorner,
    (q1_comparison_mean_resources (b+6)).2.1,
    (q1_comparison_mean_resources (b+6)).2.2.1⟩
  let W := q+d+b+8
  have hW : 1 ≤ W := by dsimp [W,q]; omega
  have hbw : b+8 ≤ W := by dsimp [W]; omega
  have hwsq : (b+8)^2 ≤ W^2 := Nat.pow_le_pow_left hbw 2
  have hsquare : W^2 ≤ W^3 := Nat.pow_le_pow_right hW (by decide : 2 ≤ 3)
  have hc : C.charge ≤ 268435456*W^3 := hfee
  change C.charge+(q1SignedThresholdScan b (C.entries i k)).charge ≤ _
  have htW : (q1SignedThresholdScan b (C.entries i k)).charge ≤ 64*W^3 :=
    htf.trans (Nat.mul_le_mul_left 64 (hwsq.trans hsquare))
  calc
    C.charge+(q1SignedThresholdScan b (C.entries i k)).charge ≤
        268435456*W^3+64*W^3 := Nat.add_le_add hc htW
    _ ≤ 536870912*W^3 := by omega

end ActualLabels
end QuantumAlgorithmResearch.RitzQuantumAccess
