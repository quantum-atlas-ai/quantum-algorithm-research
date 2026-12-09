import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridgeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurPerturbation
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonEncoding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding

/-!
# Signed-integer to quantum comparison-mean threshold bridge proofs

Shifting any signed integer `x ∈ [-32 * 2^b, 32 * 2^b - 1]` by `2^(b + 5) = 32 * 2^b`
produces an unsigned `(b + 6)`-bit integer `(x + 2^(b + 5)).toNat < 2^(b + 6)` whose
physical G24 comparison-mean corner amplitude `q1ComparisonValue (b + 6) m` is
`(1 / 32) * (x / 2^b)`. Applying this bridge to the 16 executed entries of
`q1AngleAllRitzCorrectionScan` (which lie in `[-18 * 2^b, 18 * 2^b]`) connects the
executed 4x4 Ritz correction blocks, the global `4N² × 4N²` block-diagonal operator,
and the `2N × 2N` physical-grid Ritz operator to the G24 quantum comparison corners.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

/-- Unsigned `(b + 6)`-bit threshold shift value, bit-size, register round-trip, and scan fee. -/
theorem q1_signed_threshold_scan (x : ℤ) (b : ℕ)
    (hx_lo : -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x)
    (hx_hi : x < (32 : ℤ) * (2 : ℤ) ^ b) :
    let T := q1SignedThresholdNatScan x b
    T.value = (x + (2 : ℤ) ^ (b + 5)).toNat ∧
      (T.value : ℤ) = x + (2 : ℤ) ^ (b + 5) ∧
      T.value < 2 ^ (b + 6) ∧
      T.value.size ≤ b + 6 ∧
      (bitVecEquiv (b + 6) (q1SignedThresholdReg x b)).val = T.value ∧
      T.charge ≤ 65536 * (b + 8) ^ 2 := by
  dsimp only
  let pow := gaussianScanNatPow2 (b + 5)
  let off := gaussianScanNatCast pow.value
  let s := gaussianScanIntAdd x off.value
  have hpow : pow.value = 2 ^ (b + 5) := gaussian_scan_pow2_value (b + 5)
  have hoff : off.value = (2 : ℤ) ^ (b + 5) := by
    dsimp [off, gaussianScanNatCast]
    rw [hpow]
    push_cast
    rfl
  have hs : s.value = x + (2 : ℤ) ^ (b + 5) := by
    dsimp [s, gaussianScanIntAdd]
    rw [hoff]
  have hval : (q1SignedThresholdNatScan x b).value = (x + (2 : ℤ) ^ (b + 5)).toNat := by
    change s.value.toNat = _
    rw [hs]
  have hpow5 : (2 : ℤ) ^ (b + 5) = (32 : ℤ) * (2 : ℤ) ^ b := by
    rw [pow_add]
    ring
  have hpow6 : ((2 ^ (b + 6) : ℕ) : ℤ) = (64 : ℤ) * (2 : ℤ) ^ b := by
    push_cast
    rw [pow_add]
    ring
  have hnonneg : 0 ≤ x + (2 : ℤ) ^ (b + 5) := by omega
  have hcast : ((q1SignedThresholdNatScan x b).value : ℤ) = x + (2 : ℤ) ^ (b + 5) := by
    rw [hval, Int.toNat_of_nonneg hnonneg]
  have hlt : (q1SignedThresholdNatScan x b).value < 2 ^ (b + 6) := by
    have hltZ : ((q1SignedThresholdNatScan x b).value : ℤ) < ((2 ^ (b + 6) : ℕ) : ℤ) := by
      rw [hcast, hpow6]
      omega
    exact Int.ofNat_lt.mp hltZ
  have hsize : (q1SignedThresholdNatScan x b).value.size ≤ b + 6 := by
    by_cases hz : (q1SignedThresholdNatScan x b).value = 0
    · rw [hz, Nat.size_zero]; omega
    · exact Nat.size_le.mpr hlt
  have hreg : (bitVecEquiv (b + 6) (q1SignedThresholdReg x b)).val =
      (q1SignedThresholdNatScan x b).value := by
    unfold q1SignedThresholdReg
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨hval, hcast, hlt, hsize, hreg, ?_⟩
  have hx_abs : x.natAbs < 2 ^ (b + 6) := by
    have h1 : (x.natAbs : ℤ) < ((2 ^ (b + 6) : ℕ) : ℤ) := by
      rw [hpow6]
      omega
    exact Int.ofNat_lt.mp h1
  have hx_size : x.natAbs.size ≤ b + 6 := by
    by_cases hxz : x.natAbs = 0
    · rw [hxz, Nat.size_zero]; omega
    · exact Nat.size_le.mpr hx_abs
  have hpow_bits : pow.value.size = b + 6 := by
    dsimp [pow]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hoff_size : off.value.natAbs.size ≤ b + 6 := by
    dsimp [off, gaussianScanNatCast]; omega
  have hb5_size : (b + 5).size ≤ b + 5 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hc_pow : pow.charge ≤ 16 * (b + 8) := by
    dsimp [pow, gaussianScanNatPow2]; omega
  have hc_off : off.charge ≤ b + 7 := by
    have c_o : off.charge = pow.value.size + 1 := rfl
    rw [c_o, hpow_bits]
  have hc_s : s.charge ≤ 8 * b + 56 := by
    have c_s0 : s.charge = 4 * (x.natAbs.size + off.value.natAbs.size + 2) := rfl
    rw [c_s0]; omega
  have hc_out : s.value.toNat.size ≤ b + 6 := by
    change (q1SignedThresholdNatScan x b).value.size ≤ b + 6
    exact hsize
  have hsq : b + 8 ≤ (b + 8) ^ 2 := by nlinarith
  change pow.charge + off.charge + s.charge +
    (x.natAbs.size + 1 + s.value.toNat.size + 1) ≤ 65536 * (b + 8) ^ 2
  omega

/-- Exact dyadic comparison value and physical G24 mean-program diagonal corner for `x`. -/
theorem q1_signed_threshold_comparison_value (x : ℤ) (b : ℕ)
    (hx_lo : -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x)
    (hx_hi : x < (32 : ℤ) * (2 : ℤ) ^ b) :
    let m := q1SignedThresholdReg x b
    let M_corner := (q1ComparisonFrame (b + 6))ᴴ *
      reflectionProgramMatrix (q1ComparisonMeanSteps (b + 6)) *
      q1ComparisonFrame (b + 6)
    q1ComparisonValue (b + 6) m = (1 / 32 : ℝ) * ((x : ℝ) / (2 : ℝ) ^ b) ∧
      M_corner m m = ((((1 / 32 : ℝ) * ((x : ℝ) / (2 : ℝ) ^ b)) : ℝ) : ℂ) := by
  dsimp only
  have hT := q1_signed_threshold_scan x b hx_lo hx_hi
  have hm_real : ((bitVecEquiv (b + 6) (q1SignedThresholdReg x b)).val : ℝ) =
      (x : ℝ) + (32 : ℝ) * (2 : ℝ) ^ b := by
    have hm_int : (((bitVecEquiv (b + 6) (q1SignedThresholdReg x b)).val : ℤ) : ℝ) =
        ((x + (2 : ℤ) ^ (b + 5) : ℤ) : ℝ) := by
      rw [hT.2.2.2.2.1, hT.2.1]
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hm_int
    rw [hm_int, pow_add]
    ring
  have hval : q1ComparisonValue (b + 6) (q1SignedThresholdReg x b) =
      (1 / 32 : ℝ) * ((x : ℝ) / (2 : ℝ) ^ b) := by
    unfold q1ComparisonValue
    rw [hm_real]
    have hpow6 : ((2 ^ (b + 6) : ℕ) : ℝ) = (64 : ℝ) * (2 : ℝ) ^ b := by
      push_cast
      rw [pow_add]
      ring
    rw [hpow6]
    have h2 : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    field_simp [h2]
    ring
  refine ⟨hval, ?_⟩
  rw [q1_comparison_mean_corner (b + 6), Matrix.diagonal_apply_eq, hval]

section AngleConsumers
attribute [local irreducible] q1AngleAllRitzCorrectionScan q1SignedThresholdNatScan
  q1SignedThresholdReg q1AngleExecutedRitzBlock q1SymbolRitzCorrection
  q1ComparisonMeanSteps q1ComparisonFrame q1ComparisonValue

/-- Executed 16-entry unsigned `(b + 6)`-bit threshold scan for any coarse frequency pair `(j, l)`. -/
theorem q1_angle_threshold_scan (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    let q := 2 * N.size + B + 7
    let C := q1AngleAllRitzCorrectionScan N j l B d b
    let T := q1AngleThresholdScan N j l B d b
    let R := q1AngleThresholdRegMatrix N j l B d b
    (∀ i k, T.thresholds i k = (C.entries i k + (2 : ℤ) ^ (b + 5)).toNat) ∧
      (∀ i k, (T.thresholds i k : ℤ) = C.entries i k + (2 : ℤ) ^ (b + 5)) ∧
      (∀ i k, 14 * 2 ^ b ≤ T.thresholds i k ∧ T.thresholds i k ≤ 50 * 2 ^ b) ∧
      (∀ i k, T.thresholds i k < 2 ^ (b + 6)) ∧
      (∀ i k, (T.thresholds i k).size ≤ b + 6) ∧
      (∀ i k, (bitVecEquiv (b + 6) (R i k)).val = T.thresholds i k) ∧
      T.charge ≤ 536870912 * (q + d + b + 8) ^ 3 := by
  dsimp only
  have hC := q1_angle_executed_ritz_block_error N j l B d b
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
  have hpow5 : (2 : ℤ) ^ (b + 5) = (32 : ℤ) * (2 : ℤ) ^ b := by
    rw [pow_add]
    ring
  have hlo : ∀ i k, -((32 : ℤ) * (2 : ℤ) ^ b) ≤
      (q1AngleAllRitzCorrectionScan N j l B d b).entries i k := by
    intro i k
    have hbnd := (hC.2.1 i k).1
    omega
  have hhi : ∀ i k, (q1AngleAllRitzCorrectionScan N j l B d b).entries i k <
      (32 : ℤ) * (2 : ℤ) ^ b := by
    intro i k
    have hbnd := (hC.2.1 i k).2
    omega
  have hT : ∀ i k,
      let Ti := q1SignedThresholdNatScan
        ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b
      Ti.value = ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k +
          (2 : ℤ) ^ (b + 5)).toNat ∧
        (Ti.value : ℤ) = (q1AngleAllRitzCorrectionScan N j l B d b).entries i k +
          (2 : ℤ) ^ (b + 5) ∧
        Ti.value < 2 ^ (b + 6) ∧
        Ti.value.size ≤ b + 6 ∧
        (bitVecEquiv (b + 6)
          (q1SignedThresholdReg
            ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b)).val = Ti.value ∧
        Ti.charge ≤ 65536 * (b + 8) ^ 2 :=
    fun i k => q1_signed_threshold_scan _ b (hlo i k) (hhi i k)
  refine ⟨fun i k => (hT i k).1, fun i k => (hT i k).2.1, ?_,
    fun i k => (hT i k).2.2.1, fun i k => (hT i k).2.2.2.1,
    fun i k => (hT i k).2.2.2.2.1, ?_⟩
  · intro i k
    have hZ := (hT i k).2.1
    have hbnd := hC.2.1 i k
    have h14 : ((14 * 2 ^ b : ℕ) : ℤ) ≤
        ((q1AngleThresholdScan N j l B d b).thresholds i k : ℤ) := by
      change ((14 * 2 ^ b : ℕ) : ℤ) ≤
        ((q1SignedThresholdNatScan
          ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b).value : ℤ)
      rw [hZ, hpow5]
      push_cast
      omega
    have h50 : (((q1AngleThresholdScan N j l B d b).thresholds i k : ℕ) : ℤ) ≤
        ((50 * 2 ^ b : ℕ) : ℤ) := by
      change ((q1SignedThresholdNatScan
          ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b).value : ℤ) ≤
        ((50 * 2 ^ b : ℕ) : ℤ)
      rw [hZ, hpow5]
      push_cast
      omega
    exact ⟨Int.ofNat_le.mp h14, Int.ofNat_le.mp h50⟩
  · let q := 2 * N.size + B + 7
    have hsum : (∑ i : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2,
        (q1SignedThresholdNatScan
          ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b).charge) ≤
        16 * (65536 * (b + 8) ^ 2) := by
      calc (∑ i : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2,
          (q1SignedThresholdNatScan
            ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b).charge)
        _ ≤ ∑ _i : Fin 2 × Fin 2, ∑ _k : Fin 2 × Fin 2, (65536 * (b + 8) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hT i k).2.2.2.2.2
        _ = 16 * (65536 * (b + 8) ^ 2) := by
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hC_charge : (q1AngleAllRitzCorrectionScan N j l B d b).charge ≤
        268435456 * (q + d + b + 8) ^ 3 := hC.2.2.2.2
    have hle1 : b + 8 ≤ q + d + b + 8 := by omega
    have hle2 : (b + 8) ^ 2 ≤ (q + d + b + 8) ^ 2 := Nat.pow_le_pow_left hle1 2
    have hle3 : (q + d + b + 8) ^ 2 ≤ (q + d + b + 8) ^ 3 := by
      rw [pow_succ]
      have : 1 ≤ q + d + b + 8 := by omega
      nlinarith
    have hshift : 16 * (65536 * (b + 8) ^ 2) ≤ 268435456 * (q + d + b + 8) ^ 3 := by
      nlinarith
    change (q1AngleAllRitzCorrectionScan N j l B d b).charge +
      (∑ i : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2,
        (q1SignedThresholdNatScan
          ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b).charge) ≤
      536870912 * (q + d + b + 8) ^ 3
    omega

/-- The 4x4 matrix of physical G24 comparison-mean corners equals `(1 / 32) • D_exec`
and approximates `(1 / 32) • D_true` within `(1 / 32) * (16 / 2^B + 15 / 2^d + 4 / 2^b)`. -/
theorem q1_angle_comparison_corner_block_error
    (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    let D_corner := q1AngleComparisonCornerBlock N j l B d b
    let D_exec := q1AngleExecutedRitzBlock N j l B d b
    let D_true := q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)
    D_corner = ((1 / 32 : ℝ) : ℂ) • D_exec ∧
      ‖D_corner - ((1 / 32 : ℝ) : ℂ) • D_true‖ ≤
        (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) ∧
      reflectionLegal (q1ComparisonMeanSteps (b + 6)) ∧
      QueryCount (reflectionCompile (q1ComparisonMeanSteps (b + 6))) = 0 ∧
      GateCount (reflectionCompile (q1ComparisonMeanSteps (b + 6))) =
        16 * (b + 6) ^ 2 + 28 * (b + 6) + 1 ∧
      Qatlib.Concepts.BlockEncoding.BlockEncoding
        (Matrix.diagonal (fun m : Reg (b + 6) => (q1ComparisonValue (b + 6) m : ℂ)))
        (reflectionProgramMatrix (q1ComparisonMeanSteps (b + 6)))
        (q1ComparisonFrame (b + 6)) (q1ComparisonFrame (b + 6)) 1 0 := by
  dsimp only
  have hC := q1_angle_executed_ritz_block_error N j l B d b
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
  have hscale : q1AngleComparisonCornerBlock N j l B d b =
      ((1 / 32 : ℝ) : ℂ) • q1AngleExecutedRitzBlock N j l B d b := by
    ext i k
    have hbnd := hC.2.1 i k
    have hlo : -((32 : ℤ) * (2 : ℤ) ^ b) ≤
        (q1AngleAllRitzCorrectionScan N j l B d b).entries i k := by omega
    have hhi : (q1AngleAllRitzCorrectionScan N j l B d b).entries i k <
        (32 : ℤ) * (2 : ℤ) ^ b := by omega
    have hcorner := (q1_signed_threshold_comparison_value
      ((q1AngleAllRitzCorrectionScan N j l B d b).entries i k) b hlo hhi).2
    unfold q1AngleComparisonCornerBlock q1AngleThresholdRegMatrix
    rw [hcorner]
    unfold q1AngleExecutedRitzBlock
    simp [Matrix.smul_apply, smul_eq_mul]
  have hres := q1_comparison_mean_resources (b + 6)
  refine ⟨hscale, ?_, hres.1, hres.2.2.1, hres.2.2.2,
    q1_comparison_mean_block_encoding (b + 6)⟩
  rw [hscale, ← smul_sub, norm_smul]
  have hnorm32 : ‖((1 / 32 : ℝ) : ℂ)‖ = (1 / 32 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hnorm32]
  exact mul_le_mul_of_nonneg_left hC.2.2.2.1 (by norm_num)

/-- Global `4N² × 4N²` block-diagonal and `2N × 2N` physical-grid comparison-corner error bounds. -/
theorem q1_alias_block_comparison_corner_error
    (N : ℕ) [NeZero N] (B d b : ℕ) :
    q1AliasBlockComparisonCorner N B d b =
      ((1 / 32 : ℝ) : ℂ) • q1AliasBlockExecutedCorrection N B d b ∧
    q1PeriodicComparisonCorner2D N B d b =
      ((1 / 32 : ℝ) : ℂ) • q1PeriodicExecutedRitz2D N B d b ∧
    ‖q1AliasBlockComparisonCorner N B d b -
        ((1 / 32 : ℝ) : ℂ) • q1AliasBlockCorrection N‖ ≤
      (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) ∧
    ‖q1PeriodicComparisonCorner2D N B d b -
        ((1 / 32 : ℝ) : ℂ) • q1PeriodicRitz2D N‖ ≤
      (1 / 32 : ℝ) * (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
        (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by
  have hblk : q1AliasBlockComparisonCorner N B d b =
      ((1 / 32 : ℝ) : ℂ) • q1AliasBlockExecutedCorrection N B d b := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    unfold q1AliasBlockComparisonCorner q1AliasBlockExecutedCorrection
    simp only [Matrix.blockDiagonal_apply, Matrix.smul_apply]
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl, if_pos rfl,
        (q1_angle_comparison_corner_block_error N k.1 k.2 B d b).1, Matrix.smul_apply]
    · rw [if_neg hkk, if_neg hkk, smul_zero]
  have hgrid : q1PeriodicComparisonCorner2D N B d b =
      ((1 / 32 : ℝ) : ℂ) • q1PeriodicExecutedRitz2D N B d b := by
    unfold q1PeriodicComparisonCorner2D q1PeriodicExecutedRitz2D
    rw [hblk, smul_comm (q1FineEnergyScale N)⁻¹ ((1 / 32 : ℝ) : ℂ),
      Matrix.mul_smul, Matrix.smul_mul]
  have herr := q1_alias_block_executed_correction_error N B d b
  have hnorm32 : ‖((1 / 32 : ℝ) : ℂ)‖ = (1 / 32 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hblk, hgrid, ?_, ?_⟩
  · rw [hblk, ← smul_sub, norm_smul, hnorm32]
    exact mul_le_mul_of_nonneg_left herr.1 (by norm_num)
  · rw [hgrid, ← smul_sub, norm_smul, hnorm32, mul_assoc]
    exact mul_le_mul_of_nonneg_left herr.2 (by norm_num)

end AngleConsumers

end QuantumAlgorithmResearch.RitzQuantumAccess
