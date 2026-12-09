import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDriverScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import Mathlib.Tactic.Linarith
set_option backward.isDefEq.respectTransparency false
/-! Erasure of the supplied-plan body and its actual local structural fees.
The numerical receipts retain their previous scopes; map callbacks are paid
there, separately from the traversal fees estimated here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

/-- G282: complete previous-record equality, for arbitrary source data. -/
theorem gaussian_planned_scan_value (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorPlannedScanRun d k s P (P.last + k) source).previous =
      generalFloorPreparedNumericalScanRun d k s v source := by
  simp only [generalFloorPlannedScanRun, generalFloorPreparedNumericalScanRun,
    gaussianDriverCall, gaussianDriverMap, gaussian_scan_pow2_value]

/-- Exact overhead of the same executed body; all source-dependent numerical
work has its separate, unchanged receipt in `previous`. -/
theorem gaussian_planned_scan_driver_charge_eq (d k s E : ℕ)
    (P : GaussianFourierPrecisions) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPlannedScanRun d k s P E source).driverCharge =
      (gaussianScanNatPow2 P.first).charge + (gaussianScanNatPow2 P.log).charge +
      (gaussianScanNatPow2 P.half).charge + (gaussianScanNatPow2 P.last).charge +
      ([gaussianDriverCallCharge k 2 [P.first, k],
        gaussianDriverCallCharge k 2 [P.log, k],
        gaussianDriverCallCharge k 2 [P.half, k],
        gaussianDriverCallCharge k 2 [P.last, k],
        gaussianDriverCallCharge k 3 [d, k],
        gaussianDriverCallCharge k 3 [2 ^ P.first, k],
        gaussianDriverCallCharge k 2 [P.first, s],
        gaussianDriverCallCharge k 3 [P.first, s, P.log, k],
        gaussianDriverCallCharge k 3 [2 ^ P.log, k],
        gaussianDriverCallCharge k 2 [k],
        gaussianDriverCallCharge k 3 [2 ^ P.half, k],
        gaussianDriverCallCharge k 3 [2 ^ P.last, k],
        gaussianDriverCallCharge k 4 [d, E, k],
        gaussianDriverCallCharge k 16 [d, k, s, E, P.first, P.log, P.half, P.last]]).sum +
      4 * gaussianDriverMapCharge k (2 ^ k) := by
  simp only [generalFloorPlannedScanRun, gaussianDriverCall, gaussianDriverMap,
    gaussian_scan_pow2_value, List.sum_cons, List.sum_nil]
  omega

set_option maxHeartbeats 1200000 in
/-- G283: local driver fees need only array fitting, not circle validity or a
bound on source words. -/
theorem gaussian_planned_scan_stage_charge (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) (hfit : d + 1 ≤ 2 ^ k) :
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorPlannedScanRun d k s P (P.last + k) source).driverCharge ≤
      2 ^ 24 * 2 ^ k * (k + s + v + 16) := by
  let T := k + s + v + 16
  let P := gaussianOptimizedPrecisions k s v
  have hT : 16 ≤ T := by dsimp [T]; omega
  have hk : k + 1 ≤ T := by dsimp [T]; omega
  have hs : s ≤ T := by dsimp [T]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧
    P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hd : d.size ≤ k := Nat.size_le.mpr (by omega)
  have hsize (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp1 : P.first.size ≤ 33 * T := (hsize _).trans (by omega)
  have hp2 : P.log.size ≤ 33 * T := (hsize _).trans (by omega)
  have hp3 : P.half.size ≤ 33 * T := (hsize _).trans (by omega)
  have hp4 : P.last.size ≤ 33 * T := (hsize _).trans (by omega)
  have he : (P.last + k).size ≤ 33 * T := (hsize _).trans (by omega)
  have hks : k.size ≤ 33 * T := (hsize _).trans (by omega)
  have hss : s.size ≤ 33 * T := (hsize _).trans (by omega)
  have hds : d.size ≤ 33 * T := by omega
  have hpow (p : ℕ) (hp : p ≤ 32 * T) : (2 ^ p).size ≤ 33 * T := by
    rw [Nat.size_pow]
    omega
  have hcall (refs : ℕ) (args : List ℕ) (hr : refs ≤ 16) (hl : args.length ≤ 8)
      (ha : ∀ a ∈ args, a.size ≤ 33 * T) :
      gaussianDriverCallCharge k refs args ≤ 16384 * T := by
    have hargs := gaussian_driver_args_charge_le args (33 * T) ha
    have href := Nat.mul_le_mul hr hk
    have hlen := Nat.mul_le_mul_right (33 * T + 1) hl
    unfold gaussianDriverCallCharge
    nlinarith
  have hmap : gaussianDriverMapCharge k (2 ^ k) ≤ 2048 * 2 ^ k * T := by
    have hh := gaussian_driver_map_charge_le_head k (2 ^ k) (le_refl _)
    have hN : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    nlinarith
  have hden : (gaussianScanNatPow2 P.first).charge + (gaussianScanNatPow2 P.log).charge +
      (gaussianScanNatPow2 P.half).charge + (gaussianScanNatPow2 P.last).charge ≤ 512 * T := by
    simp only [gaussianScanNatPow2]
    omega
  have hc1 := hcall 2 [P.first, k] (by decide) (by simp) (by simpa using And.intro hp1 hks)
  have hc2 := hcall 2 [P.log, k] (by decide) (by simp) (by simpa using And.intro hp2 hks)
  have hc3 := hcall 2 [P.half, k] (by decide) (by simp) (by simpa using And.intro hp3 hks)
  have hc4 := hcall 2 [P.last, k] (by decide) (by simp) (by simpa using And.intro hp4 hks)
  have hcp := hcall 3 [d, k] (by decide) (by simp) (by simpa using And.intro hds hks)
  have hcf := hcall 3 [2 ^ P.first, k] (by decide) (by simp)
    (by simpa using And.intro (hpow _ henv.1) hks)
  have hcu := hcall 2 [P.first, s] (by decide) (by simp) (by simpa using And.intro hp1 hss)
  have hcl := hcall 3 [P.first, s, P.log, k] (by decide) (by simp)
    (by simpa using And.intro hp1 (And.intro hss (And.intro hp2 hks)))
  have hcse := hcall 3 [2 ^ P.log, k] (by decide) (by simp)
    (by simpa using And.intro (hpow _ henv.2.1) hks)
  have hcb := hcall 2 [k] (by decide) (by simp) (by simpa using hks)
  have hct := hcall 3 [2 ^ P.half, k] (by decide) (by simp)
    (by simpa using And.intro (hpow _ henv.2.2.1) hks)
  have hcfo := hcall 3 [2 ^ P.last, k] (by decide) (by simp)
    (by simpa using And.intro (hpow _ henv.2.2.2) hks)
  have hco := hcall 4 [d, P.last + k, k] (by decide) (by simp)
    (by simpa using And.intro hds (And.intro he hks))
  have hcfi := hcall 16 [d, k, s, P.last + k, P.first, P.log, P.half, P.last]
    (by decide) (by simp)
    (by simpa using And.intro hds (And.intro hks (And.intro hss (And.intro he
      (And.intro hp1 (And.intro hp2 (And.intro hp3 hp4)))))))
  change (generalFloorPlannedScanRun d k s P (P.last + k) source).driverCharge ≤ _
  rw [gaussian_planned_scan_driver_charge_eq]
  simp only [List.sum_cons, List.sum_nil]
  have hN : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hNT : T ≤ 2 ^ k * T := by nlinarith
  change _ ≤ 16777216 * 2 ^ k * T
  nlinarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
