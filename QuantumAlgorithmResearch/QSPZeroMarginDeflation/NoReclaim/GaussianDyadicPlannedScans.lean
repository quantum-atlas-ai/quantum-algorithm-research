import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedStage
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlanScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicNumericalScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original full-circle output and actual parameter/local-driver scans in one
execution. The global-address and complete allocation models remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Proof-only factoring of the already executed body, permitting an atomic
rewrite of its dependent plan. This definition is never called by production. -/
private def plannedPublicBody (d t : ℕ) (input : GaussianDyadicArray d) (p : GaussianPublicPlan) :
    GaussianScanResult (GaussianNumericalScanFiniteRun d) :=
  let source := gaussianDriverCall p.k 2 [d, p.precisions.first, input.precision]
    (gaussianBinarySourceArray d p.precisions.first input)
  let r := generalFloorPlannedScanRun d p.k p.s p.precisions p.outputExponent source.value.values
  let stage := r.previous.previous.previous
  let erased := gaussianFFTControlErase stage
  let out := gaussianDriverCall p.k 3 [d, p.k, p.outputExponent]
    (gaussianBinaryExtract d p.k p.outputExponent stage.fourth.binary.run.values)
  let previous : GaussianNumericalScanFiniteRun d :=
    ⟨⟨⟨⟨out.value.output, source.value.charge, erased.kernel.fftCharge, stage.pointCharge, out.value.charge⟩,
      gaussianFFTControlStageCharge stage⟩, r.previous.previous.logCharge⟩,
      r.previous.splitCharge, r.previous.tableCharge⟩
  let finish := gaussianDriverCall p.k 16 [d, t, p.s, p.k, p.v, p.outputExponent] previous
  ⟨finish.value, source.charge + r.driverCharge + out.charge + finish.charge⟩

/-- Every old public field, not only the coefficients, comes from this run. -/
theorem gaussian_planned_scan_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorPlannedScanFiniteRun d t input).previous =
      generalFloorNumericalScanFiniteRun d t input := by
  change (plannedPublicBody d t input (gaussianScanPublicPlan d t).value).value = _
  rw [gaussian_scan_public_plan_value]
  simp only [plannedPublicBody, generalFloorNumericalScanFiniteRun,
    gaussian_driver_call_value, gaussian_planned_scan_value]

private theorem planned_size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- All extra public costs are supplied by input and parameter values. The
source exponent is charged by its encoded length, never its numerical value. -/
theorem gaussian_planned_scan_extra_bound (d t : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ (gaussianSqrtGrid d (t + 5))) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorPlannedScanFiniteRun d t input
    r.planCharge + r.driverCharge ≤ 2 ^ 28 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  change (gaussianScanPublicPlan d t).charge +
    (plannedPublicBody d t input (gaussianScanPublicPlan d t).value).charge ≤ _
  rw [gaussian_scan_public_plan_value]
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let E := P.last + k
  let T := k + s + v + 16
  let N := 2 ^ k
  let L := gaussianArrayPayload input
  let xs := (gaussianBinarySourceArray d P.first input).values
  have hT : 16 ≤ T := by dsimp [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hk : k + 1 ≤ T := by dsimp [T]; omega
  have ht : t ≤ T := by dsimp [T, s]; omega
  have hs : s ≤ T := by dsimp [T]; omega
  have hv : v ≤ T := by dsimp [T]; omega
  have hm : (d + 1).size ≤ T := by dsimp [T, v]; omega
  have hS : t + (d + 1).size + 16 ≤ T := by dsimp [T, s, v]; omega
  have hsmall := (planned_size_self (t + (d + 1).size + 16)).trans hS
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hE : E ≤ 33 * T := by dsimp [E]; omega
  have hps := (planned_size_self P.first).trans henv.1
  have hes := (planned_size_self E).trans hE
  have hds : d.size ≤ k := Nat.size_le.mpr (by change d + 1 ≤ 2 ^ k at hfit; omega)
  have hks := (planned_size_self k).trans (by omega : k ≤ T)
  have hts := (planned_size_self t).trans ht
  have hss := (planned_size_self s).trans hs
  have hvs := (planned_size_self v).trans hv
  have hinput : input.precision.size ≤ L := by dsimp [L, gaussianArrayPayload]; omega
  have hplan : (gaussianScanPublicPlan d t).charge ≤ 4194304 * T := by
    have h := gaussian_scan_public_plan_charge d t
    omega
  have hsource : gaussianDriverCallCharge k 2 [d, P.first, input.precision] ≤ 4096 * (L + T) := by
    simp only [gaussianDriverCallCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hout : gaussianDriverCallCharge k 3 [d, k, E] ≤ 4096 * T := by
    simp only [gaussianDriverCallCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hfinish : gaussianDriverCallCharge k 16 [d, t, s, k, v, E] ≤ 4096 * T := by
    simp only [gaussianDriverCallCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hstage := gaussian_planned_scan_stage_charge d k s v xs hfit
  change (generalFloorPlannedScanRun d k s P E xs).driverCharge ≤ 2 ^ 24 * N * T at hstage
  have h17 : T ≤ T ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 7)
  have hNT : N * T ≤ N * T ^ 7 := Nat.mul_le_mul_left N h17
  have hTN : T ≤ N * T := Nat.le_mul_of_pos_left _ (by omega)
  have hLsq : L ≤ L ^ 2 := by
    by_cases h : L = 0
    · simp [h]
    · simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ L) (by decide : 1 ≤ 2)
  change (gaussianScanPublicPlan d t).charge +
    (gaussianDriverCallCharge k 2 [d, P.first, input.precision] +
      (generalFloorPlannedScanRun d k s P E xs).driverCharge +
      gaussianDriverCallCharge k 3 [d, k, E] + gaussianDriverCallCharge k 16 [d, t, s, k, v, E]) ≤
        2 ^ 28 * (L ^ 2 + N * T ^ 7)
  norm_num only [Nat.reducePow] at hstage ⊢
  nlinarith only [hplan, hsource, hout, hfinish, hstage, hNT, hTN, hLsq]

/-- G284: one actual plan and driver preserve the old output, full-circle
residual and Bool Gram guarantee, with the additional executed scans paid. -/
theorem gaussian_planned_scan_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorPlannedScanFiniteRun d t input
    let out := gaussianPlannedScanOutput r
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorNumericalScanFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianPlannedScanCharge r ≤ 2 ^ 144 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let T := k + s + v + 16
  let r := generalFloorPlannedScanFiniteRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have heq := gaussian_planned_scan_finite_previous d t input
  have h := gaussian_numerical_scan_finite_certificate d t input hd hP
  rw [← heq] at h
  have hextra := gaussian_planned_scan_extra_bound d t input hfit
  dsimp only
  refine ⟨heq, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  have hold := h.2.2.2.2.2
  change gaussianNumericalSelectedCharge r.previous ≤
    2 ^ 142 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 7) at hold
  change r.planCharge + r.driverCharge ≤
    2 ^ 28 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 7) at hextra
  change gaussianNumericalSelectedCharge r.previous + r.planCharge + r.driverCharge ≤
    2 ^ 144 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 7)
  norm_num only [Nat.reducePow] at hold hextra ⊢
  nlinarith only [hold, hextra, Nat.zero_le ((gaussianArrayPayload input) ^ 2 + 2 ^ k * T ^ 7)]

/-- G285: the same actual cost, now including selection, in public parameters. -/
theorem gaussian_planned_scan_public_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    gaussianPlannedScanCharge (generalFloorPlannedScanFiniteRun d t input) ≤ 2 ^ 186 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 7) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let T := k + s + v + 16
  let L := gaussianArrayPayload input
  let S := t + (d + 1).size + 16
  let B := (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) * 2 ^ ((t + 6) / 2)
  have ht : T ≤ 8 * S := gaussian_joined_parameter_bound d t
  have hn : 2 ^ k ≤ 2097152 * B := by
    simpa only [k, s, B, Nat.add_assoc, Nat.mul_assoc] using (gaussian_sqrt_grid_size d (t + 5)).2.2
  have hseventh : T ^ 7 ≤ 2097152 * S ^ 7 := by
    calc
      _ ≤ (8 * S) ^ 7 := Nat.pow_le_pow_left ht 7
      _ = _ := by ring
  have hprod := Nat.mul_le_mul hn hseventh
  have hfee := (gaussian_planned_scan_finite_certificate d t input hd hP).2.2.2.2.2
  change _ ≤ 2 ^ 144 * (L ^ 2 + 2 ^ k * T ^ 7) at hfee
  apply hfee.trans
  change 2 ^ 144 * (L ^ 2 + 2 ^ k * T ^ 7) ≤ 2 ^ 186 * (L ^ 2 + B * S ^ 7)
  norm_num only [Nat.reducePow]
  nlinarith only [hprod, Nat.zero_le (L ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
