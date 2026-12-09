import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlScans
set_option backward.isDefEq.respectTransparency false
/-! Old work lists and actual production counts discharge split control fees. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_controlled_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianControlledSplitCore a x B b).previous = gaussianAssemblySplitCore a x B b := by
  simp only [gaussianControlledSplitCore, gaussian_scan_split_setup_value,
    gaussian_scan_split_record_value, gaussianAssemblySplitCore]

private theorem control_exp_record (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExtendedIntegerExp a x B b).previous.value = gaussianCountedIntegerExp a x B b := by
  rw [gaussian_extended_integer_exp_previous, gaussian_loop_scan_integer_exp_value]

private theorem control_angle_pi (a b : ℕ) (y : ℤ) :
    (gaussianExtendedReducedAngle a y b).pi = gaussianCountedPi (b + y.natAbs.size + 2) := by
  rw [(gaussian_extended_reduced_angle_records a b y).1, gaussian_scan_pi_value]

private theorem control_angle_red (a b : ℕ) (y : ℤ) :
    (gaussianExtendedReducedAngle a y b).reduction =
      gaussianPhaseReduction a y (gaussianCountedPi (b + y.natAbs.size + 2)).value := by
  rw [(gaussian_extended_reduced_angle_records a b y).2.1, control_angle_pi]

private theorem control_exp_mass (a B b : ℕ) (x : GaussianDyadicScalar) :
    gaussianArithmeticMass (gaussianCountedIntegerExp a x B b).arithmetic ≤
      16 * (gaussianExpTerms B (b + 2) + gaussianExpScale B + 2) := by
  have h := gaussian_counted_integer_exp_correct a x B b
  dsimp only [gaussianArithmeticMass]
  rw [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.1, h.2.2.1]
  omega

private theorem control_pi_mass (K : ℕ) :
    gaussianArithmeticMass (gaussianCountedPi K).arithmetic ≤ 16 * (K + 8) := by
  have h := gaussian_counted_pi_correct K
  dsimp only [gaussianArithmeticMass]
  rw [h.2.1, h.2.2.1, h.2.2.2]
  omega

private theorem control_assembly_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    (gaussianScanSplitAssembly p b (gaussianCountedIntegerExp a (x.1, 0) B p).value
      (gaussianCountedIntegerExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)).value).value =
      gaussianSplitExp a x B b := by
  dsimp only
  rw [gaussian_scan_split_assembly_value]
  rfl

private theorem control_split_fee (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    let re := gaussianCountedIntegerExp a (x.1, 0) B p
    let ph := gaussianCountedIntegerExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)
    let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
    (gaussianControlledSplitCore a x B b).setupCharge = (gaussianScanSplitSetup B b).charge +
      (gaussianScanSplitRecord (gaussianSplitExp a x B b) re ph pi (gaussianPhaseReduction a x.2 pi.value)).charge := by
  simp only [gaussianControlledSplitCore, gaussian_scan_split_setup_value, control_exp_record,
    control_angle_pi, control_angle_red, (gaussian_extended_reduced_angle_records a (gaussianSplitPrecision B b) x.2).2.2.1,
    control_assembly_value]

/-- G289: no new caller-side numerical or counter-width assumptions. -/
theorem gaussian_controlled_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianControlledSplitCore a x B b
    r.previous = gaussianAssemblySplitCore a x B b ∧
    (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
      r.setupCharge ≤ 262144 * (W + gaussianSplitExpLoopSteps B b + gaussianSplitPrecision B b + x.2.natAbs.size + 64)) := by
  refine ⟨gaussian_controlled_split_previous a B b x, ?_⟩
  intro W hw
  let p := gaussianSplitPrecision B b
  let K := p + x.2.natAbs.size + 2
  let re := gaussianCountedIntegerExp a (x.1, 0) B p
  let ph := gaussianCountedIntegerExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)
  let pi := gaussianCountedPi K
  let red := gaussianPhaseReduction a x.2 pi.value
  let value := gaussianSplitExp a x B b
  let T := gaussianSplitExpLoopSteps B b
  obtain ⟨_hr, _h5, _h239, _hpi, hred, _hang, _hq, _hfin, hprod⟩ := hw
  have hv1 : value.1.natAbs.size ≤ W := hprod _ (by
    simp [value, gaussianSplitProductWork, gaussianShiftWork, gaussianSplitExp])
  have hv2 : value.2.natAbs.size ≤ W := hprod _ (by
    simp [value, gaussianSplitProductWork, gaussianShiftWork, gaussianSplitExp])
  have hpiValue : pi.value = gaussianIntegerPi K := (gaussian_counted_pi_correct K).1
  have hq : red.quotient.natAbs.size ≤ W := by
    dsimp only [red]; rw [hpiValue]
    exact hred _ (by simp [gaussianPhaseReductionWork, K, p])
  have hr : red.remainder.natAbs.size ≤ W := by
    dsimp only [red]; rw [hpiValue]
    exact hred _ (by simp [gaussianPhaseReductionWork, K, p])
  have hd : red.denominator.size ≤ W := by
    have h : (red.denominator : ℤ).natAbs.size ≤ W := by
      dsimp only [red]; rw [hpiValue]
      exact hred _ (by simp [gaussianPhaseReductionWork, K, p])
    simpa only [Int.natAbs_natCast] using h
  have hre := control_exp_mass a B p (x.1, 0)
  have hph := control_exp_mass (p + 3) 8 (p + 3) (0, gaussianReducedAngle a x.2 p)
  have hpm := control_pi_mass K
  change gaussianArithmeticMass pi.arithmetic ≤ 16 * (p + x.2.natAbs.size + 2 + 8) at hpm
  change gaussianArithmeticMass re.arithmetic ≤ 16 * (gaussianExpTerms B (p + 2) + gaussianExpScale B + 2) at hre
  change gaussianArithmeticMass ph.arithmetic ≤ 16 * (gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 2) at hph
  have ht : re.terms + ph.terms ≤ T := by
    dsimp only [re, ph, gaussianCountedIntegerExp, T, gaussianSplitExpLoopSteps, p]; omega
  have hmass : gaussianArithmeticMass re.arithmetic + gaussianArithmeticMass ph.arithmetic ≤ 16 * T := by
    change gaussianArithmeticMass re.arithmetic + gaussianArithmeticMass ph.arithmetic ≤
      16 * (gaussianExpTerms B (p + 2) + gaussianExpScale B + gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 4)
    omega
  have hs := (gaussian_scan_split_setup_certificate B b).2
  have hb : B + b ≤ p := by dsimp only [p, gaussianSplitPrecision]; omega
  have hf := (gaussian_scan_split_record_certificate value re ph pi red).2
  rw [control_split_fee]
  change (gaussianScanSplitSetup B b).charge + (gaussianScanSplitRecord value re ph pi red).charge ≤
    262144 * (W + T + p + x.2.natAbs.size + 64)
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
