import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyPipeline
set_option backward.isDefEq.respectTransparency false
/-! Precision words and production counters are returned by paid calls. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem control_size (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem control_arithmetic_bits (r : GaussianFFTArithmetic) :
    gaussianArithmeticBits r ≤ gaussianArithmeticMass r := by
  have h1 := control_size r.multiplications
  have h2 := control_size r.additions
  have h3 := control_size r.divisions
  dsimp only [gaussianArithmeticBits, gaussianArithmeticMass]; omega

theorem gaussian_scan_arithmetic_add_value (x y : GaussianFFTArithmetic) :
    (gaussianScanArithmeticAdd x y).value = gaussianAddArithmetic x y := rfl

private theorem control_arithmetic_add_charge (x y : GaussianFFTArithmetic) :
    (gaussianScanArithmeticAdd x y).charge ≤ 64 * (gaussianArithmeticMass x + gaussianArithmeticMass y + 8) := by
  have hx := control_arithmetic_bits x
  have hy := control_arithmetic_bits y
  have ho := control_arithmetic_bits (gaussianAddArithmetic x y)
  dsimp only [gaussianScanArithmeticAdd, gaussianScanNatAdd]
  dsimp only [gaussianArithmeticBits, gaussianArithmeticMass, gaussianAddArithmetic] at hx hy ho ⊢
  omega

theorem gaussian_scan_split_setup_value (B b : ℕ) :
    (gaussianScanSplitSetup B b).value = (gaussianSplitPrecision B b, gaussianSplitPrecision B b + 3) := by
  simp only [gaussianScanSplitSetup, gaussianScanNatAdd, gaussianSplitPrecision, two_mul]

/-- G287: the actual parameter program supplies both precisions. -/
theorem gaussian_scan_split_setup_certificate (B b : ℕ) :
    (gaussianScanSplitSetup B b).value = (gaussianSplitPrecision B b, gaussianSplitPrecision B b + 3) ∧
    (gaussianScanSplitSetup B b).charge ≤ 256 * (B + b + 16) := by
  refine ⟨gaussian_scan_split_setup_value B b, ?_⟩
  have hB := control_size B
  have hb := control_size b
  have h2 := control_size (B + B)
  have hbase := control_size (b + (B + B))
  have hp := control_size (b + (B + B) + 4)
  have hphase := control_size (b + (B + B) + 4 + 3)
  simp only [gaussianScanSplitSetup, gaussianScanNatAdd]
  norm_num only [show (4 : ℕ).size = 3 by decide, show (3 : ℕ).size = 2 by decide]
  omega

theorem gaussian_scan_split_record_value (value : GaussianDyadicScalar) (re ph : GaussianCountedExpResult)
    (pi : GaussianCountedPi) (red : GaussianPhaseReduction) :
    (gaussianScanSplitRecord value re ph pi red).value =
      ⟨value, gaussianAddArithmetic (gaussianAddArithmetic re.arithmetic
        (gaussianAddArithmetic ph.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
        re.terms, ph.terms, pi.arithmetic.additions - 1, red, 1⟩ := rfl

private theorem control_mass_add (x y : GaussianFFTArithmetic) :
    gaussianArithmeticMass (gaussianAddArithmetic x y) = gaussianArithmeticMass x + gaussianArithmeticMass y := by
  dsimp only [gaussianArithmeticMass, gaussianAddArithmetic]; omega

/-- G288: complete returned production record, including pi-term subtraction. -/
theorem gaussian_scan_split_record_certificate (value : GaussianDyadicScalar) (re ph : GaussianCountedExpResult)
    (pi : GaussianCountedPi) (red : GaussianPhaseReduction) :
    let r := gaussianScanSplitRecord value re ph pi red
    r.value = ⟨value, gaussianAddArithmetic (gaussianAddArithmetic re.arithmetic
      (gaussianAddArithmetic ph.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
      re.terms, ph.terms, pi.arithmetic.additions - 1, red, 1⟩ ∧
    r.charge ≤ 2048 * (gaussianArithmeticMass re.arithmetic + gaussianArithmeticMass ph.arithmetic +
      gaussianArithmeticMass pi.arithmetic + re.terms + ph.terms + value.1.natAbs.size + value.2.natAbs.size +
      red.quotient.natAbs.size + red.remainder.natAbs.size + red.denominator.size + 16) := by
  refine ⟨rfl, ?_⟩
  let mid := gaussianAddArithmetic ph.arithmetic pi.arithmetic
  let both := gaussianAddArithmetic re.arithmetic mid
  let out := gaussianAddArithmetic both ⟨8, 2, 6⟩
  have h1 := control_arithmetic_add_charge ph.arithmetic pi.arithmetic
  have h2 := control_arithmetic_add_charge re.arithmetic mid
  have h3 := control_arithmetic_add_charge both ⟨8, 2, 6⟩
  have hout := control_arithmetic_bits out
  have hm : gaussianArithmeticMass mid = gaussianArithmeticMass ph.arithmetic + gaussianArithmeticMass pi.arithmetic := control_mass_add _ _
  have hb : gaussianArithmeticMass both = gaussianArithmeticMass re.arithmetic + gaussianArithmeticMass mid := control_mass_add _ _
  have ho : gaussianArithmeticMass out = gaussianArithmeticMass both + 16 := control_mass_add _ _
  have ht1 := control_size re.terms
  have ht2 := control_size ph.terms
  have ht3 := control_size (pi.arithmetic.additions - 1)
  have hpa := control_size pi.arithmetic.additions
  have hpam : pi.arithmetic.additions ≤ gaussianArithmeticMass pi.arithmetic := by
    dsimp only [gaussianArithmeticMass]; omega
  change (gaussianScanSplitRecord value re ph pi red).charge ≤ _
  simp only [gaussianScanSplitRecord, gaussian_scan_arithmetic_add_value, gaussianScanNatSub]
  change (gaussianScanArithmeticAdd ph.arithmetic pi.arithmetic).charge +
    (gaussianScanArithmeticAdd re.arithmetic mid).charge + (gaussianScanArithmeticAdd both ⟨8, 2, 6⟩).charge +
    4 * (pi.arithmetic.additions.size + (1 : ℕ).size + 2) +
    8 * (value.1.natAbs.size + value.2.natAbs.size + gaussianArithmeticBits out + re.terms.size + ph.terms.size +
      (pi.arithmetic.additions - 1).size + red.quotient.natAbs.size + red.remainder.natAbs.size + red.denominator.size + 16) ≤ _
  change (gaussianScanArithmeticAdd both ⟨8, 2, 6⟩).charge ≤ 64 * (gaussianArithmeticMass both + 16 + 8) at h3
  norm_num only [show (1 : ℕ).size = 1 by decide]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
