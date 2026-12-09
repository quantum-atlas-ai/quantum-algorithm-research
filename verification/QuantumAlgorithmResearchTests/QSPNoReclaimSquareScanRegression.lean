import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSquareScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimSquareScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G246: the literal whole-record contract, including both old counters.
example : ∀ (x : GaussianIntegerFraction) (h : ℕ),
    (gaussianScanSquareLoop x h).value = gaussianIntegerSquareRun x h :=
  gaussian_scan_square_loop_value
#print axioms gaussian_scan_square_loop_value

-- G247: no index-width assumption is hidden in the numerical work audit.
example : ∀ (x : GaussianIntegerFraction) (h W : ℕ),
    (∀ i : ℕ, i ≤ h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) →
    (gaussianScanSquareLoop x h).charge ≤
      32768 * (h + 1) * (W + (h + 1).size + 16)^2 :=
  gaussian_scan_square_loop_charge
#print axioms gaussian_scan_square_loop_charge

-- Direct kernel reduction of the executed binary products, with a negative,
-- non-real numerator. Four products retain the sign of the imaginary part.
example :
    let r := (gaussianScanSquareLoop ⟨(-2, 3), 5⟩ 1).value
    r.value.numerator = (-5, -12) ∧ r.value.denominator = 25 ∧
      r.multiplications = 5 ∧ r.additions = 2 := by decide

-- A second square exercises recursive state and both paid counters.
example : (gaussianScanSquareLoop ⟨(-2, 3), 5⟩ 2).value =
    ⟨⟨(-119, 120), 625⟩, 10, 4⟩ := by
  rw [gaussian_scan_square_loop_value]
  rfl

-- Zero denominators remain total, including a negative real numerator.
example :
    let r := (gaussianScanSquareLoop ⟨(-3, 0), 0⟩ 2).value
    r.value.numerator = (81, 0) ∧ r.value.denominator = 0 ∧
      r.multiplications = 10 ∧ r.additions = 4 := by decide

-- At h=0 every input field survives and its read/write scans are still paid.
example (x : GaussianIntegerFraction) :
    (gaussianScanSquareLoop x 0).value = ⟨x, 0, 0⟩ := rfl
example (x : GaussianIntegerFraction) :
    (gaussianScanSquareLoop x 0).charge =
      8 * (x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 16) := rfl
example : (gaussianScanSquareLoop ⟨(-2, 3), 5⟩ 0).charge = 184 := by decide
example : (gaussianScanSquareLoop ⟨(0, 0), 0⟩ 0).charge = 128 := by decide

-- An actual audited complex-input instance of the charge theorem at h=0.
example : (gaussianScanSquareLoop ⟨(-2, 3), 5⟩ 0).charge ≤
    32768 * (0 + 1) * (5 + (0 + 1 : ℕ).size + 16)^2 := by
  apply gaussian_scan_square_loop_charge
  intro i hi z hz
  have hi0 : i = 0 := by omega
  subst i
  simp only [gaussianIntegerSquareWork, gaussianIntegerSquareRun, gaussianIntegerMul,
    List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
    subst z <;> decide

-- The structural width is necessary even when all numerical data are zero.
example (h : ℕ) :
    (gaussianScanSquareLoop ⟨(0, 0), 0⟩ h).value.multiplications = 5 * h ∧
    (gaussianScanSquareLoop ⟨(0, 0), 0⟩ h).value.additions = 2 * h := by
  rw [gaussian_scan_square_loop_value]
  exact gaussian_square_run_counters _ h

end Qatlib.Tests.QSPNoReclaimSquareScanRegression
