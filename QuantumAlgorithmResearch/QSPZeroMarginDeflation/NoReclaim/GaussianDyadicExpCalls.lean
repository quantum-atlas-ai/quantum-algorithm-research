import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCallModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSquareScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpScanBounds
set_option backward.isDefEq.respectTransparency false
/-! Full scalar exponential erasure and declared scan fees. The old open-step
work predicate supplies endpoint bounds through proof-only bridges. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- Exact shared parameter values, including the initial written denominator. -/
theorem gaussian_scan_exp_parameters_value (a B b : ℕ) :
    (gaussianScanExpParameters a B b).squarings = gaussianExpScale B ∧
    (gaussianScanExpParameters a B b).terms = gaussianExpTerms B (b + 2) ∧
    (gaussianScanExpParameters a B b).denominator = 2 ^ (a + gaussianExpScale B) := by
  simp only [gaussianScanExpParameters, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_pow2_value, gaussianExpScale, gaussianExpTerms, two_mul, and_self]

/-- G252: preserve the entire scalar/cutoff/squaring/arithmetic record. -/
theorem gaussian_scan_integer_exp_value (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    (gaussianScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b := by
  simp only [gaussianScanIntegerExp, (gaussian_scan_exp_parameters_value a B b).1,
    (gaussian_scan_exp_parameters_value a B b).2.1, (gaussian_scan_exp_parameters_value a B b).2.2,
    gaussian_scan_exp_loop_value, gaussian_scan_square_loop_value, gaussian_scan_pow2_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_int_div_value, gaussianScanNatAdd,
    gaussianCountedIntegerExp, Nat.cast_pow, Nat.cast_ofNat]

private theorem exp_size_le (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

set_option maxHeartbeats 2000000 in
/-- Shared parameter setup has a linear declared scan allowance. This includes
writing the initial denominator; the bound is not a free parameter oracle. -/
theorem gaussian_scan_exp_parameters_charge (a B b : ℕ) :
    (gaussianScanExpParameters a B b).charge ≤
      512 * (a + B + b + gaussianExpTerms B (b + 2) + gaussianExpScale B + 32) := by
  generalize hnval : gaussianExpTerms B (b + 2) = n
  generalize hhval : gaussianExpScale B = h
  let K := a + B + b + n + h + 32
  have hK : 32 ≤ K := by dsimp [K]; omega
  have hn : n = b + 2 + (2 ^ h + 2 ^ h) + h + 3 := by
    rw [← hnval, gaussianExpTerms, hhval, two_mul]
  have hB : B.size ≤ K := (exp_size_le B).trans (by dsimp [K]; omega)
  have hB1 : (B + 1).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hss : ((B + 1).size).size ≤ K := (exp_size_le _).trans hB1
  have hh : h ≤ K := by dsimp [K]; omega
  have hhsize : h.size ≤ K := (exp_size_le _).trans hh
  have hscale : (2 ^ h).size ≤ K := by simp only [Nat.size_pow]; dsimp [K]; omega
  have hb : b.size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hb2 : (b + 2).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have htwice : (2 ^ h + 2 ^ h).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hf : (b + 2 + (2 ^ h + 2 ^ h)).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hg : (b + 2 + (2 ^ h + 2 ^ h) + h).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hnsize : (b + 2 + (2 ^ h + 2 ^ h) + h + 3).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have ha : a.size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hah : (a + h).size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have hahval : a + h ≤ K := by dsimp [K]; omega
  have hden : (2 ^ (a + h)).size ≤ K := by simp only [Nat.size_pow]; dsimp [K]; omega
  change (gaussianScanExpParameters a B b).charge ≤ 512 * K
  simp only [gaussianScanExpParameters, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_pow2_value]
  simp only [gaussianScanNatPow2]
  simp only [show (B + 1).size + 1 = h from hhval]
  rw [show (1 : ℕ).size = 1 by decide, show (2 : ℕ).size = 2 by decide,
    show (3 : ℕ).size = 2 by decide]
  linarith only [hB, hB1, hss, hh, hhsize, hscale, hb, hb2, htwice,
    hf, hg, hnsize, ha, hah, hahval, hden, hK]

private theorem exp_call_counters (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpIntegerRun x D n).multiplications = 8 * n ∧
    (gaussianExpIntegerRun x D n).additions = 4 * n := by
  induction n with
  | zero => simp [gaussianExpIntegerRun]
  | succ n ih =>
    change (gaussianExpIntegerRun x D n).multiplications + 8 = 8 * (n + 1) ∧
      (gaussianExpIntegerRun x D n).additions + 4 = 4 * (n + 1)
    rw [ih.1, ih.2]
    constructor <;> omega

set_option maxHeartbeats 2000000 in
/-- G253: the old strict-step audit pays for the complete scalar producer,
including parameter generation, finalization and every structural copy. -/
theorem gaussian_scan_integer_exp_certificate (a : ℕ) (x : GaussianDyadicScalar)
    (B b W : ℕ) (hw : GaussianExpWorkBounded a x B b W) :
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianScanIntegerExp a x B b).charge ≤
      268435456 * (n + h + 1) * (W + a + B + b + n + h + 32)^2 := by
  dsimp only
  generalize hnval : gaussianExpTerms B (b + 2) = n
  generalize hhval : gaussianExpScale B = h
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  let f : GaussianIntegerFraction := ⟨r.numerator, r.denominator⟩
  let q := gaussianIntegerSquareRun f h
  let K := W + a + B + b + n + h + 32
  have hn : 0 < n := by rw [← hnval]; dsimp [gaussianExpTerms]; omega
  have hh : 0 < h := by rw [← hhval]; dsimp [gaussianExpScale]; omega
  dsimp only [GaussianExpWorkBounded] at hw
  rw [hnval, hhval] at hw
  change (∀ i, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) ∧
    (∀ i, i < h → ∀ z ∈ gaussianIntegerSquareWork f i, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianIntegerExpWork a x B b, z.natAbs.size ≤ W) at hw
  have hK : 32 ≤ K := by dsimp [K]; omega
  have hKs : K ≤ K^2 := by nlinarith only [hK]
  have hnsize : n.size ≤ K := (exp_size_le n).trans (by dsimp [K]; omega)
  have hhsize : h.size ≤ K := (exp_size_le h).trans (by dsimp [K]; omega)
  have hn1 : (n + 1).size ≤ n + 1 := exp_size_le _
  have hh1 : (h + 1).size ≤ h + 1 := exp_size_le _
  have hloop := gaussian_scan_exp_loop_charge x D n _
    (gaussian_exp_open_audit_closed x D n W hn hw.1)
  have hloop' : (gaussianScanExpLoop x D n).charge ≤ 1048576 * (n + 1) * K^2 := by
    apply hloop.trans
    calc
      _ ≤ 65536 * (n + 1) * (4 * K)^2 := by
        gcongr
        dsimp [K]; omega
      _ = _ := by ring
  have hsquare := gaussian_scan_square_loop_charge f h _
    (gaussian_square_open_audit_closed f h W hh hw.2.1)
  have hsquare' : (gaussianScanSquareLoop f h).charge ≤ 524288 * (h + 1) * K^2 := by
    apply hsquare.trans
    calc
      _ ≤ 32768 * (h + 1) * (4 * K)^2 := by
        gcongr
        dsimp [K]; omega
      _ = _ := by ring
  have hx1 : x.1.natAbs.size ≤ W := hw.1 0 hn _ (by simp [gaussianExpIntegerWork])
  have hx2 : x.2.natAbs.size ≤ W := hw.1 0 hn _ (by simp [gaussianExpIntegerWork])
  have hfinal := hw.2.2
  dsimp only [gaussianIntegerExpWork, gaussianIntegerExpFraction] at hfinal
  rw [hnval, hhval] at hfinal
  change ∀ z ∈ [q.value.numerator.1, q.value.numerator.2, (q.value.denominator : ℤ),
    (2 : ℤ)^b, (2 : ℤ)^b * q.value.numerator.1, (2 : ℤ)^b * q.value.numerator.2,
    (2 : ℤ)^b * q.value.numerator.1 / (q.value.denominator : ℤ),
    (2 : ℤ)^b * q.value.numerator.2 / (q.value.denominator : ℤ)], z.natAbs.size ≤ W at hfinal
  have hq1 : q.value.numerator.1.natAbs.size ≤ W := hfinal _
    (by simp)
  have hq2 : q.value.numerator.2.natAbs.size ≤ W := hfinal _
    (by simp)
  have hqd : q.value.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hfinal (q.value.denominator : ℤ)
      (by simp)
  have hscale : ((2 : ℤ)^b).natAbs.size ≤ W := hfinal _ (by simp)
  have hl : ((2 : ℤ)^b * q.value.numerator.1).natAbs.size ≤ W := hfinal _
    (by simp)
  have hr : ((2 : ℤ)^b * q.value.numerator.2).natAbs.size ≤ W := hfinal _
    (by simp)
  have hre : ((2 : ℤ)^b * q.value.numerator.1 / (q.value.denominator : ℤ)).natAbs.size ≤ W :=
    hfinal _ (by simp)
  have him : ((2 : ℤ)^b * q.value.numerator.2 / (q.value.denominator : ℤ)).natAbs.size ≤ W :=
    hfinal _ (by simp)
  have intmul (u v : ℤ) (hu : u.natAbs.size ≤ W) (hv : v.natAbs.size ≤ W) :
      (gaussianScanIntMul u v).charge ≤ 512 * K^2 := by
    apply (gaussian_scan_int_mul_charge u v).trans
    have hWK : W + 1 ≤ K := by dsimp only [K]; omega
    have hwidth : u.natAbs.size + v.natAbs.size + 2 ≤ 2 * K := by
      linarith only [hu, hv, hWK]
    calc
      _ ≤ 128 * (2 * K)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 2)
      _ = _ := by ring
  have intdiv (u : ℤ) (hu : u.natAbs.size ≤ W) :
      (gaussianScanIntDiv u q.value.denominator).charge ≤ 512 * K^2 := by
    apply (gaussian_scan_int_div_charge u q.value.denominator).trans
    have hWK : W + 1 ≤ K := by dsimp only [K]; omega
    have hwidth : u.natAbs.size + q.value.denominator.size + 2 ≤ 2 * K := by
      linarith only [hu, hqd, hWK]
    calc
      _ ≤ 128 * (2 * K)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 2)
      _ = _ := by ring
  have c1 := intmul _ _ hscale hq1
  have c2 := intmul _ _ hscale hq2
  have c3 := intdiv _ hl
  have c4 := intdiv _ hr
  have rm : r.multiplications = 8 * n := (exp_call_counters x D n).1
  have ra : r.additions = 4 * n := (exp_call_counters x D n).2
  have qm : q.multiplications = 5 * h := (gaussian_square_run_counters f h).1
  have qa : q.additions = 2 * h := (gaussian_square_run_counters f h).2
  have rms : r.multiplications.size ≤ 8 * K := (exp_size_le _).trans (by rw [rm]; dsimp [K]; omega)
  have ras : r.additions.size ≤ 4 * K := (exp_size_le _).trans (by rw [ra]; dsimp [K]; omega)
  have qms : q.multiplications.size ≤ 5 * K := (exp_size_le _).trans (by rw [qm]; dsimp [K]; omega)
  have qas : q.additions.size ≤ 2 * K := (exp_size_le _).trans (by rw [qa]; dsimp [K]; omega)
  have ms : (r.multiplications + q.multiplications).size ≤ 8 * K :=
    (exp_size_le _).trans (by rw [rm, qm]; dsimp [K]; omega)
  have ms2 : (r.multiplications + q.multiplications + 2).size ≤ 8 * K :=
    (exp_size_le _).trans (by rw [rm, qm]; dsimp [K]; omega)
  have adds : (r.additions + q.additions).size ≤ 4 * K :=
    (exp_size_le _).trans (by rw [ra, qa]; dsimp [K]; omega)
  have asize : a.size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have Bsize : B.size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have bsize : b.size ≤ K := (exp_size_le _).trans (by dsimp [K]; omega)
  have bval : b ≤ K := by dsimp [K]; omega
  have scaleSize : (2^b : ℕ).size ≤ K := by rw [Nat.size_pow]; dsimp [K]; omega
  have linear :
      (b + b.size + 3) + ((2^b : ℕ).size + 1) +
      4 * (r.multiplications.size + q.multiplications.size + 2) +
      4 * ((r.multiplications + q.multiplications).size + (2 : ℕ).size + 2) +
      4 * (r.additions.size + q.additions.size + 2) +
      8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size +
        n.size + h.size +
        ((2 : ℤ)^b * q.value.numerator.1 / (q.value.denominator : ℤ)).natAbs.size +
        ((2 : ℤ)^b * q.value.numerator.2 / (q.value.denominator : ℤ)).natAbs.size +
        (r.multiplications + q.multiplications + 2).size +
        (r.additions + q.additions).size + 8) ≤ 512 * K := by
    rw [show (2 : ℕ).size = 2 by decide]
    have hWK : W ≤ K := by dsimp [K]; omega
    omega
  have cp := gaussian_scan_exp_parameters_charge a B b
  rw [hnval, hhval] at cp
  have cp' : (gaussianScanExpParameters a B b).charge ≤ 512 * K :=
    cp.trans (by dsimp [K]; omega)
  change (gaussianScanIntegerExp a x B b).charge ≤ 268435456 * (n + h + 1) * K^2
  simp only [gaussianScanIntegerExp, (gaussian_scan_exp_parameters_value a B b).1,
    (gaussian_scan_exp_parameters_value a B b).2.1,
    (gaussian_scan_exp_parameters_value a B b).2.2,
    hnval, hhval,
    gaussian_scan_exp_loop_value, gaussian_scan_square_loop_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, gaussianScanNatAdd,
    Nat.cast_pow, Nat.cast_ofNat]
  simp only [gaussianScanNatPow2]
  change (gaussianScanExpParameters a B b).charge +
    (gaussianScanExpLoop x D n).charge + (gaussianScanSquareLoop f h).charge +
    (b + b.size + 3) + ((2^b : ℕ).size + 1) +
    (gaussianScanIntMul ((2 : ℤ)^b) q.value.numerator.1).charge +
    (gaussianScanIntMul ((2 : ℤ)^b) q.value.numerator.2).charge +
    (gaussianScanIntDiv ((2 : ℤ)^b * q.value.numerator.1) q.value.denominator).charge +
    (gaussianScanIntDiv ((2 : ℤ)^b * q.value.numerator.2) q.value.denominator).charge +
    4 * (r.multiplications.size + q.multiplications.size + 2) +
    4 * ((r.multiplications + q.multiplications).size + (2 : ℕ).size + 2) +
    4 * (r.additions.size + q.additions.size + 2) +
    8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size +
      n.size + h.size +
      ((2 : ℤ)^b * q.value.numerator.1 / (q.value.denominator : ℤ)).natAbs.size +
      ((2 : ℤ)^b * q.value.numerator.2 / (q.value.denominator : ℤ)).natAbs.size +
      (r.multiplications + q.multiplications + 2).size +
      (r.additions + q.additions).size + 8) ≤ _
  have hextra : 0 ≤ (n + h) * K^2 := Nat.zero_le _
  nlinarith only [cp', hloop', hsquare', c1, c2, c3, c4, linear, hKs, hextra]

/-- G254: the unconditional existing data budget instantiates the complete
scalar scan theorem, retaining the original strict loop predicates. -/
theorem gaussian_scan_integer_exp_charge (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianScanIntegerExp a x B b).charge ≤ 268435456 * (n + h + 1) *
      (gaussianIntegerExpBits a x B b + a + B + b + n + h + 32)^2 :=
  gaussian_scan_integer_exp_certificate a x B b (gaussianIntegerExpBits a x B b)
    (gaussian_integer_exp_work_bits a x B b)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
