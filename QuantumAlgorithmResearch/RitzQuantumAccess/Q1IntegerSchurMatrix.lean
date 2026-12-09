import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerR
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchur
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Actual integer Schur assembly over a shared positive denominator

The fixed-degree binary forming program represents the same rounded Schur
block and retains linear precision word sizes. Its scan ledger includes all
forming primitives and each output sign bit; scalar producers and the finite
integer inverse remain separate algorithms.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem q1_integer_schur_matrix_value (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ) :
    let Q := (2:ℤ)^q
    let P := p₁+p₂
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    R.denominator = Q^3*P ∧
      R.entries = !![(p₁+m₂)*Q^2*P+p₁*p₂*n₂^2, -(p₁*p₂*n₁*n₂), p₁*n₁*Q*P;
        -(p₁*p₂*n₁*n₂), (m₁+p₂)*Q^2*P+p₁*p₂*n₁^2, p₂*n₂*Q*P;
        p₁*n₁*Q*P, p₂*n₂*Q*P,
          (m₁+m₂)*Q^2*P+(p₁*n₁^2+p₂*n₂^2)*P] := by
  simp only [q1IntegerSchurMatrixScan,gaussianScanIntAdd,gaussianScanIntNeg,
    gaussianScanNatCast,gaussian_scan_int_mul_value,gaussian_scan_pow2_value,
    Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · ring
  · congr 4 <;> ring

private theorem integer_ratio_complex (x y : ℤ) :
    (1/(y:ℂ))*(x:ℂ)=(((x:ℝ)/(y:ℝ):ℝ):ℂ) := by
  push_cast
  ring

/-- Actual integer assembly represents the same real coarse-elimination block. -/
theorem q1_integer_schur_matrix_representation (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hP : 0 < p₁+p₂) :
    let Q := (2:ℝ)^q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock ((p₁:ℝ)/Q) ((p₂:ℝ)/Q) ((n₁:ℝ)/Q) ((n₂:ℝ)/Q)
      ((m₁:ℝ)/Q) ((m₂:ℝ)/Q)
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    0 < R.denominator ∧
      (1/(R.denominator:ℂ)) • (fun i j => (R.entries i j:ℂ)) = S := by
  obtain ⟨hH,hM⟩ := q1_integer_schur_matrix_value p₁ p₂ n₁ n₂ m₁ m₂ q
  dsimp only at hH hM ⊢
  have hQz : (0:ℤ)<(2:ℤ)^q := by positivity
  have hHr : 0 < (q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q).denominator := by
    rw [hH]
    exact mul_pos (pow_pos hQz 3) hP
  refine ⟨hHr,?_⟩
  ext i j
  change (1/((q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q).denominator:ℂ))*
    ((q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q).entries i j:ℂ) = _
  rw [integer_ratio_complex,hH,hM]
  have hQr : (0:ℝ)<(2:ℝ)^q := by positivity
  have hPr : (0:ℝ)<(p₁:ℝ)+(p₂:ℝ) := by exact_mod_cast hP
  have hT : (p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q ≠ 0 := by
    rw [←add_div]
    exact (div_pos hPr hQr).ne'
  have h00 : (((p₁+m₂)*((2:ℤ)^q)^2*(p₁+p₂)+p₁*p₂*n₂^2:ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      (p₁:ℝ)/(2:ℝ)^q+((m₂:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q)^2)-((p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q))^2/((p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
    all_goals ring
  have h01 : ((-(p₁*p₂*n₁*n₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      -((p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q))*((p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q))/((p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h02 : ((p₁*n₁*(2:ℤ)^q*(p₁+p₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q)) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h10 : ((-(p₁*p₂*n₁*n₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      -((p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q))*((p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q))/((p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h11 : (((m₁+p₂)*((2:ℤ)^q)^2*(p₁+p₂)+p₁*p₂*n₁^2:ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((m₁:ℝ)/(2:ℝ)^q+(p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q)^2)+(p₂:ℝ)/(2:ℝ)^q-((p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q))^2/((p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
    all_goals ring
  have h12 : ((p₂*n₂*(2:ℤ)^q*(p₁+p₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q)) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h20 : ((p₁*n₁*(2:ℤ)^q*(p₁+p₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q)) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h21 : ((p₂*n₂*(2:ℤ)^q*(p₁+p₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q)) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
  have h22 : (((m₁+m₂)*((2:ℤ)^q)^2*(p₁+p₂)+(p₁*n₁^2+p₂*n₂^2)*(p₁+p₂):ℤ):ℝ)/((((2:ℤ)^q)^3*(p₁+p₂):ℤ):ℝ) =
      ((m₁:ℝ)/(2:ℝ)^q+(p₁:ℝ)/(2:ℝ)^q*((n₁:ℝ)/(2:ℝ)^q)^2)+((m₂:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q*((n₂:ℝ)/(2:ℝ)^q)^2) := by
    push_cast
    field_simp [hQr.ne',hPr.ne',hT]
    all_goals ring
  fin_cases i <;> fin_cases j
  · exact congrArg (fun x:ℝ => (x:ℂ)) h00
  · exact congrArg (fun x:ℝ => (x:ℂ)) h01
  · exact congrArg (fun x:ℝ => (x:ℂ)) h02
  · exact congrArg (fun x:ℝ => (x:ℂ)) h10
  · exact congrArg (fun x:ℝ => (x:ℂ)) h11
  · exact congrArg (fun x:ℝ => (x:ℂ)) h12
  · exact congrArg (fun x:ℝ => (x:ℂ)) h20
  · exact congrArg (fun x:ℝ => (x:ℂ)) h21
  · exact congrArg (fun x:ℝ => (x:ℂ)) h22


private theorem schur_abs_mul {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem schur_abs_add {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a+b| ≤ A+B := (abs_add_le a b).trans (add_le_add ha hb)

private theorem schur_int_word {x : ℤ} (e : ℕ) (hx : |x| < (2:ℤ)^e) :
    x.natAbs.size ≤ e := by
  apply Nat.size_le.mpr
  rw [←Int.natCast_natAbs] at hx
  exact_mod_cast hx

private theorem schur_scalar_caps (p₁ p₂ n₁ n₂ m₁ m₂ Q : ℤ) (hQ : 0 < Q)
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3*Q) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3*Q)
    (hn₁ : |n₁| ≤ 2*Q) (hn₂ : |n₂| ≤ 2*Q)
    (hm₁ : 3*Q ≤ m₁ ∧ m₁ ≤ 12*Q) (hm₂ : 3*Q ≤ m₂ ∧ m₂ ≤ 12*Q) :
    |Q^3*(p₁+p₂)| ≤ 6*Q^4 ∧
    |(p₁+m₂)*Q^2*(p₁+p₂)+p₁*p₂*n₂^2| ≤ 288*Q^4 ∧
    |(m₁+p₂)*Q^2*(p₁+p₂)+p₁*p₂*n₁^2| ≤ 288*Q^4 ∧
    |p₁*p₂*n₁*n₂| ≤ 288*Q^4 ∧
    |p₁*n₁*Q*(p₁+p₂)| ≤ 288*Q^4 ∧
    |p₂*n₂*Q*(p₁+p₂)| ≤ 288*Q^4 ∧
    |(m₁+m₂)*Q^2*(p₁+p₂)+(p₁*n₁^2+p₂*n₂^2)*(p₁+p₂)| ≤ 288*Q^4 := by
  have hp₁a : |p₁| ≤ 3*Q := by rw [abs_of_nonneg hp₁.1]; exact hp₁.2
  have hp₂a : |p₂| ≤ 3*Q := by rw [abs_of_nonneg hp₂.1]; exact hp₂.2
  have hm₁a : |m₁| ≤ 12*Q := by rw [abs_of_nonneg (by linarith [hm₁.1])]; exact hm₁.2
  have hm₂a : |m₂| ≤ 12*Q := by rw [abs_of_nonneg (by linarith [hm₂.1])]; exact hm₂.2
  have hP : |p₁+p₂| ≤ 6*Q := by
    have h := schur_abs_add hp₁a hp₂a
    nlinarith only [h]
  have hA₀ : |p₁+m₂| ≤ 15*Q := by
    have h := schur_abs_add hp₁a hm₂a
    nlinarith only [h]
  have hA₁ : |m₁+p₂| ≤ 15*Q := by
    have h := schur_abs_add hm₁a hp₂a
    nlinarith only [h]
  have hA₂ : |m₁+m₂| ≤ 24*Q := by
    have h := schur_abs_add hm₁a hm₂a
    nlinarith only [h]
  have hQ₁ : |Q| ≤ Q := by rw [abs_of_pos hQ]
  have hQ₂ : |Q^2| ≤ Q^2 := by rw [abs_of_nonneg (sq_nonneg Q)]
  have hQ₃ : |Q^3| ≤ Q^3 := by rw [abs_of_pos (pow_pos hQ 3)]
  have hQ₄ : 0 ≤ Q^4 := (pow_pos hQ 4).le
  have hPP : |p₁*p₂| ≤ 9*Q^2 := by
    have h := schur_abs_mul hp₁a hp₂a
    nlinarith only [h]
  have hNN : |n₁*n₂| ≤ 4*Q^2 := by
    have h := schur_abs_mul hn₁ hn₂
    nlinarith only [h]
  have hN₁ : |n₁^2| ≤ 4*Q^2 := by
    have h := schur_abs_mul hn₁ hn₁
    rw [←pow_two] at h
    nlinarith only [h]
  have hN₂ : |n₂^2| ≤ 4*Q^2 := by
    have h := schur_abs_mul hn₂ hn₂
    rw [←pow_two] at h
    nlinarith only [h]
  have hC : |Q^2*(p₁+p₂)| ≤ 6*Q^3 := by
    have h := schur_abs_mul hQ₂ hP
    nlinarith only [h]
  have hQP : |Q*(p₁+p₂)| ≤ 6*Q^2 := by
    have h := schur_abs_mul hQ₁ hP
    nlinarith only [h]
  have hH : |Q^3*(p₁+p₂)| ≤ 6*Q^4 := by
    have h := schur_abs_mul hQ₃ hP
    nlinarith only [h]
  have h00 : |(p₁+m₂)*Q^2*(p₁+p₂)+p₁*p₂*n₂^2| ≤ 288*Q^4 := by
    have h := schur_abs_add (schur_abs_mul hA₀ hC) (schur_abs_mul hPP hN₂)
    rw [←mul_assoc] at h
    nlinarith only [h,hQ₄]
  have h11 : |(m₁+p₂)*Q^2*(p₁+p₂)+p₁*p₂*n₁^2| ≤ 288*Q^4 := by
    have h := schur_abs_add (schur_abs_mul hA₁ hC) (schur_abs_mul hPP hN₁)
    rw [←mul_assoc] at h
    nlinarith only [h,hQ₄]
  have h01 : |p₁*p₂*n₁*n₂| ≤ 288*Q^4 := by
    have h := schur_abs_mul hPP hNN
    rw [←mul_assoc] at h
    nlinarith only [h,hQ₄]
  have hp₁n : |p₁*n₁| ≤ 6*Q^2 := by
    have h := schur_abs_mul hp₁a hn₁
    nlinarith only [h]
  have hp₂n : |p₂*n₂| ≤ 6*Q^2 := by
    have h := schur_abs_mul hp₂a hn₂
    nlinarith only [h]
  have h02 : |p₁*n₁*Q*(p₁+p₂)| ≤ 288*Q^4 := by
    have h := schur_abs_mul hp₁n hQP
    rw [←mul_assoc] at h
    nlinarith only [h,hQ₄]
  have h12 : |p₂*n₂*Q*(p₁+p₂)| ≤ 288*Q^4 := by
    have h := schur_abs_mul hp₂n hQP
    rw [←mul_assoc] at h
    nlinarith only [h,hQ₄]
  have hE : |p₁*n₁^2+p₂*n₂^2| ≤ 24*Q^3 := by
    have h := schur_abs_add (schur_abs_mul hp₁a hN₁) (schur_abs_mul hp₂a hN₂)
    nlinarith only [h]
  have h22 : |(m₁+m₂)*Q^2*(p₁+p₂)+(p₁*n₁^2+p₂*n₂^2)*(p₁+p₂)| ≤ 288*Q^4 := by
    have h := schur_abs_add (schur_abs_mul hA₂ hC) (schur_abs_mul hE hP)
    rw [←mul_assoc] at h
    nlinarith only [h]
  exact ⟨hH,h00,h11,h01,h02,h12,h22⟩

/-- Fixed-degree integer forming retains linear precision word lengths. -/
theorem q1_integer_schur_matrix_words (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3*(2:ℤ)^q) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3*(2:ℤ)^q)
    (hn₁ : |n₁| ≤ 2*(2:ℤ)^q) (hn₂ : |n₂| ≤ 2*(2:ℤ)^q)
    (hm₁ : 3*(2:ℤ)^q ≤ m₁ ∧ m₁ ≤ 12*(2:ℤ)^q)
    (hm₂ : 3*(2:ℤ)^q ≤ m₂ ∧ m₂ ≤ 12*(2:ℤ)^q) :
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    R.denominator.natAbs.size ≤ 4*q+3 ∧
      ∀ i j, (R.entries i j).natAbs.size ≤ 4*q+9 := by
  let Q := (2:ℤ)^q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨hH,h00,h11,h01,h02,h12,h22⟩ :=
    schur_scalar_caps p₁ p₂ n₁ n₂ m₁ m₂ Q hQ hp₁ hp₂ hn₁ hn₂ hm₁ hm₂
  have hQ₄ : 0 < Q^4 := pow_pos hQ 4
  have heH : (2:ℤ)^(4*q+3)=8*Q^4 := by
    dsimp [Q]
    rw [pow_add,show 4*q=q*4 by omega,pow_mul]
    norm_num
    ring
  have heM : (2:ℤ)^(4*q+9)=512*Q^4 := by
    dsimp [Q]
    rw [pow_add,show 4*q=q*4 by omega,pow_mul]
    norm_num
    ring
  have hwH : (Q^3*(p₁+p₂)).natAbs.size ≤ 4*q+3 := by
    apply schur_int_word
    rw [heH]
    nlinarith only [hH,hQ₄]
  have hw (x : ℤ) (hx : |x| ≤ 288*Q^4) : x.natAbs.size ≤ 4*q+9 := by
    apply schur_int_word
    rw [heM]
    nlinarith only [hx,hQ₄]
  obtain ⟨hvH,hvM⟩ := q1_integer_schur_matrix_value p₁ p₂ n₁ n₂ m₁ m₂ q
  dsimp only at hvH hvM ⊢
  rw [hvH]
  refine ⟨hwH,?_⟩
  intro i j
  rw [hvM]
  fin_cases i <;> fin_cases j
  · exact hw _ h00
  · apply hw
    change |-(p₁*p₂*n₁*n₂)| ≤ 288*Q^4
    simpa only [abs_neg] using h01
  · exact hw _ h02
  · apply hw
    change |-(p₁*p₂*n₁*n₂)| ≤ 288*Q^4
    simpa only [abs_neg] using h01
  · exact hw _ h11
  · exact hw _ h12
  · exact hw _ h02
  · exact hw _ h12
  · exact hw _ h22

private theorem schur_scan_mul_fee (x y : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4*W) (hy : y.natAbs.size ≤ 4*W) :
    (gaussianScanIntMul x y).charge ≤ 12800*W^2 := by
  have hs : x.natAbs.size+y.natAbs.size+2 ≤ 10*W := by omega
  have h := (gaussian_scan_int_mul_charge x y).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
  convert h using 1; ring

private theorem schur_scan_add_fee (x y : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4*W) (hy : y.natAbs.size ≤ 4*W) :
    (gaussianScanIntAdd x y).charge ≤ 64*W := by
  dsimp only [gaussianScanIntAdd]
  omega

private theorem schur_scan_neg_fee (x : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4*W) :
    (gaussianScanIntNeg x).charge ≤ 64*W := by
  dsimp only [gaussianScanIntNeg]
  omega

/-- Every primitive and output copy in the same integer forming run is charged. -/
theorem q1_integer_schur_matrix_charge (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hwords : ∀ z ∈ [p₁,p₂,n₁,n₂,m₁,m₂], z.natAbs.size ≤ q+4) :
    (q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q).charge ≤ 1048576*(q+8)^2 := by
  let W := q+8
  let Q := (2:ℤ)^q
  have hW : 8 ≤ W := by dsimp [W]; omega
  have hW1 : 1 ≤ W := by omega
  have hsQ : Q.natAbs.size ≤ q+1 := by dsimp [Q]; simp [Int.natAbs_pow,Nat.size_pow]
  have hs0 : p₁.natAbs.size ≤ q+4 := hwords p₁ (by simp)
  have hs1 : p₂.natAbs.size ≤ q+4 := hwords p₂ (by simp)
  have hs2 : n₁.natAbs.size ≤ q+4 := hwords n₁ (by simp)
  have hs3 : n₂.natAbs.size ≤ q+4 := hwords n₂ (by simp)
  have hs4 : m₁.natAbs.size ≤ q+4 := hwords m₁ (by simp)
  have hs5 : m₂.natAbs.size ≤ q+4 := hwords m₂ (by simp)
  let v_P : ℤ := p₁+p₂
  have hs_P : v_P.natAbs.size ≤ q+5 := by
    dsimp only [v_P]
    have h := gaussian_integer_add_bits p₁ p₂ (q+4) (q+4) hs0 hs1
    omega
  let v_Q2 : ℤ := Q*Q
  have hs_Q2 : v_Q2.natAbs.size ≤ 2*q+2 := by
    dsimp only [v_Q2]
    have h := gaussian_integer_mul_bits Q Q (q+1) (q+1) hsQ hsQ
    omega
  let v_Q3 : ℤ := v_Q2*Q
  have hs_Q3 : v_Q3.natAbs.size ≤ 3*q+3 := by
    dsimp only [v_Q3]
    have h := gaussian_integer_mul_bits v_Q2 Q (2*q+2) (q+1) hs_Q2 hsQ
    omega
  let v_H : ℤ := v_Q3*v_P
  have hs_H : v_H.natAbs.size ≤ 4*q+8 := by
    dsimp only [v_H]
    have h := gaussian_integer_mul_bits v_Q3 v_P (3*q+3) (q+5) hs_Q3 hs_P
    omega
  let v_r1sq : ℤ := n₁*n₁
  have hs_r1sq : v_r1sq.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_r1sq]
    have h := gaussian_integer_mul_bits n₁ n₁ (q+4) (q+4) hs2 hs2
    omega
  let v_r2sq : ℤ := n₂*n₂
  have hs_r2sq : v_r2sq.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_r2sq]
    have h := gaussian_integer_mul_bits n₂ n₂ (q+4) (q+4) hs3 hs3
    omega
  let v_pp : ℤ := p₁*p₂
  have hs_pp : v_pp.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_pp]
    have h := gaussian_integer_mul_bits p₁ p₂ (q+4) (q+4) hs0 hs1
    omega
  let v_nn : ℤ := n₁*n₂
  have hs_nn : v_nn.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_nn]
    have h := gaussian_integer_mul_bits n₁ n₂ (q+4) (q+4) hs2 hs3
    omega
  let v_common : ℤ := v_Q2*v_P
  have hs_common : v_common.natAbs.size ≤ 3*q+7 := by
    dsimp only [v_common]
    have h := gaussian_integer_mul_bits v_Q2 v_P (2*q+2) (q+5) hs_Q2 hs_P
    omega
  let v_a0 : ℤ := p₁+m₂
  have hs_a0 : v_a0.natAbs.size ≤ q+5 := by
    dsimp only [v_a0]
    have h := gaussian_integer_add_bits p₁ m₂ (q+4) (q+4) hs0 hs5
    omega
  let v_a1 : ℤ := m₁+p₂
  have hs_a1 : v_a1.natAbs.size ≤ q+5 := by
    dsimp only [v_a1]
    have h := gaussian_integer_add_bits m₁ p₂ (q+4) (q+4) hs4 hs1
    omega
  let v_a2 : ℤ := m₁+m₂
  have hs_a2 : v_a2.natAbs.size ≤ q+5 := by
    dsimp only [v_a2]
    have h := gaussian_integer_add_bits m₁ m₂ (q+4) (q+4) hs4 hs5
    omega
  let v_b00 : ℤ := v_a0*v_common
  have hs_b00 : v_b00.natAbs.size ≤ 4*q+12 := by
    dsimp only [v_b00]
    have h := gaussian_integer_mul_bits v_a0 v_common (q+5) (3*q+7) hs_a0 hs_common
    omega
  let v_b11 : ℤ := v_a1*v_common
  have hs_b11 : v_b11.natAbs.size ≤ 4*q+12 := by
    dsimp only [v_b11]
    have h := gaussian_integer_mul_bits v_a1 v_common (q+5) (3*q+7) hs_a1 hs_common
    omega
  let v_b22 : ℤ := v_a2*v_common
  have hs_b22 : v_b22.natAbs.size ≤ 4*q+12 := by
    dsimp only [v_b22]
    have h := gaussian_integer_mul_bits v_a2 v_common (q+5) (3*q+7) hs_a2 hs_common
    omega
  let v_c00 : ℤ := v_pp*v_r2sq
  have hs_c00 : v_c00.natAbs.size ≤ 4*q+16 := by
    dsimp only [v_c00]
    have h := gaussian_integer_mul_bits v_pp v_r2sq (2*q+8) (2*q+8) hs_pp hs_r2sq
    omega
  let v_c11 : ℤ := v_pp*v_r1sq
  have hs_c11 : v_c11.natAbs.size ≤ 4*q+16 := by
    dsimp only [v_c11]
    have h := gaussian_integer_mul_bits v_pp v_r1sq (2*q+8) (2*q+8) hs_pp hs_r1sq
    omega
  let v_e1 : ℤ := p₁*v_r1sq
  have hs_e1 : v_e1.natAbs.size ≤ 3*q+12 := by
    dsimp only [v_e1]
    have h := gaussian_integer_mul_bits p₁ v_r1sq (q+4) (2*q+8) hs0 hs_r1sq
    omega
  let v_e2 : ℤ := p₂*v_r2sq
  have hs_e2 : v_e2.natAbs.size ≤ 3*q+12 := by
    dsimp only [v_e2]
    have h := gaussian_integer_mul_bits p₂ v_r2sq (q+4) (2*q+8) hs1 hs_r2sq
    omega
  let v_esum : ℤ := v_e1+v_e2
  have hs_esum : v_esum.natAbs.size ≤ 3*q+13 := by
    dsimp only [v_esum]
    have h := gaussian_integer_add_bits v_e1 v_e2 (3*q+12) (3*q+12) hs_e1 hs_e2
    omega
  let v_c22 : ℤ := v_esum*v_P
  have hs_c22 : v_c22.natAbs.size ≤ 4*q+18 := by
    dsimp only [v_c22]
    have h := gaussian_integer_mul_bits v_esum v_P (3*q+13) (q+5) hs_esum hs_P
    omega
  let v_M00 : ℤ := v_b00+v_c00
  have hs_M00 : v_M00.natAbs.size ≤ 4*q+17 := by
    dsimp only [v_M00]
    have h := gaussian_integer_add_bits v_b00 v_c00 (4*q+12) (4*q+16) hs_b00 hs_c00
    omega
  let v_M11 : ℤ := v_b11+v_c11
  have hs_M11 : v_M11.natAbs.size ≤ 4*q+17 := by
    dsimp only [v_M11]
    have h := gaussian_integer_add_bits v_b11 v_c11 (4*q+12) (4*q+16) hs_b11 hs_c11
    omega
  let v_M22 : ℤ := v_b22+v_c22
  have hs_M22 : v_M22.natAbs.size ≤ 4*q+19 := by
    dsimp only [v_M22]
    have h := gaussian_integer_add_bits v_b22 v_c22 (4*q+12) (4*q+18) hs_b22 hs_c22
    omega
  let v_t01 : ℤ := v_pp*v_nn
  have hs_t01 : v_t01.natAbs.size ≤ 4*q+16 := by
    dsimp only [v_t01]
    have h := gaussian_integer_mul_bits v_pp v_nn (2*q+8) (2*q+8) hs_pp hs_nn
    omega
  let v_M01 : ℤ := -v_t01
  have hs_M01 : v_M01.natAbs.size ≤ 4*q+16 := by
    dsimp only [v_M01]
    simpa only [Int.natAbs_neg] using hs_t01
  let v_pn1 : ℤ := p₁*n₁
  have hs_pn1 : v_pn1.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_pn1]
    have h := gaussian_integer_mul_bits p₁ n₁ (q+4) (q+4) hs0 hs2
    omega
  let v_pn2 : ℤ := p₂*n₂
  have hs_pn2 : v_pn2.natAbs.size ≤ 2*q+8 := by
    dsimp only [v_pn2]
    have h := gaussian_integer_mul_bits p₂ n₂ (q+4) (q+4) hs1 hs3
    omega
  let v_qp : ℤ := Q*v_P
  have hs_qp : v_qp.natAbs.size ≤ 2*q+6 := by
    dsimp only [v_qp]
    have h := gaussian_integer_mul_bits Q v_P (q+1) (q+5) hsQ hs_P
    omega
  let v_M02 : ℤ := v_pn1*v_qp
  have hs_M02 : v_M02.natAbs.size ≤ 4*q+14 := by
    dsimp only [v_M02]
    have h := gaussian_integer_mul_bits v_pn1 v_qp (2*q+8) (2*q+6) hs_pn1 hs_qp
    omega
  let v_M12 : ℤ := v_pn2*v_qp
  have hs_M12 : v_M12.natAbs.size ≤ 4*q+14 := by
    dsimp only [v_M12]
    have h := gaussian_integer_mul_bits v_pn2 v_qp (2*q+8) (2*q+6) hs_pn2 hs_qp
    omega
  have hf_P := schur_scan_add_fee p₁ p₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_Q2 := schur_scan_mul_fee Q Q W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_Q3 := schur_scan_mul_fee v_Q2 Q W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_H := schur_scan_mul_fee v_Q3 v_P W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_r1sq := schur_scan_mul_fee n₁ n₁ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_r2sq := schur_scan_mul_fee n₂ n₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_pp := schur_scan_mul_fee p₁ p₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_nn := schur_scan_mul_fee n₁ n₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_common := schur_scan_mul_fee v_Q2 v_P W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_a0 := schur_scan_add_fee p₁ m₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_a1 := schur_scan_add_fee m₁ p₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_a2 := schur_scan_add_fee m₁ m₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_b00 := schur_scan_mul_fee v_a0 v_common W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_b11 := schur_scan_mul_fee v_a1 v_common W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_b22 := schur_scan_mul_fee v_a2 v_common W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_c00 := schur_scan_mul_fee v_pp v_r2sq W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_c11 := schur_scan_mul_fee v_pp v_r1sq W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_e1 := schur_scan_mul_fee p₁ v_r1sq W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_e2 := schur_scan_mul_fee p₂ v_r2sq W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_esum := schur_scan_add_fee v_e1 v_e2 W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_c22 := schur_scan_mul_fee v_esum v_P W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M00 := schur_scan_add_fee v_b00 v_c00 W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M11 := schur_scan_add_fee v_b11 v_c11 W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M22 := schur_scan_add_fee v_b22 v_c22 W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_t01 := schur_scan_mul_fee v_pp v_nn W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M01 := schur_scan_neg_fee v_t01 W hW1
    (by dsimp [W]; omega)
  have hf_pn1 := schur_scan_mul_fee p₁ n₁ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_pn2 := schur_scan_mul_fee p₂ n₂ W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_qp := schur_scan_mul_fee Q v_P W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M02 := schur_scan_mul_fee v_pn1 v_qp W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  have hf_M12 := schur_scan_mul_fee v_pn2 v_qp W hW1
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  let E : Matrix (Fin 3) (Fin 3) ℤ := !![v_M00,v_M01,v_M02;v_M01,v_M11,v_M12;v_M02,v_M12,v_M22]
  have hE : ∀ i j, (E i j).natAbs.size ≤ 4*W := by
    intro i j
    fin_cases i <;> fin_cases j
    · change v_M00.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M01.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M02.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M01.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M11.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M12.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M02.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M12.natAbs.size ≤ 4*W
      dsimp [W]
      omega
    · change v_M22.natAbs.size ≤ 4*W
      dsimp [W]
      omega
  have hCopy : v_H.natAbs.size+1+(∑ i : Fin 3,∑ j : Fin 3,((E i j).natAbs.size+1)) ≤ 64*W := by
    have hsum : (∑ i : Fin 3,∑ j : Fin 3,((E i j).natAbs.size+1)) ≤ 9*(4*W+1) := by
      calc
        _ ≤ ∑ _i : Fin 3,∑ _j : Fin 3,(4*W+1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hE i j) 1))
        _ = 9*(4*W+1) := by simp only [Fin.sum_univ_three]; ring
    dsimp only [W] at hsum ⊢
    omega
  have hqS : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hPower : q+q.size+3+((2:ℕ)^q).size+1 ≤ 8*W := by
    rw [Nat.size_pow]
    dsimp [W]
    omega
  have hW2 : W ≤ W^2 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 2)
  simp only [q1IntegerSchurMatrixScan,gaussianScanIntAdd,gaussianScanIntNeg,
    gaussianScanNatCast,gaussian_scan_int_mul_value,gaussian_scan_pow2_value,
    Nat.cast_pow,Nat.cast_ofNat]
  simp only [gaussianScanNatPow2]
  dsimp only [W,Q,E,v_P,v_Q2,v_Q3,v_H,v_r1sq,v_r2sq,v_pp,v_nn,v_common,v_a0,v_a1,v_a2,v_b00,v_b11,v_b22,v_c00,v_c11,v_e1,v_e2,v_esum,v_c22,v_M00,v_M11,v_M22,v_t01,v_M01,v_pn1,v_pn2,v_qp,v_M02,v_M12] at hf_P hf_Q2 hf_Q3 hf_H hf_r1sq hf_r2sq hf_pp hf_nn hf_common hf_a0 hf_a1 hf_a2 hf_b00 hf_b11 hf_b22 hf_c00 hf_c11 hf_e1 hf_e2 hf_esum hf_c22 hf_M00 hf_M11 hf_M22 hf_t01 hf_M01 hf_pn1 hf_pn2 hf_qp hf_M02 hf_M12 hCopy hPower hW2
  dsimp only [gaussianScanIntAdd,gaussianScanIntNeg] at hf_P hf_Q2 hf_Q3 hf_H hf_r1sq hf_r2sq hf_pp hf_nn hf_common hf_a0 hf_a1 hf_a2 hf_b00 hf_b11 hf_b22 hf_c00 hf_c11 hf_e1 hf_e2 hf_esum hf_c22 hf_M00 hf_M11 hf_M22 hf_t01 hf_M01 hf_pn1 hf_pn2 hf_qp hf_M02 hf_M12
  nlinarith only [hf_P,hf_Q2,hf_Q3,hf_H,hf_r1sq,hf_r2sq,hf_pp,hf_nn,hf_common,hf_a0,hf_a1,hf_a2,hf_b00,hf_b11,hf_b22,hf_c00,hf_c11,hf_e1,hf_e2,hf_esum,hf_c22,hf_M00,hf_M11,hf_M22,hf_t01,hf_M01,hf_pn1,hf_pn2,hf_qp,hf_M02,hf_M12,hCopy,hPower,hW2]

private theorem decoded_interval_int (x : ℤ) (q : ℕ) (a b : ℤ)
    (hx : (a:ℝ) ≤ (x:ℝ)/(2:ℝ)^q ∧ (x:ℝ)/(2:ℝ)^q ≤ (b:ℝ)) :
    a*(2:ℤ)^q ≤ x ∧ x ≤ b*(2:ℤ)^q := by
  have hQ : (0:ℝ)<(2:ℝ)^q := by positivity
  have hlo := (le_div_iff₀ hQ).mp hx.1
  have hhi := (div_le_iff₀ hQ).mp hx.2
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩

private theorem schur_input_word (x : ℤ) (q : ℕ) (hx : |x| ≤ 12*(2:ℤ)^q) :
    x.natAbs.size ≤ q+4 := by
  apply schur_int_word
  rw [pow_add]
  norm_num
  have hQ : (0:ℤ)<(2:ℤ)^q := by positivity
  nlinarith only [hx,hQ]

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator

/-- Actual frequency programs supply every integer domain and retain Schur conditioning. -/
theorem q1_angle_schur_matrix (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) (B : ℕ) :
    let q := 2*N.size+B+7
    let Q := (2:ℝ)^q
    let t₁ := (q1AngleTNumerator N j q q q q:ℝ)/Q
    let t₂ := (q1AngleTNumerator N l q q q q:ℝ)/Q
    let r₁ := (q1AngleRNumerator N j q q q q q:ℝ)/Q
    let r₂ := (q1AngleRNumerator N l q q q q q:ℝ)/Q
    let s₁ := (q1AngleSNumerator N j q q q q:ℝ)/Q
    let s₂ := (q1AngleSNumerator N l q q q q:ℝ)/Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let R := q1AngleSchurMatrixScan N j l B
    0 < R.denominator ∧
      (1/(R.denominator:ℂ)) • (fun i j => (R.entries i j:ℂ)) = S ∧
      R.denominator.natAbs.size ≤ 4*q+3 ∧
      (∀ i j, (R.entries i j).natAbs.size ≤ 4*q+9) ∧
      R.charge ≤ 1048576*(q+8)^2 ∧
      S*S⁻¹ = 1 ∧ S⁻¹*S = 1 ∧ ‖S⁻¹‖ ≤ (1/3:ℝ) := by
  let q := 2*N.size+B+7
  let p₁ := q1AngleTNumerator N j q q q q
  let p₂ := q1AngleTNumerator N l q q q q
  let n₁ := q1AngleRNumerator N j q q q q q
  let n₂ := q1AngleRNumerator N l q q q q q
  let m₁ := q1AngleSNumerator N j q q q q
  let m₂ := q1AngleSNumerator N l q q q q
  have hQ : (0:ℝ)<(2:ℝ)^q := by positivity
  have hQz : (0:ℤ)<(2:ℤ)^q := by positivity
  have hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3*(2:ℤ)^q := by
    simpa only [zero_mul] using decoded_interval_int p₁ q 0 3 (by simpa only [Int.cast_zero,Int.cast_ofNat] using q1_angle_t_bounds N j q q q q)
  have hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3*(2:ℤ)^q := by
    simpa only [zero_mul] using decoded_interval_int p₂ q 0 3 (by simpa only [Int.cast_zero,Int.cast_ofNat] using q1_angle_t_bounds N l q q q q)
  have hn₁ : |n₁| ≤ 2*(2:ℤ)^q := by
    rw [abs_le]
    simpa only [neg_mul] using decoded_interval_int n₁ q (-2) 2 (by simpa only [Int.cast_neg,Int.cast_ofNat] using q1_angle_r_bounds N j q q q q q)
  have hn₂ : |n₂| ≤ 2*(2:ℤ)^q := by
    rw [abs_le]
    simpa only [neg_mul] using decoded_interval_int n₂ q (-2) 2 (by simpa only [Int.cast_neg,Int.cast_ofNat] using q1_angle_r_bounds N l q q q q q)
  have hm₁ : 3*(2:ℤ)^q ≤ m₁ ∧ m₁ ≤ 12*(2:ℤ)^q :=
    decoded_interval_int m₁ q 3 12 (q1_angle_s_bounds N j q q q q)
  have hm₂ : 3*(2:ℤ)^q ≤ m₂ ∧ m₂ ≤ 12*(2:ℤ)^q :=
    decoded_interval_int m₂ q 3 12 (q1_angle_s_bounds N l q q q q)
  have hgap := (q1_angle_coarse_ratio_precision N j l hne B).1
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hsum : (0:ℝ)<(p₁:ℝ)/(2:ℝ)^q+(p₂:ℝ)/(2:ℝ)^q :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<2/(N:ℝ)^2) hgap
  rw [←add_div] at hsum
  have hP : 0 < p₁+p₂ := by
    have h := mul_pos hsum hQ
    rw [div_mul_cancel₀ _ hQ.ne'] at h
    exact_mod_cast h
  have hRep := q1_integer_schur_matrix_representation p₁ p₂ n₁ n₂ m₁ m₂ q hP
  have hWords := q1_integer_schur_matrix_words p₁ p₂ n₁ n₂ m₁ m₂ q hp₁ hp₂ hn₁ hn₂ hm₁ hm₂
  have hwp₁ := schur_input_word p₁ q (by rw [abs_of_nonneg hp₁.1]; nlinarith only [hp₁.2,hQz])
  have hwp₂ := schur_input_word p₂ q (by rw [abs_of_nonneg hp₂.1]; nlinarith only [hp₂.2,hQz])
  have hwn₁ := schur_input_word n₁ q (by nlinarith only [hn₁,hQz])
  have hwn₂ := schur_input_word n₂ q (by nlinarith only [hn₂,hQz])
  have hwm₁ := schur_input_word m₁ q (by rw [abs_of_nonneg (by nlinarith only [hm₁.1,hQz])]; exact hm₁.2)
  have hwm₂ := schur_input_word m₂ q (by rw [abs_of_nonneg (by nlinarith only [hm₂.1,hQz])]; exact hm₂.2)
  have hFee := q1_integer_schur_matrix_charge p₁ p₂ n₁ n₂ m₁ m₂ q (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hInv := q1_angle_schur_inverse N j l hne B
    ((n₁:ℝ)/(2:ℝ)^q) ((n₂:ℝ)/(2:ℝ)^q)
  exact ⟨hRep.1,hRep.2,hWords.1,hWords.2,hFee,hInv.1,hInv.2.1,hInv.2.2⟩

end

end QuantumAlgorithmResearch.RitzQuantumAccess
