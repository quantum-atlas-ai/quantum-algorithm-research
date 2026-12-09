import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePrepared
set_option backward.isDefEq.respectTransparency false
/-! Add the actually paid parameter plan and setup to this same source/four-FFT
kernel's selected fee. Other retained counters are intentionally not summed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private theorem same_kernel_fft_charge {d k l : ℕ}
    (x : GaussianBinaryKernelRun d k) (y : GaussianBinaryKernelRun d l)
    (hk : k = l) (h : HEq x y) : x.fftCharge = y.fftCharge := by
  subst l
  exact congrArg GaussianBinaryKernelRun.fftCharge (eq_of_heq h)

/-- R74/G436: complete frozen same-run selected-fee contract. -/
theorem gram_cauchy_degree_prepared_selected_charge :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := gramCauchyDegreePreparedRun d t input
  let stages := gramCauchyDegreePreparedStages d t input
  gramCauchyDegreePreparedSelectedCharge d t input =
    r.1.charge + r.2.1.charge + r.2.2.setupCharge + (gaussianFFTControlErase stages).kernel.fftCharge ∧
  gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 34 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 54 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := gramCauchyDegreePreparedRun d t input
  let stages := gramCauchyDegreePreparedStages d t input
  let ker := (gaussianFFTControlErase stages).kernel
  let b := gramCauchyDegreeSourceRun d t input
  let B := L ^ 2 + 2 ^ k * A ^ 3
  let W := (d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3
  have hrecords := gram_cauchy_degree_prepared_kernel d t input hd hP
  have hsource : r.2.1.charge = b.source.charge :=
    congrArg (fun z : GaussianSourceArrayRun d => z.charge) hrecords.1
  have hk : (gramCauchyDegreePlan d t).value.k = k := by
    rw [(gram_cauchy_degree_plan_values d t).2.1]
    rfl
  have hfft : ker.fftCharge = b.kernel.fftCharge :=
    same_kernel_fft_charge ker b.kernel hk hrecords.2.1
  have hsourcefft : r.2.1.charge + ker.fftCharge ≤ (2 : ℕ) ^ 33 * B := by
    rw [hsource, hfft]
    exact (gram_cauchy_degree_grid_source_charge d t input hd hP).2.2.2.1
  have hplan : r.1.charge ≤ (2 : ℕ) ^ 16 * A := (gram_cauchy_degree_plan_charge d t).2
  have hsetup : r.2.2.setupCharge ≤ (2 : ℕ) ^ 20 * A :=
    (gram_cauchy_degree_prepared_setup_bounds d t input).1
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have hA3 : A ≤ A ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 3)
  have hNA : A ^ 3 ≤ 2 ^ k * A ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : A ≤ B := by dsimp only [B]; omega
  have hpaid : gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 34 * B := by
    change r.1.charge + r.2.1.charge + r.2.2.setupCharge + ker.fftCharge ≤ _
    calc
      _ = (r.1.charge + r.2.2.setupCharge) + (r.2.1.charge + ker.fftCharge) := by omega
      _ ≤ ((2 : ℕ) ^ 16 * A + (2 : ℕ) ^ 20 * A) + (2 : ℕ) ^ 33 * B :=
        Nat.add_le_add (Nat.add_le_add hplan hsetup) hsourcefft
      _ ≤ (2 : ℕ) ^ 34 * B := by
        have h1 := Nat.mul_le_mul_left ((2 : ℕ) ^ 16) hAB
        have h2 := Nat.mul_le_mul_left ((2 : ℕ) ^ 20) hAB
        norm_num at h1 h2 ⊢
        omega
  have hsize := gram_cauchy_degree_grid_size d s
  have hN : 2 ^ k ≤ (2 : ℕ) ^ 20 * ((d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2)) := by
    have hh := hsize.2.2.1
    change 2 ^ k ≤ _ at hh
    exact hh.trans_eq (by norm_num; ring)
  have hNterm : 2 ^ k * A ^ 3 ≤ (2 : ℕ) ^ 20 * W := by
    have hh := Nat.mul_le_mul_right (A ^ 3) hN
    exact hh.trans_eq (by dsimp only [W]; ring)
  have hsub : gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 54 * (L ^ 2 + W) := by
    calc
      _ ≤ (2 : ℕ) ^ 34 * (L ^ 2 + 2 ^ k * A ^ 3) := hpaid
      _ ≤ (2 : ℕ) ^ 34 * (L ^ 2 + (2 : ℕ) ^ 20 * W) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hNterm _)
      _ = (2 : ℕ) ^ 34 * L ^ 2 + (2 : ℕ) ^ 54 * W := by norm_num; ring
      _ ≤ (2 : ℕ) ^ 54 * L ^ 2 + (2 : ℕ) ^ 54 * W :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by norm_num : (2 : ℕ) ^ 34 ≤ (2 : ℕ) ^ 54)) _
      _ = _ := by ring
  exact ⟨rfl, hpaid, hsub⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
