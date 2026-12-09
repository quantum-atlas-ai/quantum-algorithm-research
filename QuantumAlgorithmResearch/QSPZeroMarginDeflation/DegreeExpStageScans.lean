import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStage
set_option backward.isDefEq.respectTransparency false
/-! Only declared same-run fees are combined: the new extraction and sealing
are added explicitly, rather than inheriting a larger-grid total ledger bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem degree_exp_selected_charge_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := gramCauchyDegreeExpOutputRun d t input
    gramCauchyDegreeExpSelectedCharge d t input =
      gramCauchyDegreePreparedSelectedCharge d t input + r.2.1.charge + r.2.2.charge := by
  change (gramCauchyDegreeExpSetupView d t input).1.charge +
    (gramCauchyDegreeExpSetupView d t input).2.1.charge +
    (gramCauchyDegreeExpSetupView d t input).2.2.setupCharge +
    (gaussianFFTControlErase (gramCauchyDegreeExpStages d t input)).kernel.fftCharge + _ + _ = _
  rw [degree_exp_setup_view, degree_exp_stages]
  rfl

private theorem degree_extract_prefix_charge (d k E W : ℕ)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) (hfit : d + 1 ≤ 2 ^ k)
    (hw : ∀ i : Fin (d + 1), GaussianScalarBits xs[i.val] W) :
    (gaussianBinaryExtract d k E xs).charge ≤
      64 * (d + 1) * (W + k + E.size + (d + 1).size + 4) := by
  let S := W + k + E.size + (d + 1).size + 4
  have point (j : Fin (d + 1)) : (gaussianBinaryOutputEntry k j.val xs).2 ≤ 16 * S := by
    have hj : j.val < 2 ^ k := lt_of_lt_of_le j.isLt hfit
    have hs : j.val.size ≤ k := Nat.size_le.mpr hj
    have hx := hw j
    dsimp only [GaussianScalarBits] at hx
    simp only [gaussianBinaryOutputEntry, dif_pos hj]
    dsimp only [S]
    omega
  have hsum : (∑ j : Fin (d + 1), (gaussianBinaryOutputEntry k j.val xs).2) ≤ (d + 1) * (16 * S) := by
    calc
      _ ≤ ∑ _j : Fin (d + 1), 16 * S := Finset.sum_le_sum (fun j _ => point j)
      _ = _ := by simp
  have hhead : E.size + (d + 1).size + k + 4 ≤ S := by dsimp only [S]; omega
  have hmult : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [gaussianBinaryExtract]
  simp only [Vector.getElem_ofFn]
  change E.size + (d + 1).size + k + 4 +
    (∑ j : Fin (d + 1), (gaussianBinaryOutputEntry k j.val xs).2) ≤ 64 * (d + 1) * S
  nlinarith only [hsum, hhead, hmult]

private theorem degree_no_wrap_bits (d k W : ℕ)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) (hfit : d + 1 ≤ 2 ^ k)
    (hb : ∀ i : Fin (d + 1), GaussianScalarBits (xs.get (Fin.ofNat (2 ^ k) i.val)) W) :
    ∀ i : Fin (d + 1), GaussianScalarBits (xs.get ⟨i.val, lt_of_lt_of_le i.isLt hfit⟩) W := by
  intro i
  have hi : i.val < 2 ^ k := lt_of_lt_of_le i.isLt hfit
  have hm : Fin.ofNat (2 ^ k) i.val = (⟨i.val, hi⟩ : Fin (2 ^ k)) :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  simpa only [hm] using hb i

/-- Copy only the actually returned d+1 words; no bound on unused FFT slots is assumed. -/
theorem degree_exp_extract_seal_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    let r := gramCauchyDegreeExpOutputRun d t input
    r.2.1.charge + r.2.2.charge ≤ 16384 * 2 ^ k * (k + s + v + 16) := by
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let p := (gramCauchyDegreePlan d t).value
  let E := p.exponent
  let r := gramCauchyDegreeExpOutputRun d t input
  let stages := gramCauchyDegreeExpStages d t input
  let xs : Vector GaussianDyadicScalar (2 ^ p.k) := stages.fourth.binary.run.values
  have hfit := degree_exp_grid_fit d t
  change d + 1 ≤ 2 ^ p.k at hfit
  have hb := (gram_cauchy_degree_prepared_kernel d t input hd hP).2.2.2.2.2
  rw [← degree_exp_stages d t input] at hb
  have hwords := degree_no_wrap_bits d p.k (E + 2) xs hfit (fun i => hb i)
  have hcopy := degree_extract_prefix_charge d p.k E (E + 2) xs hfit hwords
  change r.2.1.charge ≤ 64 * (d + 1) * (E + 2 + p.k + E.size + (d + 1).size + 4) at hcopy
  have hseal := (gaussian_boundary_seal_certificate d r.2.1.output).2
  change r.2.2.charge ≤ 64 * (E.size + (d + 1).size + 8) at hseal
  have hpval : p = gramCauchyDegreePlanValues d t := (gram_cauchy_degree_plan_values d t).2.1
  have hpk : p.k = k := by rw [hpval]; rfl
  have hE : E ≤ 33 * A := by
    have hp := (gaussian_optimized_precision_envelope k s v).2.2.2
    change (gaussianOptimizedPrecisions k s v).last ≤ 32 * A at hp
    change p.exponent ≤ 33 * A
    rw [hpval]
    change (gaussianOptimizedPrecisions k s v).last + k ≤ 33 * A
    dsimp only [A] at hp ⊢
    omega
  have hEs : E.size ≤ E := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsmall : E + 2 + p.k + E.size + (d + 1).size + 4 ≤ 128 * A := by
    rw [hpk]
    dsimp only [A, v] at hE ⊢
    omega
  have hsmallSeal : E.size + (d + 1).size + 8 ≤ 128 * A := by
    dsimp only [A, v] at hE ⊢
    omega
  have hNfit : d + 1 ≤ 2 ^ k := by simpa only [hpk] using hfit
  have hprod := Nat.mul_le_mul hNfit hsmall
  have hc : r.2.1.charge ≤ 8192 * 2 ^ k * A := by nlinarith only [hcopy, hprod]
  have hs : r.2.2.charge ≤ 8192 * A := hseal.trans (by omega)
  have hNA : A ≤ 2 ^ k * A := Nat.le_mul_of_pos_left _ (by positivity)
  dsimp only
  change r.2.1.charge + r.2.2.charge ≤ 16384 * 2 ^ k * A
  nlinarith only [hc, hs, hNA]

/-- G439: actual record identities and the exact selected fee decomposition. -/
theorem degree_exp_stage_fee_records : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreeExpOutputRun d t input
  let stages := gramCauchyDegreeExpStages d t input
  r.1.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.1 = gaussianBinaryExtract d r.1.1.value.k r.1.1.value.exponent stages.fourth.binary.run.values ∧
  r.2.2 = gaussianBoundarySeal r.2.1.output ∧
  gramCauchyDegreeExpSelectedCharge d t input =
    gramCauchyDegreePreparedSelectedCharge d t input + r.2.1.charge + r.2.2.charge := by
  intro d t input
  exact ⟨(gram_cauchy_degree_plan_values d t).2.1, rfl, rfl, degree_exp_selected_charge_eq d t input⟩

/-- G440: copied output costs are added to this same smaller-grid execution. -/
theorem degree_exp_stage_selected_charge : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 35 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 55 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let B := L ^ 2 + 2 ^ k * A ^ 3
  let C := (d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3
  have hpaid := (gram_cauchy_degree_prepared_selected_charge d t input hd hP).2.1
  have hcopy := degree_exp_extract_seal_bound d t input hd hP
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have hA3 : A ≤ A ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 3)
  have hNA := Nat.mul_le_mul_left (2 ^ k) hA3
  have hb : gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 35 * B := by
    rw [degree_exp_selected_charge_eq]
    change gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 34 * B at hpaid
    change _ + _ ≤ 16384 * 2 ^ k * A at hcopy
    dsimp only [B] at hpaid ⊢
    norm_num at hpaid ⊢
    nlinarith only [hpaid, hcopy, hNA, Nat.zero_le (L ^ 2)]
  have hN : 2 ^ k ≤ (2 : ℕ) ^ 20 * ((d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2)) := by
    have h := (gram_cauchy_degree_grid_size d s).2.2.1
    change 2 ^ k ≤ _ at h
    exact h.trans_eq (by norm_num; ring)
  have hNterm : 2 ^ k * A ^ 3 ≤ (2 : ℕ) ^ 20 * C := by
    have h := Nat.mul_le_mul_right (A ^ 3) hN
    exact h.trans_eq (by dsimp only [C]; ring)
  refine ⟨hb, ?_⟩
  calc
    _ ≤ (2 : ℕ) ^ 35 * (L ^ 2 + 2 ^ k * A ^ 3) := hb
    _ ≤ (2 : ℕ) ^ 35 * (L ^ 2 + (2 : ℕ) ^ 20 * C) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hNterm _)
    _ = (2 : ℕ) ^ 35 * L ^ 2 + (2 : ℕ) ^ 55 * C := by norm_num; ring
    _ ≤ (2 : ℕ) ^ 55 * L ^ 2 + (2 : ℕ) ^ 55 * C :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by norm_num : (2 : ℕ) ^ 35 ≤ (2 : ℕ) ^ 55)) _
    _ = _ := by ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
