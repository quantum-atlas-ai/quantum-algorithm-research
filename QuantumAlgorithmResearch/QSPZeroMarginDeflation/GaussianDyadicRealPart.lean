module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResources
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Real-part control for the actual half-spectrum convention, not a replacement
of its full Nyquist weight. The old numerical precision selector is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G150: a lower bound for the scheduled work of this implementation only. -/
theorem gaussian_current_exp_work_lower (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    4 * (2 ^ k) ^ 2 * (s + 1) <
      (generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x).expTerms := by
  rw [(general_floor_integer_exp_arithmetic d k s v t1 t2 t3 t4 x).1]
  have h := Nat.lt_size_self (2 ^ k * (s + 1) + 1 + 1)
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  dsimp only [gaussianExpTerms, gaussianExpScale]
  rw [pow_succ 2]
  nlinarith

private def finiteResidues (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.val : ZMod N)
  invFun j := ⟨j.val, ZMod.val_lt j⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv j := ZMod.natCast_zmod_val j

private def residueSamples {N : ℕ} [NeZero N] (f : Fin N → ℂ) (j : ZMod N) : ℂ :=
  f ⟨j.val, ZMod.val_lt j⟩

private theorem residue_samples_nat {N : ℕ} [NeZero N] (f : Fin N → ℂ) (j : Fin N) :
    residueSamples f (j.val : ZMod N) = f j := by
  dsimp only [residueSamples]
  apply congrArg f
  exact Fin.ext (ZMod.val_natCast_of_lt j.isLt)

private theorem phase_character {N : ℕ} [NeZero N] (a : ℤ) :
    ZMod.stdAddChar (a : ZMod N) =
      Complex.exp ((2 * Real.pi * (a : ℝ) / (N : ℕ) : ℝ) * Complex.I) := by
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private theorem phase_character_conj {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  change (starRingEnd ℂ) (ZMod.toCircle a : ℂ) = (ZMod.toCircle (-a) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem phase_character_norm {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _

private theorem positive_fft_residues (k : ℕ) (f : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (radixTwoPositiveFourier k f).1 j =
      ∑ l : ZMod (2 ^ k), ZMod.stdAddChar (l * (j.val : ZMod (2 ^ k))) * residueSamples f l := by
  rw [(radixTwoPositiveFourier_semantics_cost k f).1]
  apply Fintype.sum_equiv (finiteResidues (2 ^ k))
  intro l
  dsimp only [finiteResidues, Equiv.coe_fn_mk]
  rw [residue_samples_nat]
  have he : (l.val : ZMod (2 ^ k)) * (j.val : ZMod (2 ^ k)) =
      ((l.val * j.val : ℤ) : ZMod (2 ^ k)) := by push_cast; rfl
  rw [he, phase_character]
  push_cast
  rw [mul_comm]
  congr 2
  ring

private theorem normal_fft_residues (k : ℕ) (f : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k f).1 j =
      ((2 ^ k : ℕ) : ℂ)⁻¹ * ZMod.dft (residueSamples f) (j.val : ZMod (2 ^ k)) := by
  rw [(radixTwoNormalisedFourier_semantics_cost k f).1]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [ZMod.dft_apply]
  apply Fintype.sum_equiv (finiteResidues (2 ^ k))
  intro l
  dsimp only [finiteResidues, Equiv.coe_fn_mk]
  rw [residue_samples_nat, smul_eq_mul]
  have he : -((l.val : ZMod (2 ^ k)) * (j.val : ZMod (2 ^ k))) =
      ((-(l.val * j.val) : ℤ) : ZMod (2 ^ k)) := by push_cast; rfl
  rw [he, phase_character]
  push_cast
  rw [mul_comm]
  congr 2
  ring

private def halfMask (N : ℕ) [_unusedNeZeroN : NeZero N] (l : ZMod N) : ℝ :=
  if l = 0 then 1 / 2 else if l.val ≤ N / 2 then 1 else 0

private theorem halfMask_reflection (N : ℕ) [NeZero N] (hN : 2 ≤ N) (heven : N % 2 = 0)
    (l : ZMod N) :
    halfMask N l + halfMask N (-l) = 1 + if l.val = N / 2 then 1 else 0 := by
  have hl := ZMod.val_lt l
  have hhalf : 0 < N / 2 := by omega
  by_cases h0 : l = 0
  · norm_num [halfMask, h0, Ne.symm (ne_of_gt hhalf)]
  · have hpos : 0 < l.val := ZMod.val_pos.mpr h0
    simp only [halfMask, h0, neg_eq_zero, if_false, ZMod.neg_val]
    split_ifs <;> norm_num <;> omega

private theorem half_real_identity (N : ℕ) [NeZero N] (hN : 2 ≤ N) (heven : N % 2 = 0)
    (a : ZMod N → ℂ) (ha : ∀ l, star (a l) = a (-l)) :
    2 * (∑ l : ZMod N, (halfMask N l : ℂ) * a l).re =
      (∑ l : ZMod N, a l).re + (a ((N / 2 : ℕ) : ZMod N)).re := by
  let H := ∑ l : ZMod N, (halfMask N l : ℂ) * a l
  have hstar : star H = ∑ l : ZMod N, (halfMask N (-l) : ℂ) * a l := by
    dsimp only [H]
    simp only [star_sum, star_mul, ha]
    apply Fintype.sum_equiv (Equiv.neg (ZMod N))
    intro l
    simp [mul_comm]
  have hind (l : ZMod N) : l.val = N / 2 ↔ l = ((N / 2 : ℕ) : ZMod N) := by
    have hlt : N / 2 < N := by omega
    constructor
    · intro h
      apply ZMod.val_injective N
      simpa only [ZMod.val_natCast_of_lt hlt] using h
    · intro h
      rw [h, ZMod.val_natCast_of_lt hlt]
  have heq : H + star H = (∑ l : ZMod N, a l) + a ((N / 2 : ℕ) : ZMod N) := by
    rw [hstar]
    change (∑ l : ZMod N, (halfMask N l : ℂ) * a l) + _ = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ l : ZMod N, (a l + if l = ((N / 2 : ℕ) : ZMod N) then a l else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← add_mul, ← Complex.ofReal_add, halfMask_reflection N hN heven]
        simp only [hind]
        split_ifs <;> push_cast <;> ring
      _ = _ := by simp [Finset.sum_add_distrib]
  have hr := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at hr
  change 2 * H.re = _
  linarith

private theorem dft_real_conj {N : ℕ} [NeZero N] (F : ZMod N → ℂ)
    (hF : ∀ l, star (F l) = F l) (l : ZMod N) :
    star (((N : ℂ)⁻¹) * ZMod.dft F l) = ((N : ℂ)⁻¹) * ZMod.dft F (-l) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_mul,
    star_sum, phase_character_conj, hF, mul_neg, neg_neg]
  simp [mul_comm]

private theorem inverse_residue_sum {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (j : ZMod N) :
    (∑ l : ZMod N, ZMod.stdAddChar (l * j) * ((N : ℂ)⁻¹ * ZMod.dft F l)) = F j := by
  have h := congrFun ((ZMod.dft (N := N)).symm_apply_apply F) j
  rw [ZMod.invDFT_apply] at h
  simpa only [smul_eq_mul, Finset.mul_sum, mul_left_comm] using h

private theorem half_fft_residues (k : ℕ) (f : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (sampleHalfProjectionRun k f).1 j = ∑ l : ZMod (2 ^ k),
      (halfMask (2 ^ k) l : ℂ) * (ZMod.stdAddChar (l * (j.val : ZMod (2 ^ k))) *
        (((2 ^ k : ℕ) : ℂ)⁻¹ * ZMod.dft (residueSamples f) l)) := by
  change (radixTwoPositiveFourier k (gaussianHalfReference k (radixTwoNormalisedFourier k f).1)).1 j = _
  rw [positive_fft_residues]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [residueSamples, gaussianHalfReference]
  rw [normal_fft_residues]
  simp only [ZMod.natCast_zmod_val, halfMask, ZMod.val_eq_zero]
  split_ifs <;> norm_num
  all_goals ring

/-- G151: the actual half projection has uniformly bounded real part.
Full Nyquist contributes one additional real Fourier term in the proof. -/
theorem gaussian_half_real_bound (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hreal : ∀ j, (f j).im = 0) (hf : ∀ j, ‖f j‖ ≤ B) (j : Fin (2 ^ k)) :
    |((sampleHalfProjectionRun k f).1 j).re| ≤ B := by
  cases k with
  | zero =>
    apply (Complex.abs_re_le_norm _).trans
    have h := gaussian_positive_fft_norm 0
      (gaussianHalfReference 0 (radixTwoNormalisedFourier 0 f).1) B
      (gaussian_half_reference_norm 0 _ B hB (gaussian_normalised_fft_norm 0 f B hf)) j
    change ‖(radixTwoPositiveFourier 0
      (gaussianHalfReference 0 (radixTwoNormalisedFourier 0 f).1)).1 j‖ ≤ B
    simpa only [pow_zero, one_mul] using h
  | succ k =>
    let N := 2 ^ (k + 1)
    let F : ZMod N → ℂ := residueSamples f
    let c : ZMod N → ℂ := fun l => (N : ℂ)⁻¹ * ZMod.dft F l
    let a : ZMod N → ℂ := fun l => ZMod.stdAddChar (l * (j.val : ZMod N)) * c l
    have hN : 2 ≤ N := by
      have hh : (2 : ℕ) ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa only [pow_one] using hh
    have heven : N % 2 = 0 := by dsimp only [N]; rw [pow_succ]; omega
    have hF : ∀ l, star (F l) = F l := by
      intro l
      apply Complex.ext <;> simp [F, residueSamples, hreal]
    have ha : ∀ l, star (a l) = a (-l) := by
      intro l
      dsimp only [a]
      rw [star_mul, dft_real_conj F hF]
      rw [phase_character_conj, neg_mul]
      ring
    have hcnorm (l : ZMod N) : ‖c l‖ ≤ B := by
      have hc := normal_fft_residues (k + 1) f ⟨l.val, ZMod.val_lt l⟩
      simp only [ZMod.natCast_zmod_val] at hc
      change (radixTwoNormalisedFourier (k + 1) f).1 ⟨l.val, ZMod.val_lt l⟩ = c l at hc
      rw [← hc]
      exact gaussian_normalised_fft_norm (k + 1) f B hf _
    have hanorm (l : ZMod N) : ‖a l‖ ≤ B := by
      dsimp only [a]
      rw [norm_mul, phase_character_norm, one_mul]
      exact hcnorm l
    have hsum : ∑ l : ZMod N, a l = f j := by
      exact (inverse_residue_sum F (j.val : ZMod N)).trans (residue_samples_nat f j)
    have hh := half_real_identity N hN heven a ha
    rw [hsum] at hh
    have heq : (sampleHalfProjectionRun (k + 1) f).1 j =
        ∑ l : ZMod N, (halfMask N l : ℂ) * a l := half_fft_residues (k + 1) f j
    rw [← heq] at hh
    have hb1 := abs_le.mp ((Complex.abs_re_le_norm (f j)).trans (hf j))
    have hb2 := abs_le.mp ((Complex.abs_re_le_norm (a ((N / 2 : ℕ) : ZMod N))).trans (hanorm _))
    apply abs_le.mpr
    constructor <;> linarith

/-- The exact floored-log half spectrum has a real-part bound independent of N. -/
theorem gaussian_floor_half_real_bound (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) :
    |((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j).re| ≤ (s : ℝ) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    gaussian_half_real_bound k (generalFloorLogReference k s p) (s + 1 : ℕ) (by positivity)
      (by intro l; simp only [generalFloorLogReference, Complex.ofReal_im])
      (gaussian_floor_log_reference_bound d k s p hP) j

/-- G152: original-input validity and local data error control the real part
of the actual finite third-FFT vector, not an imagined exact factor. -/
theorem gaussian_family_exp_real_bound (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T)
    (d k s v : ℕ) (input : GaussianDyadicInput d) (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) :
    (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
      (gaussianFamilyExpInputs T d k s v input)[j.val]).re ≤ (s : ℝ) + 2 := by
  let P := gaussianCompactPrecisions k s v
  let u := P.last + 2 * (2 ^ k * (s + 1)) + 4
  let ref := (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j
  let z := gaussianScalarDecode P.half (gaussianFamilyExpInputs T d k s v input)[j.val]
  have he : ‖z - ref‖ ≤ 1 / (2 : ℝ) ^ u := by
    dsimp only [z]
    rw [gaussian_family_exp_inputs_eq]
    exact general_floor_integer_half_error d k s u (T P.first k) (T P.log k) (T P.half k)
      (gaussianReencode input P.first) (gaussianDyadicDecode input) hfit hP
      (gaussian_reencode_error d P.first input)
      (fun l i => (hT P.first k l i).1) (fun l i => (hT P.log k l i).1)
      (fun l i => (hT P.half k l i).1) j
  have hE : 1 / (2 : ℝ) ^ u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hr : ref.re ≤ (s : ℝ) + 1 :=
    (abs_le.mp (gaussian_floor_half_real_bound d k s (gaussianDyadicDecode input) hP j)).2
  have hz := Complex.re_le_norm (z - ref)
  simp only [Complex.sub_re] at hz
  change z.re ≤ _
  linarith

/-- G153: a real-part upper bound controls local exponential sensitivity. -/
theorem gaussian_exp_error_of_real_bound (z w : ℂ) (B E : ℝ)
    (hz : z.re ≤ B) (he : ‖w - z‖ ≤ E) (hE : E ≤ 1) :
    ‖Complex.exp w - Complex.exp z‖ ≤ 2 * Real.exp B * E := by
  have hid : Complex.exp w - Complex.exp z = Complex.exp z * (Complex.exp (w - z) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    ring
  rw [hid, norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp B * (2 * ‖w - z‖) :=
      mul_le_mul (Real.exp_le_exp.mpr hz) (Complex.norm_exp_sub_one_le (he.trans hE))
        (norm_nonneg _) (Real.exp_nonneg B)
    _ ≤ Real.exp B * (2 * E) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by norm_num)) (Real.exp_nonneg B)
    _ = _ := by ring

/-- G154: the real part includes the full-weight Nyquist correction. -/
theorem gaussian_half_real_nyquist (k : ℕ) (f : Fin (2 ^ (k + 1)) → ℂ)
    (hreal : ∀ i, (f i).im = 0) (j : Fin (2 ^ (k + 1))) :
    2 * ((sampleHalfProjectionRun (k + 1) f).1 j).re = (f j).re +
      ((radixTwoNormalisedFourier (k + 1) f).1 (Fin.ofNat (2 ^ (k + 1)) (2 ^ k)) *
        Complex.exp ((Real.pi * j.val : ℝ) * Complex.I)).re := by
  let N := 2 ^ (k + 1)
  let F : ZMod N → ℂ := residueSamples f
  let c : ZMod N → ℂ := fun l => (N : ℂ)⁻¹ * ZMod.dft F l
  let a : ZMod N → ℂ := fun l => ZMod.stdAddChar (l * (j.val : ZMod N)) * c l
  have hN : 2 ≤ N := by
    have hh : (2 : ℕ) ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa only [pow_one] using hh
  have heven : N % 2 = 0 := by dsimp only [N]; rw [pow_succ]; omega
  have hF : ∀ l, star (F l) = F l := by
    intro l
    apply Complex.ext <;> simp [F, residueSamples, hreal]
  have ha : ∀ l, star (a l) = a (-l) := by
    intro l
    dsimp only [a]
    rw [star_mul, dft_real_conj F hF, phase_character_conj, neg_mul]
    ring
  have hsum : ∑ l : ZMod N, a l = f j :=
    (inverse_residue_sum F (j.val : ZMod N)).trans (residue_samples_nat f j)
  have hh := half_real_identity N hN heven a ha
  rw [hsum] at hh
  have heq : (sampleHalfProjectionRun (k + 1) f).1 j =
      ∑ l : ZMod N, (halfMask N l : ℂ) * a l := half_fft_residues (k + 1) f j
  rw [← heq] at hh
  have hhalf : N / 2 = 2 ^ k := by dsimp only [N]; rw [pow_succ]; omega
  have hlt : 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega
  have hc := normal_fft_residues (k + 1) f (Fin.ofNat (2 ^ (k + 1)) (2 ^ k))
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at hc
  change (radixTwoNormalisedFourier (k + 1) f).1 (Fin.ofNat (2 ^ (k + 1)) (2 ^ k)) = c (2 ^ k : ℕ) at hc
  have hphase : ZMod.stdAddChar (((2 ^ k : ℕ) : ZMod N) * (j.val : ZMod N)) =
      Complex.exp ((Real.pi * j.val : ℝ) * Complex.I) := by
    have he : (((2 ^ k : ℕ) : ZMod N) * (j.val : ZMod N)) =
        (((2 ^ k : ℕ) * j.val : ℤ) : ZMod N) := by push_cast; rfl
    rw [he, phase_character]
    congr 1
    dsimp only [N]
    push_cast
    rw [pow_succ (2 : ℂ) k]
    field_simp
  rw [hhalf] at hh
  dsimp only [a] at hh
  rw [hphase, ← hc] at hh
  simpa only [mul_comm] using hh

/-- A safe exponential amplitude bound in real-part bits only. -/
theorem gaussian_exp_nat_real_bound (s : ℕ) : Real.exp (s : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
  calc
    _ = (Real.exp 1) ^ s := by simpa only [mul_one] using Real.exp_nat_mul 1 s
    _ ≤ (3 : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le s
    _ ≤ ((2 : ℝ) ^ 2) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    _ = _ := by rw [← pow_mul]

/-- G155: the original half spectrum needs no N factor in its local
exponential sensitivity budget. The finite exp algorithm remains unchanged. -/
theorem gaussian_floor_exp_local_budget (d k s b : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) (w : ℂ)
    (hw : ‖w - (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤
      1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)) :
    ‖Complex.exp w - Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
  let z := (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j
  let E := 1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)
  have hz : z.re ≤ ((s + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (abs_le.mp (gaussian_floor_half_real_bound d k s p hP j)).2
  have hE : E ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  apply (gaussian_exp_error_of_real_bound z w (s + 1 : ℕ) E hz hw hE).trans
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (2 * (s + 1))) * E := by
      gcongr
      exact gaussian_exp_nat_real_bound (s + 1)
    _ = _ := by
      dsimp only [E]
      rw [pow_add, pow_add]
      norm_num
      field_simp
      ring

/-- The new sensitivity theorem is also consumed by the actual finite
third-FFT samples of the unchanged pipeline. This is not a new cutoff. -/
theorem gaussian_family_exp_sensitivity (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T)
    (d k s v : ℕ) (input : GaussianDyadicInput d) (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) :
    ‖Complex.exp (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
        (gaussianFamilyExpInputs T d k s v input)[j.val]) -
      Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ (gaussianCompactPrecisions k s v).last := by
  let P := gaussianCompactPrecisions k s v
  let u := P.last + 2 * (2 ^ k * (s + 1)) + 4
  apply gaussian_floor_exp_local_budget d k s P.last (gaussianDyadicDecode input) hP
  have he : ‖gaussianScalarDecode P.half (gaussianFamilyExpInputs T d k s v input)[j.val] -
      (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j‖ ≤
        1 / (2 : ℝ) ^ u := by
    rw [gaussian_family_exp_inputs_eq]
    exact general_floor_integer_half_error d k s u (T P.first k) (T P.log k) (T P.half k)
      (gaussianReencode input P.first) (gaussianDyadicDecode input) hfit hP
      (gaussian_reencode_error d P.first input)
      (fun l i => (hT P.first k l i).1) (fun l i => (hT P.log k l i).1)
      (fun l i => (hT P.half k l i).1) j
  apply he.trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have hn : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by norm_num)
  dsimp only [u]
  nlinarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
