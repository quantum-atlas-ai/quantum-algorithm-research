import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurPerturbation
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Five complete frozen G40 endpoints.
example (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (d b : ℕ) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    C.denominator = (2 : ℤ) ^ d * (K * K) ∧
      ∀ i j, C.entries i j =
        ((2 : ℤ) ^ b * (L * W * L.transpose) i j) / (C.denominator.natAbs : ℤ) :=
  q1_integer_ritz_correction_value K L W d b

example (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (J : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ)
    (d b : ℕ) (hK : 0 < K)
    (hJ : (1 / (K : ℂ)) • (fun i m => (L i m : ℂ)) = J) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun m n => (((W m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i j => (((C.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ i j, ‖D_out i j - (J * S_inv * Jᴴ) i j‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b :=
  q1_integer_ritz_correction_error K L W J d b hK hJ

example (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (d b L_K L_W : ℕ)
    (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    C.denominator.natAbs.size ≤ d + 2 * L_K + 2 ∧
      (∀ i j, (C.entries i j).natAbs.size ≤ b + 2 * L_K + L_W + 6) ∧
      C.charge ≤ 1048576 * (b + d + L_K + L_W + 8) ^ 2 :=
  q1_integer_ritz_correction_words_and_charge K L W d b L_K L_W hK hL hW

example (b : ℕ) :
    let Z := q1IntegerZeroGreenScan b
    let D_zero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i j => (((Z.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < Z.denominator ∧
      (∀ i j, 0 ≤ Z.entries i j ∧ Z.entries i j ≤ (2 : ℤ) ^ b) ∧
      (∀ i j, (Z.entries i j).natAbs.size ≤ b + 1) ∧
      (∀ i j, ‖D_zero i j - q1SymbolZeroGreen i j‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_zero - q1SymbolZeroGreen‖ ≤ 4 / (2 : ℝ) ^ b ∧
      Z.charge ≤ 65536 * (b + 8) ^ 2 :=
  q1_integer_zero_green_scan b

example (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d b : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun m n => (((P.entries m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    let C := q1AngleRitzCorrectionScan N j l B d b
    let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i k => (((C.entries i k : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ i k, -(18 * (2 : ℤ) ^ b) ≤ C.entries i k ∧ C.entries i k ≤ 18 * (2 : ℤ) ^ b) ∧
      (∀ i k, (C.entries i k).natAbs.size ≤ b + 6) ∧
      (∀ i k, ‖D_out i k - (J * S_inv * Jᴴ) i k‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b ∧
      ‖D_out - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      ‖D_out‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      C.charge ≤ 268435456 * (q + d + b + 8) ^ 3 :=
  q1_angle_ritz_correction_scan N j l hne B d b

-- Five complete frozen G41 endpoints.
example (t₁ t₂ r₁ r₂ u₁ u₂ R₁ R₂ b ρ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let J' := q1RitzLiftBlock u₁ u₂ R₁ R₂
    (∀ i j, ‖J i j - J' i j‖ ≤ 2 * ρ + b) ∧
      ‖J - J'‖ ≤ 8 * ρ + 4 * b :=
  q1_ritz_lift_perturbation t₁ t₂ r₁ r₂ u₁ u₂ R₁ R₂ b ρ
    ht₁ ht₂ hT hr₁ hr₂ hu₁ hu₂ hU hR₁ hR₂ hb hρ herr_r₁ herr_r₂ herr_w₁ herr_w₂

example (t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 3) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 3) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) (hs₁ : 3 ≤ s₁) (hs₂ : 3 ≤ s₂)
    (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 3) (hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 3) (hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2) (hS₁ : 3 ≤ S₁) (hS₂ : 3 ≤ S₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (herr_t₁ : |t₁ - u₁| ≤ a) (herr_t₂ : |t₂ - u₂| ≤ a)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_s₁ : |s₁ - S₁| ≤ c) (herr_s₂ : |s₂ - S₂| ≤ c)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let S' := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
    let E := 9 * a + 24 * b + 2 * c + 12 * ρ
    (∀ i j, ‖S i j - S' i j‖ ≤ E) ∧
      ‖S - S'‖ ≤ 3 * E ∧
      ‖S⁻¹ - S'⁻¹‖ ≤ (1 / 3 : ℝ) * E :=
  q1_schur_block_and_inverse_perturbation
    t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ
    ht₁ ht₂ hT hr₁ hr₂ hs₁ hs₂ hu₁ hu₂ hU hR₁ hR₂ hS₁ hS₂
    ha hb hc hρ herr_t₁ herr_t₂ herr_r₁ herr_r₂ herr_s₁ herr_s₂ herr_w₁ herr_w₂

example (t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 3) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 3) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) (hs₁ : 3 ≤ s₁) (hs₂ : 3 ≤ s₂)
    (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 3) (hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 3) (hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2) (hS₁ : 3 ≤ S₁) (hS₂ : 3 ≤ S₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (herr_t₁ : |t₁ - u₁| ≤ a) (herr_t₂ : |t₂ - u₂| ≤ a)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_s₁ : |s₁ - S₁| ≤ c) (herr_s₂ : |s₂ - S₂| ≤ c)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let J' := q1RitzLiftBlock u₁ u₂ R₁ R₂
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let S' := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
    let E := 9 * a + 24 * b + 2 * c + 12 * ρ
    ‖J * S⁻¹ * Jᴴ - J' * S'⁻¹ * J'ᴴ‖ ≤ 2 * (8 * ρ + 4 * b) + 3 * E :=
  q1_ritz_correction_parameter_perturbation
    t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ
    ht₁ ht₂ hT hr₁ hr₂ hs₁ hs₂ hu₁ hu₂ hU hR₁ hR₂ hS₁ hS₂
    ha hb hc hρ herr_t₁ herr_t₂ herr_r₁ herr_r₂ herr_s₁ herr_s₂ herr_w₁ herr_w₂

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    let q := 2 * N.size + B + 7
    let C := q1AngleAllRitzCorrectionScan N j l B d b
    let D_out := q1AngleExecutedRitzBlock N j l B d b
    let D_true := q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)
    0 < C.denominator ∧
      (∀ i k, -(18 * (2 : ℤ) ^ b) ≤ C.entries i k ∧ C.entries i k ≤ 18 * (2 : ℤ) ^ b) ∧
      (∀ i k, (C.entries i k).natAbs.size ≤ b + 6) ∧
      ‖D_out - D_true‖ ≤ 16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      C.charge ≤ 268435456 * (q + d + b + 8) ^ 3 :=
  q1_angle_executed_ritz_block_error N j l B d b

example (N : ℕ) [NeZero N] (B d b : ℕ) :
    ‖q1AliasBlockExecutedCorrection N B d b - q1AliasBlockCorrection N‖ ≤
      16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
    ‖q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N‖ ≤
      (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
        (1 / ((2 * N : ℕ) : ℝ)) ^ 2 :=
  q1_alias_block_executed_correction_error N B d b

-- Concrete evaluations of q1IntegerZeroGreenScan at b = 5 (2^5 = 32: 32/12 = 2, 32/24 = 1).
example :
    let Z := q1IntegerZeroGreenScan 5
    Z.denominator = 24 ∧
      Z.entries (0, 0) (0, 0) = 0 ∧
      Z.entries (0, 1) (0, 1) = 2 ∧
      Z.entries (1, 1) (1, 1) = 1 := by
  decide

#print axioms q1_integer_ritz_correction_value
#print axioms q1_integer_ritz_correction_error
#print axioms q1_integer_ritz_correction_words_and_charge
#print axioms q1_integer_zero_green_scan
#print axioms q1_angle_ritz_correction_scan
#print axioms q1_ritz_lift_perturbation
#print axioms q1_schur_block_and_inverse_perturbation
#print axioms q1_ritz_correction_parameter_perturbation
#print axioms q1_angle_executed_ritz_block_error
#print axioms q1_alias_block_executed_correction_error
