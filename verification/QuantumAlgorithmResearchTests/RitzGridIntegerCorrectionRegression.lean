import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLift
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Five complete frozen G38 endpoints.
example (z : ℤ) (b d : ℕ) :
    (q1DyadicTScan z b d).value = q1DyadicTNumerator z b d :=
  q1_dyadic_t_scan_value z b d

example (z : ℤ) (b d : ℕ) :
    (q1DyadicSScan z b d).value = q1DyadicSNumerator z b d :=
  q1_dyadic_s_scan_value z b d

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicTScan z b d).value.natAbs.size ≤ d + 2 ∧
      (q1DyadicTScan z b d).charge ≤ 262144 * (b + d + 8) ^ 2 :=
  q1_dyadic_t_scan_word_and_charge z b d hz

example (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicSScan z b d).value.natAbs.size ≤ d + 4 ∧
      (q1DyadicSScan z b d).charge ≤ 262144 * (b + d + 8) ^ 2 :=
  q1_dyadic_s_scan_word_and_charge z b d hz

example (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((P.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    P.determinant = (q1AngleSchurInverseScan N j l B d).determinant ∧
      P.entries = (q1AngleSchurInverseScan N j l B d).entries ∧
      P.determinant ≠ 0 ∧
      (∀ i k, -(2 : ℤ) ^ d ≤ P.entries i k ∧ P.entries i k ≤ (2 : ℤ) ^ d) ∧
      (∀ i k, (P.entries i k).natAbs.size ≤ d + 1) ∧
      (∀ i k, ‖S_inv i k - S⁻¹ i k‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d ∧
      ‖S_inv‖ ≤ (1 / 3 : ℝ) + 3 / (2 : ℝ) ^ d ∧
      P.charge ≤ 134217728 * (q + d + 8) ^ 3 :=
  q1_angle_pipeline_inverse_scan N j l hne B d

-- Five complete frozen G39 endpoints.
example (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ) :
    let Q := (2 : ℤ) ^ q
    let P := p₁ + p₂
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    L.denominator = Q * P ∧
      ∀ i j, L.entries i j =
        if i = (0, 0) then (![-(p₂ * n₂), -(p₁ * n₁), 0] j)
        else if i = q1DetailIndex j then Q * P else 0 :=
  q1_integer_ritz_lift_value p₁ p₂ n₁ n₂ q

example (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ) (hP : 0 < p₁ + p₂) :
    let Q := (2 : ℝ) ^ q
    let J := q1RitzLiftBlock ((p₁ : ℝ) / Q) ((p₂ : ℝ) / Q) ((n₁ : ℝ) / Q) ((n₂ : ℝ) / Q)
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    0 < L.denominator ∧
      (1 / (L.denominator : ℂ)) • (fun i j => (L.entries i j : ℂ)) = J :=
  q1_integer_ritz_lift_representation p₁ p₂ n₁ n₂ q hP

example (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ)
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3 * (2 : ℤ) ^ q) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3 * (2 : ℤ) ^ q)
    (hn₁ : |n₁| ≤ 2 * (2 : ℤ) ^ q) (hn₂ : |n₂| ≤ 2 * (2 : ℤ) ^ q) :
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    L.denominator.natAbs.size ≤ 2 * q + 3 ∧
      (∀ i j, (L.entries i j).natAbs.size ≤ 2 * q + 3) ∧
      L.charge ≤ 65536 * (q + 8) ^ 2 :=
  q1_integer_ritz_lift_words_and_charge p₁ p₂ n₁ n₂ q hp₁ hp₂ hn₁ hn₂

example (t₁ t₂ r₁ r₂ : ℝ) (S_inv S_true_inv : Matrix (Fin 3) (Fin 3) ℂ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    ‖J‖ ^ 2 ≤ 5 ∧
      ‖J * S_inv * Jᴴ - J * S_true_inv * Jᴴ‖ ≤ 5 * ‖S_inv - S_true_inv‖ :=
  q1_ritz_lift_block_norm_and_perturbation t₁ t₂ r₁ r₂ S_inv S_true_inv ht₁ ht₂ hT hr₁ hr₂

example (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d : ℕ) :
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
    let L := q1AngleRitzLiftScan N j l B
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((P.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    0 < L.denominator ∧
      (1 / (L.denominator : ℂ)) • (fun i k => (L.entries i k : ℂ)) = J ∧
      L.denominator.natAbs.size ≤ 2 * q + 3 ∧
      (∀ i k, (L.entries i k).natAbs.size ≤ 2 * q + 3) ∧
      L.charge ≤ 65536 * (q + 8) ^ 2 ∧
      ‖J‖ ^ 2 ≤ 5 ∧
      ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d ∧
      ‖J * S⁻¹ * Jᴴ‖ ≤ (5 / 3 : ℝ) ∧
      ‖J * S_inv * Jᴴ‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d :=
  q1_angle_ritz_lift_and_correction N j l hne B d

-- Concrete evaluations of paid t/s wrappers and 4x3 integer lift at q = 0.
example : (q1DyadicTScan 0 0 0).value = 3 ∧ (q1DyadicSScan 0 0 0).value = 3 := by
  rw [q1_dyadic_t_scan_value, q1_dyadic_s_scan_value, q1_dyadic_t_value, q1_dyadic_s_value]
  decide

example :
    let L := q1IntegerRitzLiftScan 1 0 (-1) 2 0
    L.denominator = 1 ∧
      L.entries (0, 0) 0 = 0 ∧
      L.entries (0, 0) 1 = 1 ∧
      L.entries (0, 1) 0 = 1 := by
  have h := q1_integer_ritz_lift_value 1 0 (-1) 2 0
  refine ⟨by simpa using h.1, ?_, ?_, ?_⟩
  · simpa using h.2 (0, 0) 0
  · simpa using h.2 (0, 0) 1
  · simpa [q1DetailIndex] using h.2 (0, 1) 0

#print axioms q1_dyadic_t_scan_value
#print axioms q1_dyadic_s_scan_value
#print axioms q1_dyadic_t_scan_word_and_charge
#print axioms q1_dyadic_s_scan_word_and_charge
#print axioms q1_angle_pipeline_inverse_scan
#print axioms q1_integer_ritz_lift_value
#print axioms q1_integer_ritz_lift_representation
#print axioms q1_integer_ritz_lift_words_and_charge
#print axioms q1_ritz_lift_block_norm_and_perturbation
#print axioms q1_angle_ritz_lift_and_correction
