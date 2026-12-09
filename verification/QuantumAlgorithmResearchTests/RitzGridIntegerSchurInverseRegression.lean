import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverse
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Five complete frozen G36 endpoints.
example (M : Matrix (Fin 3) (Fin 3) ℤ) :
    let A := q1IntegerAdjugateScan M
    let c₀₀ := M 1 1 * M 2 2 - M 1 2 * M 2 1
    let c₀₁ := M 1 2 * M 2 0 - M 1 0 * M 2 2
    let c₀₂ := M 1 0 * M 2 1 - M 1 1 * M 2 0
    let c₁₀ := M 0 2 * M 2 1 - M 0 1 * M 2 2
    let c₁₁ := M 0 0 * M 2 2 - M 0 2 * M 2 0
    let c₁₂ := M 0 1 * M 2 0 - M 0 0 * M 2 1
    let c₂₀ := M 0 1 * M 1 2 - M 0 2 * M 1 1
    let c₂₁ := M 0 2 * M 1 0 - M 0 0 * M 1 2
    let c₂₂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
    A.determinant = M 0 0 * c₀₀ + M 0 1 * c₀₁ + M 0 2 * c₀₂ ∧
      A.determinant = M.det ∧
      A.adjugate = !![c₀₀, c₁₀, c₂₀; c₀₁, c₁₁, c₂₁; c₀₂, c₁₂, c₂₂] ∧
      M * A.adjugate = A.determinant • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      A.adjugate * M = A.determinant • (1 : Matrix (Fin 3) (Fin 3) ℤ) :=
  q1_integer_adjugate_value M

example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) :
    let A := q1IntegerAdjugateScan M
    A.determinant ≠ 0 ∧
      1 ≤ A.determinant.natAbs ∧
      ((H : ℂ) / (A.determinant : ℂ)) • (fun i j => (A.adjugate i j : ℂ)) = S⁻¹ :=
  q1_integer_adjugate_representation H M S hH hRep hleft hright

example (M : Matrix (Fin 3) (Fin 3) ℤ) (L : ℕ)
    (hwords : ∀ i j, (M i j).natAbs.size ≤ L) :
    let A := q1IntegerAdjugateScan M
    A.determinant.natAbs.size ≤ 3 * L + 3 ∧
      ∀ i j, (A.adjugate i j).natAbs.size ≤ 2 * L + 1 :=
  q1_integer_adjugate_words M L hwords

example (M : Matrix (Fin 3) (Fin 3) ℤ) (L : ℕ)
    (hwords : ∀ i j, (M i j).natAbs.size ≤ L) :
    (q1IntegerAdjugateScan M).charge ≤ 65536 * (L + 4) ^ 2 :=
  q1_integer_adjugate_charge M L hwords

example (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let R := q1AngleSchurMatrixScan N j l B
    let A := q1AngleSchurAdjugateScan N j l B
    0 < R.denominator ∧
      A.determinant ≠ 0 ∧
      1 ≤ A.determinant.natAbs ∧
      ((R.denominator : ℂ) / (A.determinant : ℂ)) • (fun i k => (A.adjugate i k : ℂ)) = S⁻¹ ∧
      A.determinant.natAbs.size ≤ 12 * q + 30 ∧
      (∀ i k, (A.adjugate i k).natAbs.size ≤ 8 * q + 19) ∧
      A.charge ≤ 1048576 * (q + 8) ^ 2 ∧
      S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ ‖S⁻¹‖ ≤ (1 / 3 : ℝ) :=
  q1_angle_schur_adjugate N j l hne B

-- Six complete frozen G37 endpoints.
example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (d : ℕ) :
    let A := q1IntegerAdjugateScan M
    let I := q1IntegerSchurInverseScan H M d
    let signedH : ℤ := if 0 ≤ A.determinant then H else -H
    I.determinant = A.determinant ∧
      ∀ i j, I.entries i j =
        (((2 : ℤ) ^ d * signedH) * A.adjugate i j) / (A.determinant.natAbs : ℤ) :=
  q1_integer_schur_inverse_value H M d

example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (d : ℕ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) :
    let I := q1IntegerSchurInverseScan H M d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i j => (((I.entries i j : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    I.determinant ≠ 0 ∧
      (∀ i j, ‖S_inv i j - S⁻¹ i j‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d :=
  q1_integer_schur_inverse_error H M S d hH hRep hleft hright

example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (d : ℕ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) (hnorm : ‖S⁻¹‖ ≤ 1) :
    let I := q1IntegerSchurInverseScan H M d
    (∀ i j, -(2 : ℤ) ^ d ≤ I.entries i j ∧ I.entries i j ≤ (2 : ℤ) ^ d) ∧
      ∀ i j, (I.entries i j).natAbs.size ≤ d + 1 :=
  q1_integer_schur_inverse_bounds H M S d hH hRep hleft hright hnorm

example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (d L_H L : ℕ) (hH : H.natAbs.size ≤ L_H)
    (hM : ∀ i j, (M i j).natAbs.size ≤ L) :
    let I := q1IntegerSchurInverseScan H M d
    I.determinant.natAbs.size ≤ 3 * L + 3 ∧
      ∀ i j, (I.entries i j).natAbs.size ≤ d + L_H + 2 * L + 2 :=
  q1_integer_schur_inverse_words H M d L_H L hH hM

example (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (d L_H L : ℕ) (hH : H.natAbs.size ≤ L_H)
    (hM : ∀ i j, (M i j).natAbs.size ≤ L) :
    (q1IntegerSchurInverseScan H M d).charge ≤ 1048576 * (d + L_H + L + 8) ^ 2 :=
  q1_integer_schur_inverse_charge H M d L_H L hH hM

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
    let I := q1AngleSchurInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((I.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    I.determinant ≠ 0 ∧
      (∀ i k, -(2 : ℤ) ^ d ≤ I.entries i k ∧ I.entries i k ≤ (2 : ℤ) ^ d) ∧
      (∀ i k, (I.entries i k).natAbs.size ≤ d + 1) ∧
      (∀ i k, ‖S_inv i k - S⁻¹ i k‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d ∧
      ‖S_inv‖ ≤ (1 / 3 : ℝ) + 3 / (2 : ℝ) ^ d ∧
      I.charge ≤ 67108864 * (q + d + 8) ^ 2 :=
  q1_angle_schur_inverse_scan N j l hne B d

-- Concrete non-diagonal mixed-sign Schur matrix M = !![4,0,-1;0,3,0;-1,0,7] (det = 81).
example :
    let M : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, -1; 0, 3, 0; -1, 0, 7]
    (q1IntegerAdjugateScan M).determinant = 81 ∧
      (q1IntegerAdjugateScan M).adjugate = !![21, 0, 3; 0, 27, 0; 3, 0, 12] := by
  have h := q1_integer_adjugate_value !![4, 0, -1; 0, 3, 0; -1, 0, 7]
  exact ⟨by simpa using h.1, by simpa using h.2.2.1⟩

example :
    let M : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, -1; 0, 3, 0; -1, 0, 7]
    (q1IntegerSchurInverseScan 1 M 7).entries 0 0 = 33 ∧
      (q1IntegerSchurInverseScan 1 M 7).entries 0 2 = 4 ∧
      (q1IntegerSchurInverseScan 1 M 7).entries 1 1 = 42 ∧
      (q1IntegerSchurInverseScan 1 M 7).entries 2 2 = 18 := by
  have h := (q1_integer_schur_inverse_value 1 !![4, 0, -1; 0, 3, 0; -1, 0, 7] 7).2
  have hadj := q1_integer_adjugate_value !![4, 0, -1; 0, 3, 0; -1, 0, 7]
  have hdet : (q1IntegerAdjugateScan !![4, 0, -1; 0, 3, 0; -1, 0, 7]).determinant = 81 := by
    simpa using hadj.1
  have hadj_m : (q1IntegerAdjugateScan !![4, 0, -1; 0, 3, 0; -1, 0, 7]).adjugate =
      !![21, 0, 3; 0, 27, 0; 3, 0, 12] := by
    simpa using hadj.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h00 := h 0 0; rw [hdet, hadj_m] at h00; simpa using h00
  · have h02 := h 0 2; rw [hdet, hadj_m] at h02; simpa using h02
  · have h11 := h 1 1; rw [hdet, hadj_m] at h11; simpa using h11
  · have h22 := h 2 2; rw [hdet, hadj_m] at h22; simpa using h22

#print axioms q1_integer_adjugate_value
#print axioms q1_integer_adjugate_representation
#print axioms q1_integer_adjugate_words
#print axioms q1_integer_adjugate_charge
#print axioms q1_angle_schur_adjugate
#print axioms q1_integer_schur_inverse_value
#print axioms q1_integer_schur_inverse_error
#print axioms q1_integer_schur_inverse_bounds
#print axioms q1_integer_schur_inverse_words
#print axioms q1_integer_schur_inverse_charge
#print axioms q1_angle_schur_inverse_scan
