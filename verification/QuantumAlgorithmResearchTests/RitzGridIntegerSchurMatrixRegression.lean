import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurMatrix
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Five complete frozen endpoints; actual-label consumer supplies all domains.
example (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ) :
    let Q := (2:ℤ)^q
    let P := p₁+p₂
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    R.denominator = Q^3*P ∧
      R.entries = !![(p₁+m₂)*Q^2*P+p₁*p₂*n₂^2, -(p₁*p₂*n₁*n₂), p₁*n₁*Q*P;
        -(p₁*p₂*n₁*n₂), (m₁+p₂)*Q^2*P+p₁*p₂*n₁^2, p₂*n₂*Q*P;
        p₁*n₁*Q*P, p₂*n₂*Q*P,
          (m₁+m₂)*Q^2*P+(p₁*n₁^2+p₂*n₂^2)*P] :=
  q1_integer_schur_matrix_value p₁ p₂ n₁ n₂ m₁ m₂ q

example (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hP : 0 < p₁+p₂) :
    let Q := (2:ℝ)^q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock ((p₁:ℝ)/Q) ((p₂:ℝ)/Q) ((n₁:ℝ)/Q) ((n₂:ℝ)/Q)
      ((m₁:ℝ)/Q) ((m₂:ℝ)/Q)
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    0 < R.denominator ∧
      (1/(R.denominator:ℂ)) • (fun i j => (R.entries i j:ℂ)) = S :=
  q1_integer_schur_matrix_representation p₁ p₂ n₁ n₂ m₁ m₂ q hP

example (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3*(2:ℤ)^q) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3*(2:ℤ)^q)
    (hn₁ : |n₁| ≤ 2*(2:ℤ)^q) (hn₂ : |n₂| ≤ 2*(2:ℤ)^q)
    (hm₁ : 3*(2:ℤ)^q ≤ m₁ ∧ m₁ ≤ 12*(2:ℤ)^q)
    (hm₂ : 3*(2:ℤ)^q ≤ m₂ ∧ m₂ ≤ 12*(2:ℤ)^q) :
    let R := q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q
    R.denominator.natAbs.size ≤ 4*q+3 ∧
      ∀ i j, (R.entries i j).natAbs.size ≤ 4*q+9 :=
  q1_integer_schur_matrix_words p₁ p₂ n₁ n₂ m₁ m₂ q hp₁ hp₂ hn₁ hn₂ hm₁ hm₂

example (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ)
    (hwords : ∀ z ∈ [p₁,p₂,n₁,n₂,m₁,m₂], z.natAbs.size ≤ q+4) :
    (q1IntegerSchurMatrixScan p₁ p₂ n₁ n₂ m₁ m₂ q).charge ≤ 1048576*(q+8)^2 :=
  q1_integer_schur_matrix_charge p₁ p₂ n₁ n₂ m₁ m₂ q hwords

example (N : ℕ) [NeZero N] (j l : Fin N)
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
      S*S⁻¹ = 1 ∧ S⁻¹*S = 1 ∧ ‖S⁻¹‖ ≤ (1/3:ℝ) :=
  q1_angle_schur_matrix N j l hne B

-- Positive coarse numerator and mixed signed coupling, at zero precision.
example : (q1IntegerSchurMatrixScan 1 0 (-1) 2 3 3 0).denominator = 1 ∧
    (q1IntegerSchurMatrixScan 1 0 (-1) 2 3 3 0).entries = !![4,0,-1;0,3,0;-1,0,7] := by
  simpa using q1_integer_schur_matrix_value 1 0 (-1) 2 3 3 0
example : (q1IntegerSchurMatrixScan 1 0 1 (-2) 3 3 0).entries = !![4,0,1;0,3,0;1,0,7] := by
  simpa using (q1_integer_schur_matrix_value 1 0 1 (-2) 3 3 0).2

#print axioms q1_integer_schur_matrix_value
#print axioms q1_integer_schur_matrix_representation
#print axioms q1_integer_schur_matrix_words
#print axioms q1_integer_schur_matrix_charge
#print axioms q1_angle_schur_matrix
