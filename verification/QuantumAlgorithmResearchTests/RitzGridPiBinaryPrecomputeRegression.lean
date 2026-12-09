import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiBinaryPrecompute
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

example (D n : ℕ) :
    (q1PiBinaryAtan D n).value=gaussianAtanIntegerRun D n :=
  q1_pi_binary_atan_value D n

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_binary_atan_value

example (D n : ℕ) :
    (q1PiBinaryAtan D n).charge ≤ q1PiBinaryAtanChargeBound D n :=
  q1_pi_binary_atan_resources D n

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_binary_atan_resources

example (q : ℕ) :
    (q1PiBinaryPrecompute q).value=gaussianIntegerPi q :=
  q1_pi_binary_precompute_value q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_binary_precompute_value

example (q : ℕ) :
    let r := q1PiBinaryPrecompute q
    r.charge ≤ q1PiBinaryChargeBound q ∧
      r.value.numerator.natAbs.size ≤ 16*(q+8)^2 ∧
      r.value.denominator.size ≤ 16*(q+8)^2 ∧ 0<r.value.denominator :=
  q1_pi_binary_precompute_resources q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_binary_precompute_resources

example (N q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    r.numerator=(gaussianIntegerPi q).numerator ∧
      r.denominator=(gaussianIntegerPi q).denominator*N :=
  q1_angle_literal_binary_value N q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_literal_binary_value

example (N q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    r.charge ≤ q1AngleLiteralBinaryChargeBound N q ∧
      r.numerator.natAbs.size ≤ 16*(q+8)^2 ∧
      r.denominator.size ≤ 16*(q+8)^2+N.size :=
  q1_angle_literal_binary_resources N q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_literal_binary_resources

example (N n q : ℕ) :
    let r := q1AngleLiteralBinaryPrecompute N q
    let w := q1AngleWordMagnitudeWidth N n q
    let R := q1AngleWordDivWidth N n q q
    r.numerator.natAbs.size ≤ w ∧ r.denominator.size ≤ w ∧
      q1AngleWordLiteral n w r.numerator=q1AngleWordLiteral n w (gaussianIntegerPi q).numerator ∧
      q1AngleWordLiteral n R (r.denominator:ℤ)=
        q1AngleWordLiteral n R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ) :=
  q1_angle_literal_binary_consumer N n q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_literal_binary_consumer

example : (q1PiBinaryAtan 0 0).value.weight=1 ∧ (q1PiBinaryAtan 0 0).value.denominator=1 ∧
    (q1PiBinaryAtan 0 0).value.numerator=0 ∧ (q1PiBinaryAtan 0 0).charge=80 := by decide
example : (q1PiBinaryAtan 0 2).value.weight=3 ∧ (q1PiBinaryAtan 0 2).value.denominator=0 ∧
    (q1PiBinaryAtan 0 2).value.numerator=0 ∧ (q1PiBinaryAtan 0 2).value.sign=1 := by decide
example : (q1PiBinaryAtan 2 1).value.weight=1 ∧ (q1PiBinaryAtan 2 1).value.denominator=4 ∧
    (q1PiBinaryAtan 2 1).value.numerator=2 ∧ (q1PiBinaryAtan 2 1).value.sign=(-1) ∧
      (q1PiBinaryAtan 2 1).charge=1615 := by decide
example : (q1PiBinaryAtan 5 2).value.weight=3 ∧ (q1PiBinaryAtan 5 2).value.denominator=1875 ∧
    (q1PiBinaryAtan 5 2).value.numerator=370 ∧ (q1PiBinaryAtan 5 2).value.sign=1 ∧
      (q1PiBinaryAtan 5 2).value.multiplications=14 ∧ (q1PiBinaryAtan 5 2).value.additions=2 := by decide
example : (q1PiBinaryAtan 239 1).value.denominator=57121 ∧
    (q1PiBinaryAtan 239 1).value.numerator=239 ∧ (q1PiBinaryAtan 239 1).value.sign=(-1) := by decide

example (q : ℕ) : 0<(q1PiBinaryPrecompute q).value.denominator :=
  (q1_pi_binary_precompute_resources q).2.2.2
example (q : ℕ) : (q1AngleLiteralBinaryPrecompute 0 q).denominator=0 := by
  simpa only [Nat.mul_zero] using (q1_angle_literal_binary_value 0 q).2
example (n q : ℕ) :
    q1AngleWordLiteral n (q1AngleWordDivWidth 0 n q q) ((q1AngleLiteralBinaryPrecompute 0 q).denominator:ℤ)=
      q1AngleWordLiteral n (q1AngleWordDivWidth 0 n q q) 0 := by
  rw [(q1_angle_literal_binary_value 0 q).2]
  simp only [Nat.mul_zero,Nat.cast_zero]
