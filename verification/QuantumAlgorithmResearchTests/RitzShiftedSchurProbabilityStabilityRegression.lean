import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurProbabilityStability
set_option backward.isDefEq.respectTransparency false
/- Independent strict consumer, formalized independently. Actual labels only;
no evaluation of large native cosine/weight graphs. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
set_option autoImplicit false

private theorem expected_actual : ∀ (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) (_hne : q1AliasIndex N e l≠0)
    (_hprecision : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2) ≤ 1/(N:ℝ)^2),
    let input := q1NodalGreenInput N k l (0,e)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight N N.size q 1 input : ℝ)
    let x := q1PeriodicCos N k
    let y := q1PeriodicCos (2*N) (q1AliasIndex N e l)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧
      |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*(N:ℝ)^2*eps :=
  q1_shifted_schur_actual_probability_error

private theorem expected_dyadic : ∀ (n t : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (_hne : q1AliasIndex (2^n) e l≠0),
    let q := 2*t+2*n+12
    let input := q1NodalGreenInput (2^n) k l (0,e)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight (2^n) (2^n).size q 1 input : ℝ)
    let x := q1PeriodicCos (2^n) k
    let y := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧
      |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*((2^n:ℕ):ℝ)^2*eps :=
  q1_shifted_schur_actual_dyadic_probability_error

-- Actual one-cell longitudinal constant with nonzero transverse Nyquist.
-- Keep original physical cosines literal: no giant producer graph is reduced.
example (t : ℕ) :
    let q := 2*t+2*0+12
    let input := q1NodalGreenInput 1 0 0 (0,1)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight 1 1 q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight 1 1 q 1 input : ℝ)
    let x := q1PeriodicCos 1 0
    let y := q1PeriodicCos 2 (q1AliasIndex 1 1 0)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧ |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*eps := by
  have h := q1_shifted_schur_actual_dyadic_probability_error 0 t 0 0 1 (by decide)
  simp only [Nat.pow_zero] at h
  have hw (slot : Fin 2) :
      q1ShiftedSchurProducedWeight 1 (Nat.size 1) (2*t+2*0+12) slot
        (q1NodalGreenInput 1 0 0 (0,1)) =
      q1ShiftedSchurProducedWeight 1 1 (2*t+2*0+12) slot
        (q1NodalGreenInput 1 0 0 (0,1)) := by rfl
  have hy : q1PeriodicCos (2*1) (q1AliasIndex 1 1 0) =
      q1PeriodicCos 2 (q1AliasIndex 1 1 0) := by rfl
  simpa only [hw,hy,Nat.cast_one,one_pow,mul_one] using h

-- Upper alias nu=7 on the actual fine 8-node transverse axis; k=0 remains
-- a valid positive-shift column, with the actual produced total and ratio.
example (t : ℕ) :
    let q := 2*t+2*2+12
    let input := q1NodalGreenInput 4 0 3 (0,1)
    let W0 : ℝ := (q1ShiftedSchurProducedWeight 4 3 q 0 input : ℝ)
    let W2 : ℝ := (q1ShiftedSchurProducedWeight 4 3 q 1 input : ℝ)
    let x := q1PeriodicCos 4 0
    let y := q1PeriodicCos 8 (q1AliasIndex 4 1 3)
    let U := 3*(1-y)*(5+y)
    let V := (1+2*y)^2*(1-x)
    let eps := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    0<2*W0+W2 ∧ |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤(11/2:ℝ)*(4:ℝ)^2*eps :=
  q1_shifted_schur_actual_dyadic_probability_error 2 t 0 3 1 (by decide)

#print axioms q1_shifted_schur_actual_probability_error
#print axioms q1_shifted_schur_actual_dyadic_probability_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
