import QuantumAlgorithmResearch.DenseHistory.ClockWeightThreshold
set_option backward.isDefEq.respectTransparency false
/-! Fraction-free coefficients and Horner data for the actual finite clock.
The common denominator is ((2d+1)!)^(2m), rather than a product of all output
coefficient denominators. No table indexed by the clock grid is constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def sincFactorial (d : ℕ) : ℕ := Nat.factorial (2*d+1)
def integerSincCoefficient (d r : ℕ) : ℤ :=
  (-1:ℤ)^r*(sincFactorial d / Nat.factorial (2*r+1):ℕ)

def integerSincPowerCoefficients (d : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | p+1 =>
    let previous := integerSincPowerCoefficients d p
    List.ofFn (fun k : Fin ((p+1)*d+1) => ∑ r ∈ Finset.range (d+1),
      if r ≤ k.val then integerSincCoefficient d r*previous.getD (k.val-r) 0 else 0)

def clockPolynomialDegree (m d : ℕ) : ℕ := 2*m*d
def clockIntegerDenominator (N m d : ℕ) : ℕ :=
  (sincFactorial d)^(2*m)*(N^2)^(clockPolynomialDegree m d)
def clockIntegerCoefficients (N m d : ℕ) : List ℤ :=
  let coefficients := integerSincPowerCoefficients d (2*m)
  List.ofFn (fun k : Fin (clockPolynomialDegree m d+1) =>
    coefficients.getD k.val 0*(N^2:ℕ)^(clockPolynomialDegree m d-k.val))

/-- Ascending coefficients; foldr executes Horner from the highest degree down. -/
def integerHorner (cs : List ℤ) (x : ℤ) : ℤ := cs.foldr (fun c v => c+x*v) 0

def clockMidpointNumerator (N j : ℕ) : ℤ := 4*(j:ℤ)+2-2*(N:ℤ)
def clockIntegerNumerator (N m d j : ℕ) : ℤ :=
  integerHorner (clockIntegerCoefficients N m d) ((clockMidpointNumerator N j)^2)

theorem integerSincPowerCoefficients_length (d p : ℕ) :
    (integerSincPowerCoefficients d p).length = p*d+1 := by
  cases p <;> simp [integerSincPowerCoefficients]

theorem integerSincCoefficient_cast (d r : ℕ) (hr : r ≤ d) :
    (integerSincCoefficient d r:ℚ) = (sincFactorial d:ℚ)*
      ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ)) := by
  have hd : Nat.factorial (2*r+1) ∣ sincFactorial d := Nat.factorial_dvd_factorial (by omega)
  simp only [integerSincCoefficient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [Nat.cast_div hd]
  · ring
  · exact_mod_cast Nat.factorial_ne_zero (2*r+1)

/-- The executable integer convolution is exactly the rational clock coefficient list, scaled. -/
theorem integerSincPowerCoefficients_cast (d p k : ℕ) :
    ((integerSincPowerCoefficients d p).getD k 0:ℚ) =
      (sincFactorial d:ℚ)^p*(rationalSincPowerCoefficients d p).getD k 0 := by
  induction p generalizing k with
  | zero => cases k <;> simp [integerSincPowerCoefficients,rationalSincPowerCoefficients]
  | succ p ih =>
    by_cases hk : k < (p+1)*d+1
    · simp only [integerSincPowerCoefficients,rationalSincPowerCoefficients,
        List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hk,Option.getD_some,
        Int.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrd : r ≤ d := by simpa using Finset.mem_range.mp hr
      split_ifs
      · simp only [Int.cast_mul,integerSincCoefficient_cast d r hrd,
          ← List.getD_eq_getElem?_getD,ih,pow_succ]
        ring
      · simp
    · rw [List.getD_eq_default _ _ (by rw [integerSincPowerCoefficients_length]; omega),
        List.getD_eq_default _ _ (by rw [rationalSincPowerCoefficients_length]; omega)]
      simp

theorem integerHorner_eq_sum (cs : List ℤ) (x : ℤ) :
    integerHorner cs x = ∑ k ∈ Finset.range cs.length, cs.getD k 0*x^k := by
  induction cs with
  | nil => simp [integerHorner]
  | cons c cs ih =>
    simp only [integerHorner,List.foldr_cons] at ih ⊢
    rw [ih]
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getD_cons_zero,pow_zero,mul_one,List.getD_cons_succ,pow_succ]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring

theorem clockIntegerDenominator_pos (N m d : ℕ) (hN : 0 < N) :
    0 < clockIntegerDenominator N m d := by
  have hF := Nat.factorial_pos (2*d+1)
  unfold clockIntegerDenominator sincFactorial
  positivity

theorem clockMidpointNumerator_cast (N : ℕ) (hN : 0 < N) (j : Fin N) :
    (clockMidpointNumerator N j.val:ℚ)/(N:ℚ) = rationalSymmetricMidpoint N j := by
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [clockMidpointNumerator,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,rationalSymmetricMidpoint,rationalMidpoint]
  field_simp
  ring

noncomputable section

private theorem rational_power_eval_sum (d p : ℕ) (u : ℚ) :
    (∑ k ∈ Finset.range (p*d+1), (rationalSincPowerCoefficients d p).getD k 0*(u^2)^k) =
      (∑ r ∈ Finset.range (d+1), ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*u^(2*r))^p := by
  let P := rationalSincPolynomial d^p
  have hs : P.support ⊆ Finset.range (p*d+1) := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra h
    have hz : P.coeff k = 0 := by
      rw [← rationalSincPowerCoefficients_coeff]
      exact List.getD_eq_default _ _ (by rw [rationalSincPowerCoefficients_length]; omega)
    exact (Polynomial.mem_support_iff.mp hk) hz
  have he : P.eval (u^2) = ∑ k ∈ Finset.range (p*d+1), P.coeff k*(u^2)^k := by
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
    apply Finset.sum_subset hs
    intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk,zero_mul]
  simp only [P,← rationalSincPowerCoefficients_coeff] at he
  rw [← he]
  simp only [Polynomial.eval_pow,rationalSincPolynomial,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [← pow_mul]

theorem clockIntegerCoefficients_length (N m d : ℕ) :
    (clockIntegerCoefficients N m d).length = clockPolynomialDegree m d+1 := by
  simp only [clockIntegerCoefficients,List.length_ofFn]

theorem clockIntegerCoefficients_getD (N m d k : ℕ) (hk : k < clockPolynomialDegree m d+1) :
    (clockIntegerCoefficients N m d).getD k 0 =
      (integerSincPowerCoefficients d (2*m)).getD k 0*(N:ℤ)^(2*(clockPolynomialDegree m d-k)) := by
  simp only [clockIntegerCoefficients,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dif_pos hk,Option.getD_some,Nat.cast_pow]
  rw [← pow_mul]

/-- Exact integer evaluation of every finite clock label, with its actual denominator. -/
theorem clockIntegerNumerator_ratio (N m d : ℕ) (hN : 0 < N) (j : Fin N) :
    (clockIntegerNumerator N m d j.val:ℚ)/(clockIntegerDenominator N m d:ℚ) =
      rationalPolynomialWeight N m d j := by
  let K := clockPolynomialDegree m d
  let a := clockMidpointNumerator N j.val
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hF : (sincFactorial d:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2*d+1))
  rw [clockIntegerNumerator,integerHorner_eq_sum]
  simp only [clockIntegerCoefficients_length,Int.cast_sum,Int.cast_mul,Int.cast_pow,Finset.sum_div]
  have he (k : ℕ) (hk : k ∈ Finset.range (K+1)) :
      ((clockIntegerCoefficients N m d).getD k 0:ℚ)*((a:ℚ)^2)^k/
        (clockIntegerDenominator N m d:ℚ) =
        (rationalSincPowerCoefficients d (2*m)).getD k 0*((a:ℚ)/(N:ℚ))^(2*k) := by
    have hk' := Finset.mem_range.mp hk
    rw [clockIntegerCoefficients_getD N m d k hk']
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,integerSincPowerCoefficients_cast,
      clockIntegerDenominator,Nat.cast_mul,Nat.cast_pow]
    have hkK : k ≤ K := by omega
    have hp : (N:ℚ)^(2*K) = (N:ℚ)^(2*(K-k))*(N:ℚ)^(2*k) := by
      rw [← pow_add]
      congr 1
      omega
    change _/( (sincFactorial d:ℚ)^(2*m)*((N:ℚ)^2)^K) = _
    simp only [← pow_mul,div_pow]
    rw [hp]
    field_simp
    ring
  have hs := Finset.sum_congr rfl he
  change _ = rationalPolynomialWeight N m d j
  rw [hs]
  rw [clockMidpointNumerator_cast N hN j]
  simpa only [← pow_mul,rationalPolynomialWeight,K,clockPolynomialDegree] using
    rational_power_eval_sum d (2*m) (rationalSymmetricMidpoint N j)

end
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
