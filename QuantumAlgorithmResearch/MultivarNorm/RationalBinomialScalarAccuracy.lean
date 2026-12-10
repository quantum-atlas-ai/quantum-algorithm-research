module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarGeometry
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarMatrix
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexNorm
/-! # Global error of the generated exactly unitary scalar gate -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The ideal target is the existing scalar Julia gate, including its zero defect. -/
theorem binomial_scalar_ideal_coordinates (c : ℚ × ℚ) :
    binomialScalarDilation (rationalBinomialComplex c) =
      binomialScalarMatrix c.1 c.2 (Real.sqrt (1-(rationalBinomialComplexSquare c : ℝ))) := by
  unfold binomialScalarDilation binomialScalarResidual
  rw [rational_binomial_complex_norm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialScalarMatrix, rationalBinomialComplex]; ring

/-- G78: the finite output is exactly unitary and the whole matrix has certified error. -/
theorem binomial_scalar_accuracy (c : ℚ × ℚ) (N : ℕ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    binomialScalarGate c N ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖^2 ≤
      4*(binomialScalarErrorSquare c N : ℝ) ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖^2 < 12/(N : ℝ) := by
  obtain ⟨hs,hL,he0,he1,heN⟩ := binomial_scalar_enclosure c N hc hN
  have hu := binomial_scalar_sphere c N hc hN
  have herr := binomial_scalar_correction c N hc hN
  let v := binomialScalarSphere c N
  let s : ℝ := binomialScalarLower c N
  let e : ℝ := binomialScalarErrorSquare c N
  let L : ℝ := binomialScalarDenom c N
  let q : ℝ := 1-(rationalBinomialComplexSquare c : ℝ)
  have hsR : 0 ≤ s := by dsimp only [s]; exact_mod_cast hs
  have hLR : 1 ≤ L := by dsimp only [L]; exact_mod_cast hL
  have heR : 0 ≤ e := by dsimp only [e]; exact_mod_cast he0
  have heR1 : e ≤ 1 := by dsimp only [e]; exact_mod_cast he1
  have heq : e = q-s^2 := by simp [e,q,s,binomialScalarErrorSquare]
  have hq0 : 0 ≤ q := by
    have hcR : (rationalBinomialComplexSquare c : ℝ) ≤ 1 := by exact_mod_cast hc
    exact sub_nonneg.mpr hcR
  have hr0 := Real.sqrt_nonneg q
  have hr2 := Real.sq_sqrt hq0
  have hsr : s ≤ Real.sqrt q := by nlinarith
  have hroot : (Real.sqrt q-s)^2 ≤ e := by
    nlinarith [mul_nonneg hsR (sub_nonneg.mpr hsr)]
  have hcorr : ((v.1 : ℝ)-(c.1 : ℝ))^2+((v.2.1 : ℝ)-(c.2 : ℝ))^2+
      ((v.2.2 : ℝ)-s)^2 = e^2/L := by
    dsimp only [v,s,e,L]
    exact_mod_cast herr
  have hfrac : e^2/L ≤ e := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hLR)).2
    nlinarith [mul_nonneg heR (sub_nonneg.mpr hLR)]
  have hbound : ((v.1 : ℝ)-(c.1 : ℝ))^2+((v.2.1 : ℝ)-(c.2 : ℝ))^2+
      ((v.2.2 : ℝ)-Real.sqrt q)^2 ≤ 4*e := by
    nlinarith [sq_nonneg ((v.2.2 : ℝ)-s+(Real.sqrt q-s)),
      sq_nonneg ((v.1 : ℝ)-(c.1 : ℝ)), sq_nonneg ((v.2.1 : ℝ)-(c.2 : ℝ))]
  have hn : ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖^2 ≤ 4*e := by
    rw [binomial_scalar_gate_coordinates, binomial_scalar_ideal_coordinates,
      binomial_scalar_matrix_sub, binomial_scalar_matrix_norm_sq]
    exact hbound
  refine ⟨?_,hn,?_⟩
  · rw [binomial_scalar_gate_coordinates]
    apply binomial_scalar_matrix_unitary
    exact_mod_cast hu
  · have heNR' : (binomialScalarErrorSquare c N : ℝ) < ((3/(N : ℚ) : ℚ) : ℝ) :=
      (Rat.cast_lt (K := ℝ)).2 heN
    push_cast at heNR'
    have he4 := mul_lt_mul_of_pos_left heNR' (by norm_num : (0 : ℝ) < 4)
    have heq4 : 4*(3/(N : ℝ)) = 12/(N : ℝ) := by ring
    rw [heq4] at he4
    exact hn.trans_lt he4

/-- G79: a rational accuracy determines a finite grid with no conditioning premise. -/
theorem binomial_scalar_precision (c : ℚ × ℚ) (η : ℚ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hη : 0 < η) :
    let N := binomialScalarPrecisionGrid η
    binomialScalarGate c N ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖ < (η : ℝ) ∧
    1 ≤ N ∧ (N : ℚ) < 12/η^2+2 := by
  have hN : 0 < binomialScalarPrecisionGrid η := by unfold binomialScalarPrecisionGrid; omega
  obtain ⟨hU,_,he⟩ := binomial_scalar_accuracy c (binomialScalarPrecisionGrid η) hc hN
  have hlo := Nat.le_ceil (12/η^2)
  have hhi := Nat.ceil_lt_add_one (by positivity : (0 : ℚ) ≤ 12/η^2)
  have hNq : (0 : ℚ) < binomialScalarPrecisionGrid η := by exact_mod_cast hN
  have hgrid : 12/(binomialScalarPrecisionGrid η : ℚ) ≤ η^2 := by
    apply (div_le_iff₀ hNq).2
    have hl := (div_le_iff₀ (sq_pos_of_pos hη)).1 hlo
    unfold binomialScalarPrecisionGrid
    push_cast
    nlinarith [sq_nonneg η]
  refine ⟨hU,?_,hN,?_⟩
  · have hgridR : ((12/(binomialScalarPrecisionGrid η : ℚ) : ℚ) : ℝ) ≤ ((η^2 : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).2 hgrid
    push_cast at hgridR
    have hηR : (0 : ℝ) < η := by exact_mod_cast hη
    nlinarith [norm_nonneg (binomialScalarGate c (binomialScalarPrecisionGrid η)-
      binomialScalarDilation (rationalBinomialComplex c))]
  · unfold binomialScalarPrecisionGrid
    push_cast
    linarith

end QuantumAlgorithmResearch.MultivarNorm
