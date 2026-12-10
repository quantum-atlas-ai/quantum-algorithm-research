import QuantumAlgorithmResearch.DenseHistory.FiniteInputConsumer
/-! A finite rational coefficient consumer with derived precision, radius and
common normalization. Access to the supplied coefficient data is explicit; this
does not give free finite approximations to arbitrary unknown real inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain

def inputPrecision (R : ℕ) (T ε Δ : ℚ) : ℕ :=
  Clock.coefficientBits (R+(R-1)) (Clock.hamiltonianTolerance T ε Δ)

def roundedCoefficient (bits : ℕ) (h : ℕ → ℚ) (j : ℕ) : ℚ := Clock.dyadicRound bits (h j)

def rationalNormalization (R : ℕ) (h J : ℕ → ℚ) : ℚ :=
  (∑ j ∈ Finset.range R, |h j|)+∑ j ∈ Finset.range (R-1), |J j|

def roundedNormalization (R bits : ℕ) (h J : ℕ → ℚ) : ℚ :=
  rationalNormalization R (roundedCoefficient bits h) (roundedCoefficient bits J)

noncomputable section
open MeasureTheory Matrix Set
open scoped Interval Matrix.Norms.L2Operator ComplexOrder

theorem cut_sub (n R : ℕ) (h J h' J' : ℕ → ℝ) :
    cut n R h J-cut n R h' J' = cut n R (fun j => h j-h' j) (fun j => J j-J' j) := by
  simp only [cut, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Every retained field and bond is charged; the empty prefix has zero terms. -/
theorem cut_rounding_error (n R bits : ℕ) (h J : ℕ → ℚ) :
    ‖cut n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))-
      cut n R (fun j => (roundedCoefficient bits h j:ℝ))
        (fun j => (roundedCoefficient bits J j:ℝ))‖ ≤
      ((R+(R-1):ℕ):ℝ)/(2:ℝ)^bits := by
  rw [cut_sub]
  apply (cut_norm_le _ _ _ _).trans
  have he (x : ℚ) : |(x:ℝ)-(Clock.dyadicRound bits x:ℝ)| ≤ 1/(2:ℝ)^bits := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Clock.dyadicRound_error bits x)
    push_cast at h
    exact h
  calc
    _ ≤ (∑ j ∈ Finset.range R, (1:ℝ)/2^bits)+
        ∑ j ∈ Finset.range (R-1), (1:ℝ)/2^bits := by
      exact add_le_add (Finset.sum_le_sum (fun j _ => he (h j)))
        (Finset.sum_le_sum (fun j _ => he (J j)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]; ring

theorem cut_inputPrecision_error (n R : ℕ) (h J : ℕ → ℚ)
    (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    ‖cut n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))-
      cut n R (fun j => (roundedCoefficient (inputPrecision R T ε Δ) h j:ℝ))
        (fun j => (roundedCoefficient (inputPrecision R T ε Δ) J j:ℝ))‖ ≤
      (Clock.hamiltonianTolerance T ε Δ:ℝ) := by
  apply (cut_rounding_error _ _ _ _ _).trans
  have h := (Rat.cast_le (K := ℝ)).mpr (Clock.coefficientBits_budget (R+(R-1))
    (Clock.hamiltonianTolerance T ε Δ) (Clock.inputTolerances_pos T ε Δ hT hε hΔ).1)
  push_cast at h
  simpa only [inputPrecision, Nat.cast_add] using h

theorem cut_rational_norm_le (n R : ℕ) (h J : ℕ → ℚ) :
    ‖cut n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))‖ ≤ (rationalNormalization R h J:ℝ) := by
  have h := cut_norm_le n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))
  simpa only [normalization, rationalNormalization, Rat.cast_add, Rat.cast_sum, Rat.cast_abs] using h

private theorem full_cut_of_eq (n R : ℕ) (h J : ℕ → ℝ) (he : R = n) (t : ℝ) (O : Spin n) :
    ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t O-
      (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t O‖ = 0 := by
  subst R
  exact full_cut_exact n h J t O

set_option backward.isDefEq.respectTransparency false in
/-- Automatic radius controls the original signed-time dynamics, including n=0 and n=1. -/
theorem automatic_locality (n : ℕ) (h J : ℕ → ℝ) (T ε Δ Jmax : ℚ)
    (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ (Jmax:ℝ)) (hJ : ∀ j, j+1 < n → |J j| ≤ (Jmax:ℝ)) :
    let R := Clock.localityRadius n T ε Δ Jmax
    let S : ℝ := Clock.coreWindow T ε Δ
    let ζ := if R = n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+S)*
      Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)
    0 ≤ ζ ∧ ((T:ℝ)+2*S)*ζ ≤ (ε:ℝ)/16 ∧
      ∀ t, |t| ≤ (T:ℝ)+S →
        ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
          (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t (single n .Y 0)‖ ≤ ζ := by
  let R := Clock.localityRadius n T ε Δ Jmax
  let S : ℝ := Clock.coreWindow T ε Δ
  have hS : 0 ≤ S := (Rat.cast_nonneg (K := ℝ)).mpr (Clock.coreWindow_pos T ε Δ hT hε hΔ).le
  have hT' : (0:ℝ) ≤ T := (Rat.cast_nonneg (K := ℝ)).mpr hT
  have hJ' : (0:ℝ) ≤ Jmax := (Rat.cast_nonneg (K := ℝ)).mpr hJmax
  have hε' : (0:ℝ) < ε := (Rat.cast_pos (K := ℝ)).mpr hε
  let ζ : ℝ := if R = n then 0 else 2*(Jmax:ℝ)*((T:ℝ)+S)*
    Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)
  change 0 ≤ ζ ∧ ((T:ℝ)+2*S)*ζ ≤ (ε:ℝ)/16 ∧ ∀ t, |t| ≤ (T:ℝ)+S →
    ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
      (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t (single n .Y 0)‖ ≤ ζ
  by_cases he : R = n
  · have hz : ζ = 0 := by simp only [ζ, if_pos he]
    rw [hz, mul_zero]
    refine ⟨le_rfl, by positivity, ?_⟩
    intro t _
    exact (full_cut_of_eq n R h J he t (single n .Y 0)).le
  · have hn : R < n := lt_of_le_of_ne (Clock.localityRadius_le n T ε Δ Jmax) he
    have hR := (Clock.localityRadius_proper n T ε Δ Jmax hn).1
    dsimp only [ζ]
    rw [if_neg he]
    refine ⟨by positivity, Clock.localityRadius_budget n T ε Δ Jmax hT hε hΔ hJmax hn, ?_⟩
    intro t ht
    apply (locality_bound n R h J hR hn Jmax hJ' hh hJ t).trans
    gcongr

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite rational data feeds the rounded clock with total deterministic
error 5ε/16. The full-system gap and density input are not replaced by surrogates. -/
theorem rounded_clock_budget (n : ℕ) (h J : ℕ → ℚ) (T ε Δ Jmax : ℚ)
    (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax)
    (P ρ σ : Spin n) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (hσ : σ.PosSemidef) (htσ : Matrix.trace σ = 1)
    (hκO : ‖single n .Y 0-P‖ ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (hκρ : Matrix.traceNorm (ρ-σ) ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (hgap : ObservableBohrGap (full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ)))
      (full_hermitian n _ _) (single n .Y 0) Δ) :
    let R := Clock.localityRadius n T ε Δ Jmax
    let bits := inputPrecision R T ε Δ
    let hhat := fun j => (roundedCoefficient bits h j:ℝ)
    let Jhat := fun j => (roundedCoefficient bits J j:ℝ)
    let α := roundedNormalization R bits h J+Clock.hamiltonianTolerance T ε Δ
    let p := Clock.clockParameters T ε Δ α
    |(∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics
        (full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))) (full_hermitian n _ _)).flow t
          (single n .Y 0)*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics (cut n R hhat Jhat)
        (cut_hermitian n R hhat Jhat)) (2^p.bits) p.m p.d (Clock.rationalNormalizer p.m p.d)
        T (Clock.coreWindow T ε Δ) P*σ)).re| ≤ 5*(ε:ℝ)/16 := by
  let R := Clock.localityRadius n T ε Δ Jmax
  let bits := inputPrecision R T ε Δ
  let hhat := fun j => (roundedCoefficient bits h j:ℝ)
  let Jhat := fun j => (roundedCoefficient bits J j:ℝ)
  have hh' (j : ℕ) (hj : j < n) : |(h j:ℝ)| ≤ (Jmax:ℝ) := by exact_mod_cast hh j hj
  have hJ' (j : ℕ) (hj : j+1 < n) : |(J j:ℝ)| ≤ (Jmax:ℝ) := by exact_mod_cast hJ j hj
  have hl := automatic_locality n (fun j => (h j:ℝ)) (fun j => (J j:ℝ))
    T ε Δ Jmax hT hε hΔ hJmax hh' hJ'
  have hb := hamiltonian_finite_input_clock_budget
    (full n (fun j => (h j:ℝ)) (fun j => (J j:ℝ)))
    (cut n R (fun j => (h j:ℝ)) (fun j => (J j:ℝ))) (cut n R hhat Jhat)
    (full_hermitian n _ _) (cut_hermitian n R _ _) (cut_hermitian n R hhat Jhat)
    (single n .Y 0) P ρ σ (by rw [single_norm]) hρ htρ hσ htσ
    T ε Δ (roundedNormalization R bits h J) hT hε hΔ
    (cut_rational_norm_le n R _ _) (cut_inputPrecision_error n R h J T ε Δ hT hε hΔ)
    hκO hκρ _ hl.1 hgap hl.2.2
  dsimp only at hb hl ⊢
  linarith [hl.2.1]

end
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain
