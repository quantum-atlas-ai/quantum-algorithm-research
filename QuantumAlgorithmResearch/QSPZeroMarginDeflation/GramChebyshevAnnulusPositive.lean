module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The exact open half-width and a closed inner contour with a positive
quantitative budget. Both statements use the original normalized profile. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gram_chebyshev_width_pos (d : ℕ) (η : ℝ) (hd : 0<d) (hη : 0<η) :
    0 < gramChebyshevWidth d η := by
  exact div_pos (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hη)))
    (by exact_mod_cast hd)

theorem gram_chebyshev_cosh_width (d : ℕ) (η : ℝ) (hd : 0<d) (hη : 0≤η) :
    Real.cosh ((d:ℝ)*gramChebyshevWidth d η) = 1+2*η := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he : (d:ℝ)*gramChebyshevWidth d η = 2*Real.arsinh (Real.sqrt η) := by
    unfold gramChebyshevWidth
    field_simp
  rw [he,Real.cosh_two_mul,Real.cosh_sq,Real.sinh_arsinh,Real.sq_sqrt hη]
  ring

theorem gram_chebyshev_cosh_le (d : ℕ) (η t : ℝ) (hd : 0<d) (hη : 0<η)
    (ht : |t| ≤ gramChebyshevWidth d η) : Real.cosh ((d:ℝ)*t) ≤ 1+2*η := by
  rw [← gram_chebyshev_cosh_width d η hd hη.le]
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (gram_chebyshev_width_pos d η hd hη).le)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)

theorem gram_chebyshev_cosh_lt (d : ℕ) (η t : ℝ) (hd : 0<d) (hη : 0<η)
    (ht : |t| < gramChebyshevWidth d η) : Real.cosh ((d:ℝ)*t) < 1+2*η := by
  rw [← gram_chebyshev_cosh_width d η hd hη.le]
  apply Real.cosh_lt_cosh.mpr
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (gram_chebyshev_width_pos d η hd hη).le)]
  exact mul_lt_mul_of_pos_left ht (by exact_mod_cast hd)

theorem gram_chebyshev_profile_re (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    (gramCauchyAnnulusProfile p η ζ).re =
      (1+η-(gramCauchyLaurent (generalFloorInput p) ζ).re)/generalFloorScale p := by
  rw [gram_cauchy_annulus_profile_eq_actual d p η ζ hζ]
  simp only [Complex.div_ofReal_re,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]

/-- G522: the smaller CLOSED annulus retains exactly eta/(2M). -/
theorem gram_chebyshev_closed_budget (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ)
    (hd : 0<d) (hη : 0<η)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (ζ : ℂ) (hζ : ζ ≠ 0) (ht : |Real.log ‖ζ‖| ≤ gramChebyshevWidth d (η/2)) :
    η/(2*generalFloorScale p) ≤ (gramCauchyAnnulusProfile p η ζ).re := by
  have hH := gram_chebyshev_actual_bound d p hP ζ hζ
  have hcosh := gram_chebyshev_cosh_le d (η/2) (Real.log ‖ζ‖) hd (by positivity) ht
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)
  rw [gram_chebyshev_profile_re d p η ζ hζ]
  have hh : η/2 ≤ 1+η-(gramCauchyLaurent (generalFloorInput p) ζ).re := by linarith
  simpa only [div_div] using div_le_div_of_nonneg_right hh hM.le

theorem gram_chebyshev_open_positive (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ)
    (hd : 0<d) (hη : 0<η)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (ζ : ℂ) (hζ : ζ ∈ gramChebyshevDomain d η) :
    0 < (gramCauchyAnnulusProfile p η ζ).re := by
  have hH := gram_chebyshev_actual_bound d p hP ζ hζ.1
  have hcosh := gram_chebyshev_cosh_lt d η (Real.log ‖ζ‖) hd hη hζ.2
  rw [gram_chebyshev_profile_re d p η ζ hζ.1]
  apply div_pos (by linarith)
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)

/-- G523: strict positivity and the SAME principal logarithm on the maximal open annulus. -/
theorem gram_chebyshev_open_certificate (d : ℕ) (p : Fin (d+1) → ℂ) (η : ℝ)
    (hd : 0<d) (hη : 0<η)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    (∀ ζ ∈ gramChebyshevDomain d η, 0<(gramCauchyAnnulusProfile p η ζ).re ∧
      gramCauchyAnnulusProfile p η ζ ≠ 0) ∧
    AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ))
      (gramChebyshevDomain d η) := by
  have hp := gram_chebyshev_open_positive d p η hd hη hP
  constructor
  · intro ζ hζ
    have hh := hp ζ hζ
    refine ⟨hh,?_⟩
    intro he
    rw [he,Complex.zero_re] at hh
    exact (lt_irrefl 0) hh
  · intro ζ hζ
    have ha : AnalyticAt ℂ (gramCauchyAnnulusProfile p η) ζ :=
      complex_laurent_analyticAt (generalFloorProfile p η) hζ.1
    exact ha.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hp ζ hζ)))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
