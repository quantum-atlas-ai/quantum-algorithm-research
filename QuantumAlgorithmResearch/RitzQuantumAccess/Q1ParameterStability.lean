import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# Error transport from bounded integer cosine data

All three scalar formulas retain their actual signed parameter. The root proof
uses protected algebraic domains, not a differentiability assumption or a
numerical oracle. Parameter execution costs remain separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess

private theorem signed_sq_le_one (c : ℝ) (h₀ : -1 ≤ c) (h₁ : c ≤ 1) : c^2 ≤ 1 := by
  have hp : 0 ≤ (c+1)*(1-c) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hp]

/-- A global rational bound; no interval or nonzero-sum premise is required. -/
theorem q1_t_lipschitz (c d : ℝ) :
    |3*(1-c^2)/(1+2*c^2)-3*(1-d^2)/(1+2*d^2)| ≤ (9/2 : ℝ)*|c-d| := by
  let D := (1+2*c^2)*(1+2*d^2)
  have hc : 0 < 1+2*c^2 := by positivity
  have hd : 0 < 1+2*d^2 := by positivity
  have hD : 0 < D := mul_pos hc hd
  have hgap : 2*|c+d| ≤ D := by
    have habs : |c+d|^2 = (c+d)^2 := sq_abs _
    have h₁ := sq_nonneg (c-d)
    have h₂ := mul_nonneg (sq_nonneg c) (sq_nonneg d)
    have h₃ := sq_nonneg (|c+d|-1)
    dsimp [D]
    nlinarith only [habs,h₁,h₂,h₃]
  have he : 3*(1-c^2)/(1+2*c^2)-3*(1-d^2)/(1+2*d^2) =
      9*(d-c)*(d+c)/D := by
    dsimp [D]
    field_simp [hc.ne',hd.ne']
    ring
  rw [he]
  simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<9),
    abs_of_pos hD, abs_sub_comm d c, add_comm d c]
  apply (div_le_iff₀ hD).mpr
  have hm := mul_le_mul_of_nonneg_left hgap (abs_nonneg (c-d))
  nlinarith only [hm]

/-- The signed interval keeps both actual rational denominators at least three. -/
theorem q1_s_lipschitz (c d : ℝ) (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1)
    (hd₀ : -1 ≤ d) (hd₁ : d ≤ 1) :
    |12*(1+2*c^2)/(4-c^2)-12*(1+2*d^2)/(4-d^2)| ≤ 24*|c-d| := by
  have hcs := signed_sq_le_one c hc₀ hc₁
  have hds := signed_sq_le_one d hd₀ hd₁
  have hc3 : 3 ≤ 4-c^2 := by linarith
  have hd3 : 3 ≤ 4-d^2 := by linarith
  have hc : 0 < 4-c^2 := by linarith
  have hd : 0 < 4-d^2 := by linarith
  let D := (4-c^2)*(4-d^2)
  have hD9 : 9 ≤ D := by
    calc
      9 = (3:ℝ)*3 := by norm_num
      _ ≤ D := mul_le_mul hc3 hd3 (by norm_num) (by linarith)
  have hD : 0 < D := by linarith
  have hsum : |c+d| ≤ 2 := (abs_add_le c d).trans (by
    have hca : |c| ≤ 1 := abs_le.mpr ⟨hc₀,hc₁⟩
    have hda : |d| ≤ 1 := abs_le.mpr ⟨hd₀,hd₁⟩
    linarith)
  have he : 12*(1+2*c^2)/(4-c^2)-12*(1+2*d^2)/(4-d^2) =
      108*(c-d)*(c+d)/D := by
    dsimp [D]
    field_simp [hc.ne',hd.ne']
    ring
  rw [he]
  simp only [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<108),abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have hm₁ := mul_le_mul_of_nonneg_left hsum (abs_nonneg (c-d))
  have hm₂ := mul_le_mul_of_nonneg_left hD9 (abs_nonneg (c-d))
  nlinarith only [hm₁,hm₂]

/-- Protected root difference gives the signed r bound by pure algebra. -/
theorem q1_r_lipschitz (c d : ℝ) (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1)
    (hd₀ : -1 ≤ d) (hd₁ : d ≤ 1) :
    |3*c/Real.sqrt (4-c^2)-3*d/Real.sqrt (4-d^2)| ≤ (8/3 : ℝ)*|c-d| := by
  have hcs := signed_sq_le_one c hc₀ hc₁
  have hds := signed_sq_le_one d hd₀ hd₁
  let R := Real.sqrt (4-c^2)
  let S := Real.sqrt (4-d^2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hR2 : R^2 = 4-c^2 := Real.sq_sqrt (by linarith)
  have hS2 : S^2 = 4-d^2 := Real.sq_sqrt (by linarith)
  have hR : (3/2:ℝ) ≤ R := by nlinarith only [hR0,hR2,hcs]
  have hS : (3/2:ℝ) ≤ S := by nlinarith only [hS0,hS2,hds]
  have hRp : 0 < R := by linarith
  have hSp : 0 < S := by linarith
  have hrootR : Real.sqrt 3 ≤ R := Real.sqrt_le_sqrt (by linarith)
  have hrootS : Real.sqrt 3 ≤ S := Real.sqrt_le_sqrt (by linarith)
  have hRS : 3 ≤ R*S := by
    calc
      3 = Real.sqrt 3 * Real.sqrt 3 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      _ ≤ R*S := mul_le_mul hrootR hrootS (Real.sqrt_nonneg _) hR0
  have hRSp : 0 < R*S := mul_pos hRp hSp
  have hplus : 3 ≤ R+S := by linarith
  have hplusp : 0 < R+S := by linarith
  have hsum : |d+c| ≤ 2 := (abs_add_le d c).trans (by
    have hca : |c| ≤ 1 := abs_le.mpr ⟨hc₀,hc₁⟩
    have hda : |d| ≤ 1 := abs_le.mpr ⟨hd₀,hd₁⟩
    linarith)
  have hrootid : R-S = (d-c)*(d+c)/(R+S) := by
    apply (eq_div_iff hplusp.ne').mpr
    nlinarith only [hR2,hS2]
  have hrooterr : |R-S| ≤ (2/3:ℝ)*|c-d| := by
    rw [hrootid,abs_div,abs_mul,abs_sub_comm d c,abs_of_pos hplusp]
    apply (div_le_iff₀ hplusp).mpr
    have hm₁ := mul_le_mul_of_nonneg_left hsum (abs_nonneg (c-d))
    have hm₂ := mul_le_mul_of_nonneg_left hplus (abs_nonneg (c-d))
    nlinarith only [hm₁,hm₂]
  have hfirst : |3*(c-d)/R| ≤ 2*|c-d| := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos hRp]
    apply (div_le_iff₀ hRp).mpr
    have hm := mul_le_mul_of_nonneg_left hR (abs_nonneg (c-d))
    nlinarith only [hm]
  have hsecond : |3*d*(S-R)/(R*S)| ≤ (2/3:ℝ)*|c-d| := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos hRSp,abs_sub_comm S R]
    have hda : |d| ≤ 1 := abs_le.mpr ⟨hd₀,hd₁⟩
    calc
      _ ≤ (3*1*((2/3:ℝ)*|c-d|))/(R*S) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hda (by norm_num)) hrooterr
            (abs_nonneg _) (by norm_num)) hRSp.le
      _ = 2*|c-d|/(R*S) := by ring
      _ ≤ 2*|c-d|/3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hRS
      _ = _ := by ring
  have hid : 3*c/R-3*d/S = 3*(c-d)/R+3*d*(S-R)/(R*S) := by
    field_simp [hRp.ne',hSp.ne']
    ring
  change |3*c/R-3*d/S| ≤ _
  rw [hid]
  calc
    _ ≤ |3*(c-d)/R|+|3*d*(S-R)/(R*S)| := abs_add_le _ _
    _ ≤ 2*|c-d|+(2/3:ℝ)*|c-d| := add_le_add hfirst hsecond
    _ = _ := by ring

/-- Actual G26 cosine outputs supply both the full signed domain and all errors. -/
theorem q1_angle_parameter_error (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    let c := q1AliasCos N k
    let d := (q1AngleCosineNumerator N k a p b : ℝ)/(2:ℝ)^b
    let E := 2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)
    let t : ℝ → ℝ := fun x => 3*(1-x^2)/(1+2*x^2)
    let s : ℝ → ℝ := fun x => 12*(1+2*x^2)/(4-x^2)
    let r : ℝ → ℝ := fun x => 3*x/Real.sqrt (4-x^2)
    0 ≤ t d ∧ t d ≤ 3 ∧ 3 ≤ s d ∧ s d ≤ 12 ∧ |r d| ≤ 2 ∧
      |t d-t c| ≤ (9/2:ℝ)*E ∧ |s d-s c| ≤ 24*E ∧
      |r d-r c| ≤ (8/3:ℝ)*E := by
  dsimp only
  let c := q1AliasCos N k
  let d := (q1AngleCosineNumerator N k a p b : ℝ)/(2:ℝ)^b
  let E := 2/(2:ℝ)^b+1/(2:ℝ)^a+1/(2:ℝ)^(p+2)
  have hc : -1 ≤ c ∧ c ≤ 1 := q1_alias_cos_bounds N k
  have hd : -1 ≤ d ∧ d ≤ 1 := q1_angle_cosine_bounds N k a p b
  have herr : |d-c| ≤ E := q1_angle_cosine_error N k a p b
  have hcert := q1_alias_coupling_bound_signed d 0 hd.1 hd.2
    (by norm_num) (by norm_num) (Or.inr (by norm_num))
  dsimp only at hcert
  have hrabs : |3*d/Real.sqrt (4-d^2)| ≤ 2 := by
    have hsq := hcert.1.2.2.1
    have hab := sq_abs (3*d/Real.sqrt (4-d^2))
    have hn := abs_nonneg (3*d/Real.sqrt (4-d^2))
    nlinarith only [hsq,hab,hn]
  refine ⟨hcert.1.1,hcert.1.2.1,hcert.1.2.2.2.1,hcert.1.2.2.2.2,hrabs,?_,?_,?_⟩
  · exact (q1_t_lipschitz d c).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))
  · exact (q1_s_lipschitz d c hd.1 hd.2 hc.1 hc.2).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))
  · exact (q1_r_lipschitz d c hd.1 hd.2 hc.1 hc.2).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))

end QuantumAlgorithmResearch.RitzQuantumAccess
