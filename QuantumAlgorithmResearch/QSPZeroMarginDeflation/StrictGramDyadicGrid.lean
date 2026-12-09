module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Integer sampling at independent dyadic margin and coefficient accuracy.
A real sample majorant is dominated by the selected Nat grid, not executed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem degree_size_power (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hm := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    _ = 2 ^ (n.size - 1 + 1) := by congr 1; omega
    _ = 2 ^ (n.size - 1) * 2 := pow_succ _ _
    _ ≤ _ := by omega

theorem strict_gram_dyadic_grid_size (d u t : ℕ) :
    1 ≤ strictGramDyadicGrid d u t ∧ 2 * d < 2 ^ strictGramDyadicGrid d u t ∧
      2 ^ strictGramDyadicGrid d u t ≤ 1048576 * (d + 1) *
        (3 * (d + 1).size + u + t + 5) * 2 ^ ((u + 2) / 2) := by
  let C := 3 * (d + 1).size + u + t + 5
  have hd := degree_size_power (d + 1) (by omega)
  have hC := degree_size_power C (by dsimp only [C]; omega)
  have hsmall : 2 * d < 2 ^ ((d + 1).size + 1) := by
    rw [pow_succ]
    have h := Nat.lt_size_self (d + 1)
    omega
  refine ⟨by unfold strictGramDyadicGrid; omega, hsmall.trans_le ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (by unfold strictGramDyadicGrid; omega)
  · calc
      _ = 2 ^ 18 * 2 ^ (d + 1).size * 2 ^ ((u + 2) / 2) * 2 ^ C.size := by simp only [strictGramDyadicGrid, pow_add, C]
      _ ≤ 2 ^ 18 * (2 * (d + 1)) * 2 ^ ((u + 2) / 2) * (2 * C) := by gcongr
      _ = _ := by dsimp only [C]; ring

private theorem degree_inverse_sqrt (s : ℕ) :
    1 / Real.sqrt (1 / (2 : ℝ) ^ s) ≤ (2 : ℝ) ^ ((s + 1) / 2) := by
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  have hT : (0 : ℝ) < 2 ^ s := by positivity
  have hη : (0 : ℝ) < 1 / (2 : ℝ) ^ s := by positivity
  have hp : (2 : ℝ) ^ s ≤ R ^ 2 := by
    dsimp only [R]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : 1 ≤ (R * Real.sqrt (1 / (2 : ℝ) ^ s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη.le, ← mul_div_assoc]
    apply (le_div_iff₀ hT).mpr
    nlinarith
  have hprod : 1 ≤ R * Real.sqrt (1 / (2 : ℝ) ^ s) := by
    have hn : 0 ≤ R * Real.sqrt (1 / (2 : ℝ) ^ s) := by dsimp only [R]; positivity
    nlinarith
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hη)).mpr hprod

theorem strict_grid_majorant (d u t : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let η := 1 / (2 : ℝ) ^ (u + 1)
    65536 * (d : ℝ) / Real.sqrt η *
      (1 + Real.log (((d + 1 : ℕ) : ℝ) * (generalFloorScale p / (1 / (2 : ℝ) ^ t)) / η)) ≤
        ((2 ^ strictGramDyadicGrid d u t : ℕ) : ℝ) := by
  let s := u + 1
  let m := (d + 1).size
  let C := 3 * m + s + t + 4
  let D : ℝ := (d + 1 : ℕ)
  let T : ℝ := (2 : ℝ) ^ s
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  let η : ℝ := 1 / T
  let M := generalFloorScale p / (1 / (2 : ℝ) ^ t)
  have hD1 : 1 ≤ D := by dsimp only [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := by linarith
  have hdD : (d : ℝ) ≤ D := by dsimp only [D]; push_cast; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT1 : 1 ≤ T := by dsimp only [T]; exact one_le_pow₀ (by norm_num)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one hT).mpr (by linarith)
  have hMp2 : 2 ≤ generalFloorScale p := general_floor_scale_two_le p
  have hE1 : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  have hM2 : 2 ≤ M := by
    have heq : M = generalFloorScale p * (2 : ℝ)^t := by dsimp only [M]; field_simp
    rw [heq]
    exact hMp2.trans (le_mul_of_one_le_right (by linarith) hE1)
  have hM : 0 < M := by linarith
  have hscale := general_floor_scale_degree_bound d p hP
  have hDpow : D ≤ (2 : ℝ) ^ m := by dsimp only [D, m]; exact_mod_cast (Nat.lt_size_self (d + 1)).le
  have hCpow : (C : ℝ) ≤ (2 : ℝ) ^ C.size := by exact_mod_cast (Nat.lt_size_self C).le
  have hinv : 1 / Real.sqrt η ≤ R := degree_inverse_sqrt s
  have hratio : D * M / η ≤ (2 : ℝ) ^ (m * 3 + s + t + 3) := by
    calc
      _ = D * generalFloorScale p * (2 : ℝ)^t * T := by dsimp only [M, η]; field_simp
      _ ≤ D * (6 * D ^ 2) * (2 : ℝ)^t * T := by gcongr; exact hscale.1
      _ = 6 * D ^ 3 * (2 : ℝ)^t * T := by ring
      _ ≤ 8 * ((2 : ℝ)^m)^3 * (2 : ℝ)^t * T := by gcongr; norm_num
      _ = _ := by dsimp only [T, s]; simp only [pow_add, pow_mul]; norm_num; ring
  have hL : 1 + Real.log (D * M / η) ≤ (C : ℝ) := by
    have hh := Real.log_le_log (show 0 < D * M / η by positivity) hratio
    rw [Real.log_pow] at hh
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ (m * 3 + s + t + 3 : ℕ) by positivity)
    dsimp only [C]
    push_cast at hh hm ⊢
    linarith
  have hL0 : 0 ≤ 1 + Real.log (D * M / η) := by
    have hr : 1 ≤ D * M / η := (le_div_iff₀ hη).mpr (by nlinarith)
    linarith [Real.log_nonneg hr]
  have hfac : 65536 * (d : ℝ) / Real.sqrt η ≤ 65536 * D * R := by
    rw [div_eq_mul_one_div]
    gcongr
  calc
    _ ≤ (65536 * D * R) * (C : ℝ) := mul_le_mul hfac hL hL0 (by positivity)
    _ ≤ (2 : ℝ) ^ 18 * (2 : ℝ) ^ m * R * (2 : ℝ) ^ C.size := by gcongr; norm_num
    _ = (2 : ℝ) ^ (18 + m + (s + 1) / 2 + C.size) := by
      dsimp only [R]
      rw [pow_add, pow_add, pow_add]
    _ = _ := by
      push_cast
      congr 1
      change 18+m+(u+1+1)/2+(3*m+(u+1)+t+4).size =
        18+m+(u+2)/2+(3*m+u+t+5).size
      rw [show u+1+1=u+2 by omega, show 3*m+(u+1)+t+4=3*m+u+t+5 by omega]


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
