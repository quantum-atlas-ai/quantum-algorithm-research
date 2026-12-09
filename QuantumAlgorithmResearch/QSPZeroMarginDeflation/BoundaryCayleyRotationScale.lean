import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-! Bounds for the fixed shared integer quotient. No contact-unitarity hypothesis
is used: positivity of the denominator alone suffices. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The complete seven scalar bounds for the actual fixed shift and quotient. -/
theorem boundary_cayley_rotation_scale_bounds
    (r : BoundaryCayleyContactResult) (s : ℕ) (hE : 0 < r.etaDen) :
    let k := boundaryCayleyRotationShift r s
    let h := boundaryCayleyRotationQuotient r s
    let γ := boundaryCayleyRotationGamma r s
    0 < h ∧ r.etaDen^2*h ≤ 2^k ∧ 2^k-r.etaDen^2*h < r.etaDen^2 ∧
    0 < γ ∧ γ ≤ 1 ∧ 0 ≤ 1-γ ∧ 1-γ < 1/(2:ℝ)^(s+4) := by
  let k := boundaryCayleyRotationShift r s
  let d := r.etaDen^2
  let n := 2^k
  let h := n/d
  have hd : 0 < d := pow_pos hE 2
  have hsize : d < 2^(2*r.etaDen.size) := by
    dsimp only [d]
    calc
      r.etaDen^2 < (2^r.etaDen.size)^2 :=
        Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide)
      _ = 2^(2*r.etaDen.size) := by rw [Nat.mul_comm 2, pow_mul]
  have hfit : d ≤ n := hsize.le.trans (Nat.pow_le_pow_right (by decide) (by
    dsimp only [k, boundaryCayleyRotationShift]; omega))
  have hh : 0 < h := Nat.div_pos hfit hd
  have hmul : d*h ≤ n := Nat.mul_div_le n d
  have hrem : n-d*h < d := by
    have heq := Nat.mod_add_div n d
    have hlt := Nat.mod_lt n hd
    dsimp only [h]
    omega
  have hn : (0:ℝ) < 2^k := by positivity
  have hncast : (n:ℝ) = (2:ℝ)^k := by simp only [n, Nat.cast_pow, Nat.cast_ofNat]
  have hmulR : ((d*h:ℕ):ℝ) ≤ (2:ℝ)^k := by
    rw [← hncast]
    exact_mod_cast hmul
  have hgamma : boundaryCayleyRotationGamma r s = ((d*h:ℕ):ℝ)/(2:ℝ)^k := rfl
  have hpos : 0 < boundaryCayleyRotationGamma r s := by
    rw [hgamma]
    exact div_pos (by exact_mod_cast Nat.mul_pos hd hh) hn
  have hone : boundaryCayleyRotationGamma r s ≤ 1 := by
    rw [hgamma]
    exact (div_le_one hn).mpr hmulR
  have hgap : 1-boundaryCayleyRotationGamma r s = ((n-d*h:ℕ):ℝ)/(2:ℝ)^k := by
    rw [hgamma, Nat.cast_sub hmul, hncast]
    field_simp
  have hsmall : (d:ℝ)/(2:ℝ)^k < 1/(2:ℝ)^(s+4) := by
    have hdR : (d:ℝ) < (2:ℝ)^(2*r.etaDen.size) := by exact_mod_cast hsize
    have hp : (0:ℝ) < 2^(s+4) := by positivity
    apply (div_lt_div_iff₀ hn hp).mpr
    have hpow : (2:ℝ)^k = (2:ℝ)^(2*r.etaDen.size)*(2:ℝ)^(s+4) := by
      rw [← pow_add]
      congr 1
      dsimp only [k, boundaryCayleyRotationShift]
      omega
    rw [one_mul, hpow]
    exact mul_lt_mul_of_pos_right hdR hp
  refine ⟨hh, hmul, hrem, hpos, hone, sub_nonneg.mpr hone, ?_⟩
  calc
    1-boundaryCayleyRotationGamma r s = ((n-d*h:ℕ):ℝ)/(2:ℝ)^k := hgap
    _ < (d:ℝ)/(2:ℝ)^k := (div_lt_div_iff_of_pos_right hn).mpr (by exact_mod_cast hrem)
    _ < 1/(2:ℝ)^(s+4) := hsmall

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
