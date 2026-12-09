import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Natural alias frequencies and the unique coarse constant mode

All statements concern the actual integer labels, not a freely chosen cosine.
The natural representative can be negative in cosine; both fine aliases and
the double-angle coarse symbol are identified without a recentering assumption.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- The two aliases have exactly the intended integer labels. -/
theorem q1_alias_index_val (N : ℕ) (e : Fin 2) (k : Fin N) :
    (q1AliasIndex N e k).val = k.val + N * e.val := rfl

/-- Natural coarse-frequency cosines belong to the full signed interval. -/
theorem q1_alias_cos_bounds (N : ℕ) (k : Fin N) :
    -1 ≤ q1AliasCos N k ∧ q1AliasCos N k ≤ 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The low fine alias has the natural coarse representative's cosine. -/
theorem q1_alias_cos_low (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicCos (2 * N) (q1AliasIndex N 0 k) = q1AliasCos N k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold q1PeriodicCos q1PeriodicAngle q1AliasCos
  congr 1
  rw [q1_alias_index_val]
  norm_num
  field_simp [hN]

/-- The second fine alias changes the cosine's sign, rather than its magnitude. -/
theorem q1_alias_cos_high (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicCos (2 * N) (q1AliasIndex N 1 k) = -q1AliasCos N k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have ha : q1PeriodicAngle (2 * N) (q1AliasIndex N 1 k) =
      Real.pi * (k.val : ℝ) / (N : ℝ) + Real.pi := by
    unfold q1PeriodicAngle
    rw [q1_alias_index_val]
    push_cast
    norm_num
    field_simp [hN]
  rw [q1PeriodicCos, ha, Real.cos_add_pi]
  rfl

/-- The actual coarse symbol is the double-angle symbol of the same label. -/
theorem q1_alias_cos_coarse (N : ℕ) (k : Fin N) :
    q1PeriodicCos N k = 2 * (q1AliasCos N k) ^ 2 - 1 := by
  have ha : q1PeriodicAngle N k = 2 * (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    unfold q1PeriodicAngle
    ring
  rw [q1PeriodicCos, ha, Real.cos_two_mul]
  rfl

/-- Every nonconstant natural coarse frequency has cosine strictly inside the
squared endpoint bound. No nonzero-mode promise is added to the grid model. -/
theorem q1_alias_cos_sq_lt_one (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    (q1AliasCos N k) ^ 2 < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hk0 : 0 < k.val := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hk
    apply Fin.ext
    simpa using h
  have hkr : (0 : ℝ) < k.val := by exact_mod_cast hk0
  have hkl : (k.val : ℝ) < N := by exact_mod_cast k.isLt
  have hpos : 0 < Real.pi * (k.val : ℝ) / (N : ℝ) :=
    div_pos (mul_pos Real.pi_pos hkr) hN
  have hlt : Real.pi * (k.val : ℝ) / (N : ℝ) < Real.pi := by
    apply (div_lt_iff₀ hN).2
    exact mul_lt_mul_of_pos_left hkl Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hp := Real.sin_sq_add_cos_sq (Real.pi * (k.val : ℝ) / (N : ℝ))
  unfold q1AliasCos
  nlinarith [sq_pos_of_pos hs]

/-- The only actual coarse label with endpoint squared cosine is the constant. -/
theorem q1_alias_cos_sq_eq_one_iff (N : ℕ) [NeZero N] (k : Fin N) :
    (q1AliasCos N k) ^ 2 = 1 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    exact (ne_of_lt (q1_alias_cos_sq_lt_one N k hk)) h
  · rintro rfl
    simp [q1AliasCos]

end QuantumAlgorithmResearch.RitzQuantumAccess
