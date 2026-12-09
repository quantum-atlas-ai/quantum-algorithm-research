module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointHistory

/-!

The two position slots of the hard instance expose only its paired
basis address and its forward or backward permutation neighbor.
-/

@[expose] public section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointSparse

open EndpointHistory

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The forward neighbor, whenever the clock has room for the next layer. -/
def successor {T : ℕ} (π : ℕ → Equiv.Perm I) (i : Fin T × I) (h : i.1.val + 1 < T) :
    Fin T × I :=
  (⟨i.1.val + 1, h⟩, π i.1.val i.2)

omit [Fintype I] [DecidableEq I] in
private theorem pred_succ {T : ℕ} (π : ℕ → Equiv.Perm I) (i j : Fin T × I)
    (hclock : 0 < j.1.val) (h : predecessor π j = i) :
    ∃ hnext : i.1.val + 1 < T, j = successor π i hnext := by
  have htime : j.1.val - 1 = i.1.val := congrArg (fun p : Fin T × I => p.1.val) h
  have he : i.1.val + 1 = j.1.val := by omega
  have hnext : i.1.val + 1 < T := he ▸ j.1.isLt
  refine ⟨hnext, Prod.ext (Fin.ext he.symm) ?_⟩
  have hv : (π (j.1.val - 1)).symm j.2 = i.2 := congrArg Prod.snd h
  rw [htime] at hv
  exact (Equiv.symm_apply_eq _).mp hv

omit [Fintype I] [DecidableEq I] in
/-- A positive-time predecessor is exactly the reverse of the legal forward edge. -/
theorem successor_relation {T : ℕ} (π : ℕ → Equiv.Perm I) (i j : Fin T × I) :
    (0 < j.1.val ∧ i = predecessor π j) ↔
      (∃ hi : i.1.val + 1 < T, j = successor π i hi) := by
  constructor
  · rintro ⟨hj, he⟩
    exact pred_succ π i j hj he.symm
  · rintro ⟨hi, he⟩
    subst j
    rcases i with ⟨k, x⟩
    simp [successor, predecessor]

/-- Both position interfaces use this two-slot table. A boundary slot
repeats the paired address when the history shift is absent. -/
def position {T : ℕ} (π : ℕ → Equiv.Perm I) :
    ((Fin T × I) ⊕ (Fin T × I)) → Fin 2 → ((Fin T × I) ⊕ (Fin T × I))
  | .inl i, slot =>
    .inr (if slot = 1 ∧ 0 < i.1.val then predecessor π i else i)
  | .inr i, slot =>
    .inl (if h : i.1.val + 1 < T then if slot = 1 then successor π i h else i else i)

omit [Fintype I] in
/-- The complete row support occurs within the two executable position
slots, including the first and last clock layers. -/
theorem position_covers {T : ℕ} (π : ℕ → Equiv.Perm I) (ρ : ℝ)
    (row col : (Fin T × I) ⊕ (Fin T × I)) (hn : hardMatrix T π ρ row col ≠ 0) :
    ∃ slot : Fin 2, position π row slot = col := by
  rcases row with i | i <;> rcases col with j | j
  · exact (hn rfl).elim
  · by_cases h : j = i
    · subst j
      exact ⟨0, by simp [position]⟩
    · by_cases hs : 0 < i.1.val ∧ j = predecessor π i
      · exact ⟨1, by simp [position, hs.1, hs.2]⟩
      · exfalso
        apply hn
        change (((1 / 2 : ℂ) • ((1 : Matrix _ _ ℂ) - (ρ : ℂ) • shift T π)) :
          Matrix (Fin T × I) (Fin T × I) ℂ) i j = 0
        simp [Ne.symm h, shift, hs]
  · by_cases h : i = j
    · subst j
      exact ⟨0, by simp [position]⟩
    · by_cases hs : 0 < j.1.val ∧ i = predecessor π j
      · obtain ⟨hh, he⟩ := pred_succ π i j hs.1 hs.2.symm
        exact ⟨1, by simp [position, hh, he]⟩
      · exfalso
        apply hn
        change (((1 / 2 : ℂ) • ((1 : Matrix _ _ ℂ) - (ρ : ℂ) • shift T π))ᴴ) i j = 0
        simp [Ne.symm h, shift, hs]
  · exact (hn rfl).elim

omit [Fintype I] in
/-- The dilation is Hermitian, so the same sparse position rule covers
column access as well as row access. -/
theorem hard_hermitian (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) :
    (hardMatrix T π ρ)ᴴ = hardMatrix T π ρ := by
  simp [hardMatrix, Matrix.fromBlocks_conjTranspose]

omit [Fintype I] in
/-- Every column also has no more than two nonzero entries. -/
theorem column_covers {T : ℕ} (π : ℕ → Equiv.Perm I) (ρ : ℝ)
    (row col : (Fin T × I) ⊕ (Fin T × I)) (hn : hardMatrix T π ρ row col ≠ 0) :
    ∃ slot : Fin 2, position π col slot = row := by
  apply position_covers π ρ col row
  intro hz
  apply hn
  have h := congrFun (congrFun (hard_hermitian T π ρ) row) col
  simpa [Matrix.conjTranspose_apply, hz] using h.symm

omit [DecidableEq I] in
/-- The hard matrix dimension counts both sectors of the same clock
and address space. -/
theorem hard_dimension (T : ℕ) :
    Fintype.card ((Fin T × I) ⊕ (Fin T × I)) = 2 * (T * Fintype.card I) := by
  simp [Fintype.card_sum, Fintype.card_prod, two_mul]

omit [Fintype I] [DecidableEq I] in
/-- At the chosen clock cut the exact endpoint event has exponentially
larger mass than the scale of a uniform-address guess. -/
theorem damping_tail_lower (K q : ℕ) (hK : 2 ≤ K) (ℓ : ℝ)
    (hq : (q : ℝ) ≤ K * ℓ / 16) :
    let ρ := 1 - (K : ℝ)⁻¹
    (1 - Real.exp (-2)) * Real.exp (-ℓ / 4) ≤
      (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K)) := by
  let ρ : ℝ := 1 - (K : ℝ)⁻¹
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hρhalf : 1 / 2 ≤ ρ := by
    have hi : (K : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hKr
    dsimp only [ρ]
    norm_num at hi
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by unfold ρ; linarith [inv_pos.2 hK0]
  have hlogu : Real.log ρ ≤ -(K : ℝ)⁻¹ := by
    have hl := Real.log_le_sub_one_of_pos hρ0
    dsimp only [ρ] at hl
    linarith
  have hlogl : -(2 * (K : ℝ)⁻¹) ≤ Real.log ρ := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hρ0)
    rw [Real.log_inv] at hl
    have he : ρ⁻¹ - 1 = (K : ℝ)⁻¹ / ρ := by
      apply (eq_div_iff hρ0.ne').2
      rw [sub_mul, inv_mul_cancel₀ hρ0.ne', one_mul]
      dsimp only [ρ]
      ring
    rw [he] at hl
    have hbound : (K : ℝ)⁻¹ / ρ ≤ 2 * (K : ℝ)⁻¹ := by
      apply (div_le_iff₀ hρ0).2
      have hmul := mul_le_mul_of_nonneg_right hρhalf (inv_nonneg.2 hK0.le)
      linarith
    linarith
  have hexp (n : ℕ) : (ρ ^ 2) ^ n = Real.exp ((2 * (n : ℝ)) * Real.log ρ) := by
    rw [← pow_mul, ← Real.exp_log hρ0, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_exp]
  have hstage : (ρ ^ 2) ^ K ≤ Real.exp (-2) := by
    rw [hexp, Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left hlogu (by positivity : (0 : ℝ) ≤ 2 * K)
    have hn : 2 * (K : ℝ) * -(K : ℝ)⁻¹ = -2 := by field_simp
    rwa [hn] at he
  have hcut : Real.exp (-ℓ / 4) ≤ (ρ ^ 2) ^ q := by
    rw [hexp, Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left hlogl (by positivity : (0 : ℝ) ≤ 2 * q)
    have hf := mul_le_mul_of_nonneg_right hq (inv_pos.2 hK0).le
    have hcancel : (K : ℝ) * ℓ / 16 * (K : ℝ)⁻¹ = ℓ / 16 := by field_simp
    rw [hcancel] at hf
    linarith
  have hden : 0 < 1 - (ρ ^ 2) ^ (q + K) := by
    apply sub_pos.2
    have hpow : ρ ^ 2 < 1 := by nlinarith
    exact pow_lt_one₀ (sq_nonneg _) hpow (by omega)
  have hpos : 0 ≤ 1 - Real.exp (-2) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))
  have hprod := mul_le_mul hcut (sub_le_sub_left hstage 1) hpos (by positivity : 0 ≤ (ρ ^ 2) ^ q)
  rw [mul_comm (Real.exp (-ℓ / 4))] at hprod
  change _ ≤ (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K))
  apply (le_div_iff₀ hden).2
  exact (mul_le_of_le_one_right (by positivity) (by linarith [pow_nonneg (sq_nonneg ρ) (q + K)])).trans hprod

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointSparse
