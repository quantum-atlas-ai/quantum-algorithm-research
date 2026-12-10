module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingEliminationTape
public import Mathlib.Algebra.BigOperators.Fin

/-!

# Bounded integer sampling scores from a floating conductance star
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Quantize one edge on the largest exponent's grid. A gap beyond the
mantissa width contributes zero without a large shift. -/
def floatingScore {p : ℕ} (top : ℤ) (x : ConductanceFloat p) : ℕ :=
  let gap := (top - x.exponent).toNat
  if p + 1 ≤ gap then 0 else x.mantissa.toNat >>> gap

theorem floatingScore_bound {p : ℕ} (top : ℤ) (x : ConductanceFloat p) :
    floatingScore top x < 2 ^ (p + 1) := by
  dsimp only [floatingScore]
  split
  · positivity
  · rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt x.mantissa.isLt

theorem floatingScore_self {p : ℕ} (x : ConductanceFloat p) :
    floatingScore x.exponent x = x.mantissa.toNat := by
  simp [floatingScore]

/-- The grid error is less than one score unit even if the small
mantissa was dropped outright. -/
theorem floatingScore_rounds {p : ℕ} (top : ℤ) (x : ConductanceFloat p) (hTop : x.exponent ≤ top) :
    let u := (2 : ℝ) ^ top
    (floatingScore top x : ℝ) * u ≤ x.value ∧ x.value < ((floatingScore top x : ℝ) + 1) * u := by
  let d := (top - x.exponent).toNat
  let a := x.mantissa.toNat
  have hd : (d : ℤ) = top - x.exponent := Int.toNat_of_nonneg (sub_nonneg.mpr hTop)
  have he : top = x.exponent + (d : ℤ) := by omega
  have hUnit : (2 : ℝ) ^ top = (2 : ℝ) ^ x.exponent * (2 : ℝ) ^ d := by
    nth_rw 1 [he]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hPos : 0 < (2 : ℝ) ^ x.exponent := by positivity
  have hQ : floatingScore top x = a / 2 ^ d := by
    change (if p + 1 ≤ d then 0 else a >>> d) = _
    by_cases hg : p + 1 ≤ d
    · rw [ite_eq_left hg, Nat.div_eq_of_lt
        (x.mantissa.isLt.trans_le (Nat.pow_le_pow_right (by decide) hg))]
    · rw [ite_eq_right hg, Nat.shiftRight_eq_div_pow]
  have hLow : a / 2 ^ d * 2 ^ d ≤ a := Nat.div_mul_le_self _ _
  have hHigh : a < (a / 2 ^ d + 1) * 2 ^ d :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hL : ((a / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ a := by exact_mod_cast hLow
  have hU : (a : ℝ) < (((a / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by exact_mod_cast hHigh
  change (floatingScore top x : ℝ) * (2 : ℝ) ^ top ≤ (a : ℝ) * (2 : ℝ) ^ x.exponent ∧
    (a : ℝ) * (2 : ℝ) ^ x.exponent < ((floatingScore top x : ℝ) + 1) * (2 : ℝ) ^ top
  rw [hUnit, hQ, mul_left_comm (↑(a / 2 ^ d) : ℝ), mul_left_comm ((↑(a / 2 ^ d) : ℝ) + 1),
    mul_comm (↑a : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hL hPos.le, mul_lt_mul_of_pos_left hU hPos⟩

/-- Scan a nonempty word table to pick its maximum exponent without
materializing a list. Charge one read and comparison for each new word. -/
noncomputable def scanFloatingTop {p q : ℕ} :
    (n : ℕ) → (Fin (n + 1) → PackedConductance p q) → ℤ × ℕ
  | 0, x => ((x 0).exponent.toInt, 1)
  | n + 1, x =>
    let (prior, visits) := scanFloatingTop n (fun i => x i.castSucc)
    (max prior (x (Fin.last (n + 1))).exponent.toInt, visits + 2)

/-- Scan the full table using one fixed accessor and the current index. -/
def scanFloatingTopIndexed {p q : ℕ} (n : ℕ) (x : Fin (n + 1) → PackedConductance p q) :
    ℤ × ℕ :=
  foldIndexed (α := fun _ => ℤ × ℕ) (n := n) ((x 0).exponent.toInt, 1) fun i (prior, visits) =>
    (max prior (x i.succ).exponent.toInt, visits + 2)

/-- The fixed-table scan agrees with the reference maximum and count. -/
@[csimp] theorem scanFloatingTop_eq_indexed : @scanFloatingTop = @scanFloatingTopIndexed := by
  funext p q n x
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPrefix := ih (fun i => x i.castSucc)
    unfold scanFloatingTopIndexed at hPrefix ⊢
    simp only [scanFloatingTop, foldIndexed_succ]
    rw [hPrefix]
    rfl

theorem scanFloatingTop_spec {p q n : ℕ} (x : Fin (n + 1) → PackedConductance p q) :
    let r := scanFloatingTop n x
    (∀ i, (x i).exponent.toInt ≤ r.1) ∧
      (∃ i, (x i).exponent.toInt = r.1) ∧ r.2 = 2 * n + 1 := by
  induction n with
  | zero =>
    exact ⟨fun i => by rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]; exact le_rfl, ⟨0, rfl⟩, rfl⟩
  | succ n ih =>
    let y (i : Fin (n + 1)) := x i.castSucc
    let last := Fin.last (n + 1)
    obtain ⟨hLe, ⟨i₀, hi₀⟩, hCount⟩ := ih y
    change (∀ i, (x i).exponent.toInt ≤ max (scanFloatingTop n y).1 (x last).exponent.toInt) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · refine Fin.lastCases (le_max_right _ _) fun i => (hLe i).trans (le_max_left _ _)
    · change ∃ i, (x i).exponent.toInt = max (scanFloatingTop n y).1 (x last).exponent.toInt
      rcases le_total (scanFloatingTop n y).1 (x last).exponent.toInt with h | h
      · exact ⟨last, (max_eq_right h).symm⟩
      · exact ⟨i₀.castSucc, hi₀.trans (max_eq_left h).symm⟩
    · change (scanFloatingTop n y).2 + 2 = _
      omega

/-- Build the actual score vector and its total in one pass. The total
is accumulated during storage, so the sampler needs no length scan. -/
noncomputable def buildFloatingScores {p q : ℕ} (top : ℤ) :
    (n : ℕ) → (Fin n → PackedConductance p q) → (Vector ℕ n × ℕ) × ℕ
  | 0, _ => ((#v[], 0), 0)
  | n + 1, x =>
    let ((prior, total), visits) := buildFloatingScores top n (fun i => x i.castSucc)
    let score := floatingScore top (x (Fin.last n)).decode
    ((prior.push score, total + score), visits + 3)

/-- Quantize the original table directly while filling the score vector. -/
def buildFloatingScoresIndexed {p q : ℕ} (top : ℤ) (n : ℕ)
    (x : Fin n → PackedConductance p q) : (Vector ℕ n × ℕ) × ℕ :=
  foldIndexed (α := fun n => (Vector ℕ n × ℕ) × ℕ) ((#v[], 0), 0)
    fun i ((prior, total), visits) =>
      let score := floatingScore top (x i).decode
      ((prior.push score, total + score), visits + 3)

/-- The compiled builder preserves the scores, total and visit count. -/
@[csimp] theorem buildFloatingScores_eq_indexed :
    @buildFloatingScores = @buildFloatingScoresIndexed := by
  funext p q top n x
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPrefix := ih (fun i => x i.castSucc)
    unfold buildFloatingScoresIndexed at hPrefix ⊢
    simp only [buildFloatingScores, foldIndexed_succ]
    rw [hPrefix]
    rfl

theorem buildFloatingScores_spec {p q n : ℕ} (top : ℤ) (x : Fin n → PackedConductance p q) :
    let r := buildFloatingScores top n x
    (∀ i : Fin n, r.1.1[i] = floatingScore top (x i).decode) ∧
      r.1.2 = ∑ i : Fin n, floatingScore top (x i).decode ∧ r.2 = 3 * n := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, by simp [buildFloatingScores], rfl⟩
  | succ n ih =>
    let y (i : Fin n) := x i.castSucc
    let prior := buildFloatingScores top n y
    let score := floatingScore top (x (Fin.last n)).decode
    obtain ⟨hAt, hTotal, hVisits⟩ := ih y
    refine ⟨fun i => ?_, ?_, ?_⟩
    · change (prior.1.1.push score)[i.val] = _
      by_cases hi : i.val < n
      · rw [Vector.getElem_push_lt hi]
        have hAddr : Fin.castSucc (⟨i.val, hi⟩ : Fin n) = i := Fin.ext rfl
        exact (hAt ⟨i.val, hi⟩).trans (by dsimp only [y]; rw [hAddr])
      · have hLast : i = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi))
        subst i
        change (prior.1.1.push score)[n] = score
        rw [Vector.getElem_push_eq]
    · change prior.1.2 + score = _
      rw [Fin.sum_univ_castSucc, hTotal]
    · change prior.2 + 3 = _
      rw [hVisits, Nat.mul_add, Nat.mul_one]

/-- The complete preprocessing of one nonempty star's ticket scores. -/
def prepareFloatingTickets {p q n : ℕ} (x : Vector (PackedConductance p q) (n + 1)) :
    (ℤ × Vector ℕ (n + 1) × ℕ) × ℕ :=
  let (top, scan) := scanFloatingTop n (fun i => x[i])
  let ((scores, total), build) := buildFloatingScores top (n + 1) (fun i => x[i])
  ((top, scores, total), scan + build)

theorem prepareFloatingTickets_spec {p q n : ℕ} (x : Vector (PackedConductance p q) (n + 1)) :
    let r := prepareFloatingTickets x
    (∀ i : Fin (n + 1), (x[i]).exponent.toInt ≤ r.1.1 ∧
      r.1.2.1[i] = floatingScore r.1.1 x[i].decode) ∧
      r.1.2.2 = ∑ i : Fin (n + 1), r.1.2.1[i] ∧
      2 ^ p ≤ r.1.2.2 ∧ r.1.2.2 ≤ (n + 1) * 2 ^ (p + 1) ∧ r.2 = 5 * n + 4 := by
  let top := (scanFloatingTop n (fun i => x[i])).1
  obtain ⟨hTop, ⟨i, hAt⟩, hScan⟩ := scanFloatingTop_spec (fun i => x[i])
  obtain ⟨hScores, hTotal, hBuild⟩ := buildFloatingScores_spec top (fun i => x[i])
  have hLarge : 2 ^ p ≤ floatingScore top x[i].decode := by
    change x[i].decode.exponent = top at hAt
    rw [← hAt, floatingScore_self]
    exact x[i].normalized
  refine ⟨fun j => ⟨hTop j, hScores j⟩, ?_, ?_, ?_, ?_⟩
  · simp only [prepareFloatingTickets, top, hScores, hTotal]
  · change 2 ^ p ≤ (buildFloatingScores top (n + 1) (fun i => x[i])).1.2
    rw [hTotal]
    exact hLarge.trans
      (single_le_sum (f := fun j : Fin (n + 1) => floatingScore top x[j].decode)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  · change (buildFloatingScores top (n + 1) (fun i => x[i])).1.2 ≤ _
    rw [hTotal]
    calc
      _ ≤ ∑ _ : Fin (n + 1), 2 ^ (p + 1) :=
        sum_le_sum fun j _ => (floatingScore_bound top x[j].decode).le
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  · change (scanFloatingTop n (fun i => x[i])).2 + (buildFloatingScores top (n + 1) (fun i => x[i])).2 = _
    omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
