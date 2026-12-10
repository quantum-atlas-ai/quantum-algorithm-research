import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerPlan
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchCost
set_option backward.isDefEq.respectTransparency false
/-! A uniform source-step bound for all operations of the fixed raw DAG. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
attribute [local irreducible] schedulePayloads

private theorem toNat_size_le (z : ℤ) : z.toNat.size ≤ z.natAbs.size := by
  cases z <;> simp

private theorem fraction_num_bound (x : RawScheduleFraction) (B : ℕ)
    (h : x.width + 1 ≤ B) : x.num.natAbs.size ≤ B := by
  have hn : x.num.natAbs.size ≤ x.width := Nat.le_max_left _ _
  omega

private theorem fraction_den_bound (x : RawScheduleFraction) (B : ℕ)
    (h : x.width + 1 ≤ B) : x.den.natAbs.size ≤ B := by
  have hd : x.den.natAbs.size ≤ x.width := Nat.le_max_right _ _
  omega

private theorem mul_width_add_one (K W : ℕ) (hW : 1 ≤ W) :
    K * W + 1 ≤ (K + 1) * W := by nlinarith

private theorem scaled_cube (K W : ℕ) :
    8388608 * ((K + 1) * W) ^ 3 = (8388608 * (K + 1) ^ 3) * W ^ 3 := by ring

private theorem list_sum_bound (xs : List ℕ) (B : ℕ) (h : ∀ x ∈ xs, x ≤ B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem fraction_recipe_budget_bound (s : SchedulePayloads) (r : FractionRecipe) (B : ℕ)
    (hf : ∀ i, (s.fractions i).width + 1 ≤ B) :
    fractionRecipeBudget r s ≤ 32768 * B ^ 2 := by
  rcases r with ⟨op, i, j⟩
  have hl := hf i
  have hr := hf j
  have hp : ((s.fractions i).width + (s.fractions j).width + 1) ^ 2 ≤
      (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hpl : ((s.fractions i).width + 1) ^ 2 ≤ B ^ 2 :=
    Nat.pow_le_pow_left hl 2
  cases op <;> dsimp only [fractionRecipeBudget]
  · have h := fadd_sub_budget_quadratic false (s.fractions i) (s.fractions j)
    nlinarith only [h, hp]
  · have h := fadd_sub_budget_quadratic true (s.fractions i) (s.fractions j)
    nlinarith only [h, hp]
  · have h := fmul_budget_quadratic (s.fractions i) (s.fractions j)
    nlinarith only [h, hp]
  · have h := fdiv_budget_quadratic (s.fractions i) (s.fractions j)
    nlinarith only [h, hp]
  · have h := fabs_budget_quadratic (s.fractions i)
    nlinarith only [h, hpl]
  · have h := finv_budget_quadratic (s.fractions i)
    nlinarith only [h, hpl]

theorem ordinary_segment_cost_bound (s : SchedulePayloads) (start count B : ℕ)
    (hf : ∀ i, (s.fractions i).width + 1 ≤ B) :
    ordinarySegmentBudget s start count ≤ count * (32768 * B ^ 2) := by
  have h := list_sum_bound
    ((List.range' start count).map (fun n => fractionRecipeBudget (fractionRecipeAt n) s))
    (32768 * B ^ 2) (by
      intro x hx
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      exact fraction_recipe_budget_bound s (fractionRecipeAt n) B hf)
  simpa only [ordinarySegmentBudget, List.length_map, List.length_range'] using h

theorem ordinary_dag_cost_bound (s : SchedulePayloads) (B : ℕ)
    (hf : ∀ i, (s.fractions i).width + 1 ≤ B) :
    ordinaryDAGCost s ≤ 1343488 * B ^ 2 := by
  have h₁ := ordinary_segment_cost_bound s 10 23 B hf
  have h₂ := ordinary_segment_cost_bound s 34 4 B hf
  have h₃ := ordinary_segment_cost_bound s 38 3 B hf
  have h₄ := ordinary_segment_cost_bound s 41 4 B hf
  have h₅ := ordinary_segment_cost_bound s 46 6 B hf
  have h₆ := ordinary_segment_cost_bound s 52 1 B hf
  dsimp only [ordinaryDAGCost]
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem precision_dag_cost_bound (A Ω T E Z : BinaryRationalInput) (B : ℕ)
    (hf : ∀ i, ((schedulePayloads A Ω T E Z).fractions i).width + 1 ≤ B)
    (hp : ∀ j, (schedulePayloads A Ω T E Z).precisions j ≤ B) :
    precisionDAGCost (schedulePayloads A Ω T E Z) ≤ 24576 * (B + 1) ^ 2 := by
  let s := schedulePayloads A Ω T E Z
  have hb : ∀ j : Fin 6,
      precisionMacroBound (s.fractions (precisionFraction j)).num
        (s.fractions (precisionFraction j)).den.toNat ≤ 4096 * (B + 1) ^ 2 := by
    intro j
    let x := s.fractions (precisionFraction j)
    have hv : x.Valid := schedule_payloads_valid A Ω T E Z (precisionFraction j)
    have hw : x.width + 1 ≤ B := hf (precisionFraction j)
    have hn : x.num.natAbs.size ≤ B := fraction_num_bound x B hw
    have hd : x.den.toNat.size ≤ B :=
      (toNat_size_le x.den).trans (fraction_den_bound x B hw)
    have hk : precisionValue x.num x.den.toNat ≤ B := by
      rw [valid_den_toNat x hv, schedule_payloads_precision_value A Ω T E Z j]
      exact hp j
    exact precision_macro_bound_quadratic x.num x.den.toNat B hn hd hk
  have h := list_sum_bound (List.ofFn (fun j : Fin 6 =>
    precisionMacroBound (s.fractions (precisionFraction j)).num
      (s.fractions (precisionFraction j)).den.toNat)) (4096 * (B + 1) ^ 2) (by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hb j)
  simpa only [precisionDAGCost, List.length_ofFn, ← Nat.mul_assoc] using h

theorem promotion_cost_bound (N D B : ℕ) (hN : N.size ≤ B) (hD : D.size ≤ B) :
    promotionCost N D ≤ 64 * (B + 1) ^ 3 := by
  have h₁ : 1 ≤ B + 1 := by omega
  have h₂ : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have h₃ : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  dsimp only [promotionCost]
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  nlinarith

theorem payload_bracket_size_bound (A Ω T E Z : BinaryRationalInput) (B : ℕ)
    (hf : ∀ i, ((schedulePayloads A Ω T E Z).fractions i).width + 1 ≤ B) :
    let s := schedulePayloads A Ω T E Z
    s.bracket.low.toNat.size ≤ B ∧ s.bracket.high.toNat.size ≤ B ∧
      s.bracket.scale.toNat.size ≤ B := by
  let s := schedulePayloads A Ω T E Z
  change s.bracket.low.toNat.size ≤ B ∧ s.bracket.high.toNat.size ≤ B ∧
    s.bracket.scale.toNat.size ≤ B
  have hh : (⟨s.bracket.high, s.bracket.scale⟩ : RawScheduleFraction).width + 1 ≤ B := by
    rw [schedule_payloads_node_33 A Ω T E Z]
    exact hf 33
  have hl : (⟨s.bracket.low, s.bracket.scale⟩ : RawScheduleFraction).width + 1 ≤ B := by
    rw [schedule_payloads_node_45 A Ω T E Z]
    exact hf 45
  exact ⟨(toNat_size_le s.bracket.low).trans (fraction_num_bound _ B hl),
    (toNat_size_le s.bracket.high).trans (fraction_num_bound _ B hh),
    (toNat_size_le s.bracket.scale).trans (fraction_den_bound _ B hh)⟩

theorem auxiliary_dag_cost_bound (A Ω T E Z : BinaryRationalInput) (B : ℕ)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (hf : ∀ i, ((schedulePayloads A Ω T E Z).fractions i).width + 1 ≤ B)
    (hp : ∀ j, (schedulePayloads A Ω T E Z).precisions j ≤ B) :
    auxiliaryDAGCost (schedulePayloads A Ω T E Z) ≤ 4325504 * (B + 1) ^ 3 := by
  let s := schedulePayloads A Ω T E Z
  let q := s.fractions 28
  have hw : q.width + 1 ≤ B := hf 28
  have hN : q.num.toNat.size ≤ B :=
    (toNat_size_le q.num).trans (fraction_num_bound q B hw)
  have hD : q.den.toNat.size ≤ B :=
    (toNat_size_le q.den).trans (fraction_den_bound q B hw)
  have hs := payload_bracket_size_bound A Ω T E Z B hf
  have he : bracketRecord q.num.toNat q.den.toNat (s.precisions 0) = s.bracket :=
    (schedule_payloads_bracket_record A Ω T E Z ha haw).symm
  have hb := bracket_macro_bound_cubic q.num.toNat q.den.toNat (s.precisions 0) B
    hN hD (hp 0) (by rw [he]; exact hs.1) (by rw [he]; exact hs.2.1)
  have hhi := promotion_cost_bound s.bracket.high.toNat s.bracket.scale.toNat B hs.2.1 hs.2.2
  have hlo := promotion_cost_bound s.bracket.low.toNat s.bracket.scale.toNat B hs.1 hs.2.2
  have hphase := phase_precision_macro_bound_quadratic (s.precisions 1) (s.precisions 2) B
    (hp 1) (hp 2)
  have hretry := retry_fuel_macro_bound_quadratic (s.precisions 5) B (hp 5)
  have h₁ : 1 ≤ B + 1 := by omega
  have h₂ : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith only [h₁]
  dsimp only [q] at hb
  change auxiliaryDAGCost s ≤ 4325504 * (B + 1) ^ 3
  dsimp only [auxiliaryDAGCost]
  nlinarith only [hb, hhi, hlo, hphase, hretry, h₂]

theorem complete_dag_cost_of_width (A Ω T E Z : BinaryRationalInput) (B : ℕ)
    (ha : 0 < A.value) (haw : A.value < Ω.value)
    (hf : ∀ i, ((schedulePayloads A Ω T E Z).fractions i).width + 1 ≤ B)
    (hp : ∀ j, (schedulePayloads A Ω T E Z).precisions j ≤ B) :
    completeDAGCost (schedulePayloads A Ω T E Z) ≤ 8388608 * (B + 1) ^ 3 := by
  have ho := ordinary_dag_cost_bound (schedulePayloads A Ω T E Z) B hf
  have hp' := precision_dag_cost_bound A Ω T E Z B hf hp
  have ha' := auxiliary_dag_cost_bound A Ω T E Z B ha haw hf hp
  have h₁ : 1 ≤ B + 1 := by omega
  have h₂ : B ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₃ : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith only [h₁]
  dsimp only [completeDAGCost]
  nlinarith only [ho, hp', ha', h₂, h₃]

theorem complete_dag_cost_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value →
      let s := schedulePayloads A Ω T E Z
      let W := A.bits + Ω.bits + T.bits + E.bits + Z.bits + s.output.frequencyBits + 1
      completeDAGCost s ≤ C * W ^ 3 := by
  obtain ⟨K, hK, hbounds⟩ := schedule_payloads_widths
  refine ⟨8388608 * (K + 1) ^ 3, by positivity, ?_⟩
  intro A Ω T E Z ha haw
  let s := schedulePayloads A Ω T E Z
  let W := A.bits + Ω.bits + T.bits + E.bits + Z.bits + s.output.frequencyBits + 1
  have hW : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  have hb := hbounds A Ω T E Z
  have hc := complete_dag_cost_of_width A Ω T E Z (K * W) ha haw hb.1 hb.2
  have hw : K * W + 1 ≤ (K + 1) * W := mul_width_add_one K W hW
  have hp := Nat.pow_le_pow_left hw 3
  change completeDAGCost s ≤ (8388608 * (K + 1) ^ 3) * W ^ 3
  calc
    completeDAGCost s ≤ 8388608 * (K * W + 1) ^ 3 := hc
    _ ≤ 8388608 * ((K + 1) * W) ^ 3 := Nat.mul_le_mul_left _ hp
    _ = (8388608 * (K + 1) ^ 3) * W ^ 3 := scaled_cube K W

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
