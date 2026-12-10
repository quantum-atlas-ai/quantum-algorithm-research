import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloadProperties
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The actual retry cap is a small VALUE, rather than merely a short binary
encoding. The original writer returns eight times a precision index, whose
value is already bounded by the original scalar width. Thus a worst-case
sum of H^12 trial prices fits the frozen H^16 target without an expected-
attempt estimate. Actual termination, its receipt identity and the density
mass law must still be proved by the complete controller assembly.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.RetryResources
open Matrix Turing
open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule RawScheduleProducer.schedulePayloads

def scalarWidth (A Ω T E Z : BinaryRationalInput) : ℕ :=
  A.bits+Ω.bits+T.bits+E.bits+Z.bits+
    (computedRawSchedule A Ω T E Z).value.frequencyBits+1

theorem maximal_budget_eq_frozen (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ) :
    TrialResources.maximalBudget A Ω T E Z n p q i₀ w =
      NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^w-1)+1 :=
  Nat.add_comm _ _

/-- Both sides are actual integer/natural payload VALUES of the frozen
producer. This equation makes no inference from the length of cap.bits. -/
theorem retry_fuel_eq (A Ω T E Z : BinaryRationalInput) :
    (computedRawSchedule A Ω T E Z).value.retryFuel =
      8*(RawScheduleProducer.schedulePayloads A Ω T E Z).precisions 5 := by
  have hc := RawScheduleProducer.schedule_payloads_retry_output_cast A Ω T E Z
  rw [RawScheduleProducer.schedule_payloads_retry A Ω T E Z,
    RawScheduleProducer.schedule_payloads_output A Ω T E Z] at hc
  exact_mod_cast hc

/-- The existing all-node width theorem bounds the precision INDEX itself.
Multiplication by eight then bounds the actual retry cap uniformly. -/
theorem retry_value_width_bound :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      (computedRawSchedule A Ω T E Z).value.retryFuel ≤ C*scalarWidth A Ω T E Z := by
  obtain ⟨C,hC,hWidths⟩ := RawScheduleProducer.schedule_payloads_widths
  refine ⟨8*C,by omega,?_⟩
  intro A Ω T E Z
  have hp := (hWidths A Ω T E Z).2 (5 : Fin 6)
  have hp' : (RawScheduleProducer.schedulePayloads A Ω T E Z).precisions 5 ≤
      C*scalarWidth A Ω T E Z := by
    simpa only [RawScheduleProducer.schedule_payloads_output,scalarWidth] using hp
  rw [retry_fuel_eq]
  calc
    _ ≤ 8*(C*scalarWidth A Ω T E Z) := Nat.mul_le_mul_left 8 hp'
    _ = (8*C)*scalarWidth A Ω T E Z := by rw [Nat.mul_assoc]

theorem width_le_maximal_budget (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ) :
    scalarWidth A Ω T E Z ≤ TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
  have hb := NativeWord.original_budget_bounds A Ω T E Z n p q i₀ (2^w-1)
  have hW : (scalarWidth A Ω T E Z)^5 ≤
      NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^w-1) := hb.2.2.1
  have hm : NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^w-1) ≤
      TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
    unfold TrialResources.maximalBudget
    omega
  exact (Nat.le_pow (by decide : 0<5)).trans (hW.trans hm)

/-- This is stronger than the requested fourth-power envelope: k=1 works.
It holds for all raw inputs, hence in particular on every original physical
instance of the frozen controller. No cap/width/run certificate is supplied. -/
theorem retry_cap_linear :
    ∃ K : ℕ,0<K ∧ ∀ (A Ω T E Z : BinaryRationalInput) (n : ℕ)
      (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ),
      (computedRawSchedule A Ω T E Z).value.retryFuel+1 ≤
        K*TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
  obtain ⟨C,_hC,hC⟩ := retry_value_width_bound
  refine ⟨C+1,by omega,?_⟩
  intro A Ω T E Z n p q i₀ w
  have hw := width_le_maximal_budget A Ω T E Z n p q i₀ w
  have hc := (hC A Ω T E Z).trans (Nat.mul_le_mul_left C hw)
  have hH : 1 ≤ TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
    unfold TrialResources.maximalBudget
    omega
  calc
    _ ≤ C*TrialResources.maximalBudget A Ω T E Z n p q i₀ w+
        TrialResources.maximalBudget A Ω T E Z n p q i₀ w := Nat.add_le_add hc hH
    _ = (C+1)*TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by ring

/-- Pure natural arithmetic is isolated from the concrete machine and its
large schedule terms, so normalization does not expand any runtime program. -/
theorem retry_price_thirteenth (trialC cap K H : ℕ)
    (hcap : cap+1 ≤ K*H) :
    trialC*(cap+1)*H^12 ≤ trialC*K*H^13 := by
  calc
    _ ≤ trialC*(K*H)*H^12 :=
      Nat.mul_le_mul_right (H^12) (Nat.mul_le_mul_left trialC hcap)
    _ = trialC*K*H^13 := by ring

theorem capped_cost_absorb (setupC trialC cap K H : ℕ)
    (hH : 1 ≤ H) (hcap : cap+1 ≤ K*H) :
    setupC*H^3+trialC*(cap+1)*H^12 ≤ (setupC+trialC*K)*H^16 := by
  have ht := retry_price_thirteenth trialC cap K H hcap
  have h₃ : H^3 ≤ H^16 := pow_le_pow_right' hH (by decide : 3≤16)
  have h₁₃ : H^13 ≤ H^16 := pow_le_pow_right' hH (by decide : 13≤16)
  calc
    _ ≤ setupC*H^3+trialC*K*H^13 := Nat.add_le_add_left ht _
    _ ≤ setupC*H^16+trialC*K*H^16 :=
      Nat.add_le_add (Nat.mul_le_mul_left setupC h₃)
        (Nat.mul_le_mul_left (trialC*K) h₁₃)
    _ = (setupC+trialC*K)*H^16 := by rw [Nat.add_mul]

/-- A uniform original-input envelope for any already proved setup/trial
coefficients. The complete controller still has to deliver this real
worst-path sum; this theorem does not replace that execution proof. -/
theorem original_capped_cost_uniform (setupC trialC : ℕ) :
    ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput) (n : ℕ)
      (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ),
      let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ w
      setupC*H^3+trialC*((computedRawSchedule A Ω T E Z).value.retryFuel+1)*H^12 ≤ C*H^16 := by
  obtain ⟨K,_hK,hK⟩ := retry_cap_linear
  refine ⟨setupC+trialC*K+1,by omega,?_⟩
  intro A Ω T E Z n p q i₀ w
  dsimp only
  have hH : 1 ≤ TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
    unfold TrialResources.maximalBudget
    omega
  exact (capped_cost_absorb setupC trialC
    (computedRawSchedule A Ω T E Z).value.retryFuel K _ hH
      (hK A Ω T E Z n p q i₀ w)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem weighted_sum_le {α : Type} (xs : List α) (weight : α → ℝ)
    (cost : α → ℕ) (bound : ℕ)
    (hweight : ∀ x∈xs,0≤weight x) (hcost : ∀ x∈xs,cost x≤bound) :
    (xs.map (fun x => weight x*(cost x : ℝ))).sum ≤
      (xs.map weight).sum*(bound : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hweight x (List.mem_cons_self ..)
    have hc : (cost x : ℝ) ≤ (bound : ℝ) := by
      exact_mod_cast hcost x (List.mem_cons_self ..)
    have hrest := ih
      (fun y hy => hweight y (List.mem_cons_of_mem x hy))
      (fun y hy => hcost y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ weight x*(bound : ℝ)+(xs.map weight).sum*(bound : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hc hx) hrest
      _ = _ := by ring

/-- On the ACTUAL density run, positivity and total trace one are the
remaining semantic obligations. Zero-mass leaves are retained in xs; no
expected-attempt formula or independence of same-attempt costs is used. -/
theorem expectedClassical_le_of_pathwise {pc bankCount n : ℕ}
    (xs : List (HybridController.Execution pc bankCount n)) (bound : ℕ)
    (hweight : ∀ e∈xs,0≤(Matrix.trace e.last.quantum).re)
    (hmass : (xs.map (fun e => (Matrix.trace e.last.quantum).re)).sum=1)
    (hpaid : ∀ e∈xs,e.charge.classical≤bound) :
    HybridController.expectedClassical xs ≤ (bound : ℝ) := by
  have h := weighted_sum_le xs (fun e => (Matrix.trace e.last.quantum).re)
    (fun e => e.charge.classical) bound hweight hpaid
  simpa only [HybridController.expectedClassical,hmass,one_mul] using h

/-- The already proved real-step space theorem applies to the same worst-
path cost. Existing entrance storage is charged separately. This statement
needs the actual run bound; it cannot manufacture stopped output branches. -/
theorem prefix_space_of_capped_pathwise {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount) (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks setupC trialC cap K H entranceC : ℕ)
    (first : HybridController.Configuration pc bankCount n)
    (hH : 1≤H) (hcap : cap+1≤K*H)
    (hentry : HybridController.storedBits first.classical≤entranceC*H)
    (hpaid : ∀ e∈HybridController.run P B ticks first,
      e.charge.classical ≤ setupC*H^3+trialC*(cap+1)*H^12) :
    ∀ j≤ticks,∀ e∈HybridController.run P B j first,
      HybridController.storedBits e.last.classical≤(entranceC+setupC+trialC*K)*H^16 := by
  have hc := capped_cost_absorb setupC trialC cap K H hH hcap
  have hp := HybridController.Space.all_prefix_storage_le P B ticks
    (setupC*H^3+trialC*(cap+1)*H^12) first hpaid
  have h₁ : H≤H^16 := Nat.le_pow (by decide : 0<16)
  have he := hentry.trans (Nat.mul_le_mul_left entranceC h₁)
  intro j hj e heMem
  exact (hp j hj e heMem).trans (by nlinarith only [he,hc])

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.RetryResources
