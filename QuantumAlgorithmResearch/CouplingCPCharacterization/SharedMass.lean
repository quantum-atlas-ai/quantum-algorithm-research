import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixSchedule
set_option backward.isDefEq.respectTransparency false
/-! # Raw squared masses of the actual signed rational direction

The shared-basis input need not be normalized. The emitted probabilities
use raw subtree quotients; only the ideal amplitudes divide by sqrt(T).
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical

def directionMass (v : List ℚ) : List ℚ := v.map (fun x => x*x)
def directionNormSq (v : List ℚ) : ℚ := (directionMass v).sum

theorem directionMass_nonneg (v : List ℚ) : ∀ x ∈ directionMass v, 0 ≤ x := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact mul_self_nonneg y

theorem directionNormSq_nonneg (v : List ℚ) : 0 ≤ directionNormSq v :=
  List.sum_nonneg (directionMass_nonneg v)

theorem directionNormSq_eq_zero (v : List ℚ) :
    directionNormSq v = 0 ↔ ∀ x ∈ v, x = 0 := by
  induction v with
  | nil => simp [directionNormSq, directionMass]
  | cons x v ih =>
    have hv := directionNormSq_nonneg v
    change x*x + directionNormSq v = 0 ↔ _
    constructor
    · intro h
      have hx : x*x = 0 := le_antisymm (by linarith) (mul_self_nonneg x)
      have ht : directionNormSq v = 0 := by linarith
      simpa [List.mem_cons, (mul_self_eq_zero.mp hx)] using ih.mp ht
    · intro h
      have hx : x = 0 := h x (by simp)
      have ht := ih.mpr (fun y hy => h y (by simp [hy]))
      simp [hx, ht]

theorem directionNormSq_pos (v : List ℚ) (hv : ∃ x ∈ v, x ≠ 0) : 0 < directionNormSq v := by
  have hn := directionNormSq_nonneg v
  apply lt_of_le_of_ne hn
  intro hz
  obtain ⟨x,hx,hne⟩ := hv
  exact hne ((directionNormSq_eq_zero v).mp hz.symm x hx)

theorem direction_request (v : List ℚ) (r bit pref : ℕ) (p : ℚ)
    (h : (bit,pref,p) ∈ rowPrefixSchedule (directionMass v) r) :
    p = prefixMass (directionMass v) bit (2*pref+1) /
      prefixMass (directionMass v) (bit+1) pref ∧ 0 ≤ p ∧ p ≤ 1 :=
  rowPrefixSchedule_probability _ (directionMass_nonneg v) _ _ _ _ h

theorem direction_root_amplitude (v : List ℚ) (r : ℕ) (hs : v.length ≤ 2^r)
    (hv : ∃ x ∈ v, x ≠ 0) :
    Real.sqrt (prefixMass (directionMass v) r 0 : ℝ) /
      Real.sqrt (directionNormSq v : ℝ) = 1 := by
  have hp : 0 < (directionNormSq v : ℝ) := by exact_mod_cast directionNormSq_pos v hv
  rw [prefixMass_root _ r (by simpa [directionMass] using hs)]
  exact div_self (ne_of_gt (Real.sqrt_pos.mpr hp))

theorem direction_branch_amplitudes (v : List ℚ) (bit pref : ℕ) :
    (Real.sqrt (prefixMass (directionMass v) (bit+1) pref : ℝ) /
      Real.sqrt (directionNormSq v : ℝ)) *
        Real.sqrt (1-(prefixProbability (directionMass v) bit pref : ℝ)) =
      Real.sqrt (prefixMass (directionMass v) bit (2*pref) : ℝ) /
        Real.sqrt (directionNormSq v : ℝ) ∧
    (Real.sqrt (prefixMass (directionMass v) (bit+1) pref : ℝ) /
      Real.sqrt (directionNormSq v : ℝ)) *
        Real.sqrt (prefixProbability (directionMass v) bit pref : ℝ) =
      Real.sqrt (prefixMass (directionMass v) bit (2*pref+1) : ℝ) /
        Real.sqrt (directionNormSq v : ℝ) := by
  obtain ⟨hl,hr⟩ := prefix_branch_amplitudes (directionMass v) (directionMass_nonneg v) bit pref
  constructor <;> rw [div_mul_eq_mul_div]
  · rw [hl]
  · rw [hr]

theorem direction_signed_amplitude (v : List ℚ) (x : ℚ) :
    (if x < 0 then (-1 : ℝ) else 1) *
      (Real.sqrt ((x*x : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ)) =
        (x : ℝ) / Real.sqrt (directionNormSq v : ℝ) := by
  rw [Rat.cast_mul, ← pow_two, Real.sqrt_sq_eq_abs]
  by_cases hx : x < 0
  · have hr : (x : ℝ) < 0 := by exact_mod_cast hx
    simp [hx, abs_of_neg hr, neg_div]
  · have hr : 0 ≤ (x : ℝ) := by exact_mod_cast (le_of_not_gt hx)
    simp [hx, abs_of_nonneg hr]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
