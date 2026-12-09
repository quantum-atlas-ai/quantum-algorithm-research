import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLocalBudget
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection

/-! Exact source-index recursion for all outer commutator choices. The actual
source-position tuple bridge is supplied separately; no positions are merged. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

def localTailMass (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    ℕ → Matrix (V → Fin 2) (V → Fin 2) ℂ → ℝ
  | 0, P => ‖P‖
  | m+1, P => ∑ i, localTailMass H m (H i * P - P * H i)

/-- s is the current support-cardinality bound, not a Hamiltonian norm. -/
def localExtension (localStrength : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | s, m+1 => localExtension localStrength (s+1) m * (2*s*localStrength)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem localExtension_nonneg (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (s m : ℕ) : 0 ≤ localExtension localStrength s m := by
  induction m generalizing s with
  | zero => simp [localExtension]
  | succ m ih =>
    exact mul_nonneg (ih (s+1)) (by positivity)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem localExtension_ascFactorial (localStrength : ℝ) (s m : ℕ) :
    localExtension localStrength s m =
      (2*localStrength)^m*(s.ascFactorial m : ℝ) := by
  induction m generalizing s with
  | zero => simp [localExtension]
  | succ m ih =>
    have hn : s*(s+1).ascFactorial m = s.ascFactorial (m+1) := by
      rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]
    have hc : (s : ℝ)*((s+1).ascFactorial m : ℝ) = (s.ascFactorial (m+1) : ℝ) := by
      exact_mod_cast hn
    rw [localExtension, ih, pow_succ]
    calc
      _ = ((2*localStrength)^m*(2*localStrength))*
          ((s : ℝ)*((s+1).ascFactorial m : ℝ)) := by ring
      _ = _ := by rw [hc]

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem localExtension_two (localStrength : ℝ) (m : ℕ) :
    localExtension localStrength 2 m = 2^m*((m+1).factorial : ℝ)*localStrength^m := by
  have ht : (2 : ℕ).ascFactorial m = (m+1).factorial := by
    simpa only [Nat.factorial_one, Nat.one_mul, Nat.add_comm] using
      Nat.factorial_mul_ascFactorial 1 m
  rw [localExtension_ascFactorial, ht, mul_pow]
  ring

theorem localTailMass_nonneg
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (m : ℕ)
    (P : Matrix (V → Fin 2) (V → Fin 2) ℂ) : 0 ≤ localTailMass H m P := by
  induction m generalizing P with
  | zero => exact norm_nonneg _
  | succ m ih => exact Finset.sum_nonneg (fun i _ => ih _)

theorem localTailMass_zero
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (m : ℕ) :
    localTailMass H m 0 = 0 := by
  induction m with
  | zero => simp [localTailMass]
  | succ m ih => simp [localTailMass, ih]

omit [Fintype ι] in
theorem nonzero_commutator_support_growth
    {S T : Finset V} {X P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hX : TensorSupported T X) (hP : TensorSupported S P) (hT : T.card ≤ 2)
    (hne : X*P-P*X ≠ 0) :
    TensorSupported (T ∪ S) (X*P-P*X) ∧ (T ∪ S).card ≤ S.card+1 := by
  refine ⟨tensorSupported_commutator hX hP, ?_⟩
  have ht : ∃ v ∈ T, v ∈ S := by
    by_contra h
    have hd : Disjoint T S := Finset.disjoint_left.mpr (by
      intro v hvT hvS
      exact h ⟨v, hvT, hvS⟩)
    have hc := tensorSupported_commute_of_disjoint hd hX hP
    exact hne (sub_eq_zero.mpr hc.eq)
  obtain ⟨v, hvT, hvS⟩ := ht
  have hi : 0 < (T ∩ S).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvT,hvS⟩⟩
  have hu := Finset.card_union_add_card_inter T S
  omega

/-- Every outer choice consumes the actual one-step incidence bound.
A zero intermediate matrix is handled before support growth is charged. -/
theorem localTailMass_bound
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (support : ι → Finset V)
    (hH : ∀ i, TensorSupported (support i) (H i)) (hcard : ∀ i, (support i).card ≤ 2)
    (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (hinc : ∀ v, (∑ i, if v ∈ support i then ‖H i‖ else 0) ≤ localStrength)
    (m s : ℕ) {S : Finset V} {P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hP : TensorSupported S P) (hS : S.card ≤ s) :
    localTailMass H m P ≤ localExtension localStrength s m*‖P‖ := by
  induction m generalizing s S P with
  | zero => simp [localTailMass, localExtension]
  | succ m ih =>
    have hpoint (i : ι) :
        localTailMass H m (H i*P-P*H i) ≤
          localExtension localStrength (s+1) m*‖H i*P-P*H i‖ := by
      by_cases hz : H i*P-P*H i = 0
      · rw [hz, localTailMass_zero, norm_zero, mul_zero]
      · obtain ⟨hsupp,hsize⟩ :=
          nonzero_commutator_support_growth (hH i) hP (hcard i) hz
        exact ih (s+1) hsupp (by omega)
    have hc := tensor_local_commutator_sum H support hH localStrength hinc hP
    have hs : (2 : ℝ)*(S.card : ℝ)*localStrength*‖P‖ ≤
        2*(s : ℝ)*localStrength*‖P‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by norm_num)) hlocal)
        (norm_nonneg _)
    calc
      _ ≤ ∑ i, localExtension localStrength (s+1) m*‖H i*P-P*H i‖ :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = localExtension localStrength (s+1) m*(∑ i, ‖H i*P-P*H i‖) := by
        rw [Finset.mul_sum]
      _ ≤ localExtension localStrength (s+1) m*(2*(s : ℝ)*localStrength*‖P‖) :=
        mul_le_mul_of_nonneg_left (hc.trans hs) (localExtension_nonneg _ hlocal _ _)
      _ = _ := by rw [localExtension]; ring

/-- Sum over every original inner source, with its own genuine support. -/
theorem localTailMass_all_roots_bound
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (support : ι → Finset V)
    (hH : ∀ i, TensorSupported (support i) (H i)) (hcard : ∀ i, (support i).card ≤ 2)
    (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (hinc : ∀ v, (∑ i, if v ∈ support i then ‖H i‖ else 0) ≤ localStrength)
    (p : ℕ) :
    (∑ i, localTailMass H p (H i)) ≤
      2^p*((p+1).factorial : ℝ)*(∑ i, ‖H i‖)*localStrength^p := by
  calc
    _ ≤ ∑ i, localExtension localStrength 2 p*‖H i‖ :=
      Finset.sum_le_sum (fun i _ =>
        localTailMass_bound H support hH hcard localStrength hlocal hinc p 2 (hH i) (hcard i))
    _ = localExtension localStrength 2 p*(∑ i, ‖H i‖) := by rw [Finset.mul_sum]
    _ = _ := by rw [localExtension_two]; ring

#print axioms localTailMass
#print axioms localExtension
#print axioms localExtension_nonneg
#print axioms localExtension_ascFactorial
#print axioms localExtension_two
#print axioms localTailMass_nonneg
#print axioms localTailMass_zero
#print axioms nonzero_commutator_support_growth
#print axioms localTailMass_bound
#print axioms localTailMass_all_roots_bound
end TrotterLongRangeResearch
