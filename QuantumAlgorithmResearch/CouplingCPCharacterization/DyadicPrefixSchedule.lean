import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixRotation
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixPattern
set_option backward.isDefEq.respectTransparency false
/-! # The actual MSB-first rational request schedule

These are data requests, including p=0/1. They do not include the physical
outer-pattern test/uncompute words or assert a complete row isometry.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- One row's actual level/prefix loop, with only zero-mass subtrees skipped. -/
def rowPrefixSchedule (row : List ℚ) (s : ℕ) : List (ℕ × ℕ × ℚ) :=
  (List.range s).flatMap (fun level =>
    (List.range (2^level)).filterMap (fun pref =>
      (prefixRequest row (s-level-1) pref).map (fun p => (s-level-1,pref,p))))

def reversePrefixSchedule {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) :
    List (Fin n × ℕ × ℕ × ℚ) :=
  (List.finRange n).flatMap (fun a =>
    (rowPrefixSchedule (rationalReverseRow P π a) (rowAddressBits n)).map
      (fun (bit,pref,p) => (a,bit,pref,p)))

theorem rowPrefixSchedule_request (row : List ℚ) (s bit pref : ℕ) (p : ℚ)
    (h : (bit,pref,p) ∈ rowPrefixSchedule row s) : prefixRequest row bit pref = some p := by
  simp only [rowPrefixSchedule, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨level, _, j, _, hj⟩ := h
  cases hr : prefixRequest row (s-level-1) j with
  | none => simp [hr] at hj
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl,rfl,rfl⟩
    exact hr

theorem rowPrefixSchedule_probability (row : List ℚ) (hn : ∀ x ∈ row, 0 ≤ x)
    (s bit pref : ℕ) (p : ℚ) (h : (bit,pref,p) ∈ rowPrefixSchedule row s) :
    p = prefixProbability row bit pref ∧ 0 ≤ p ∧ p ≤ 1 :=
  (prefix_request_endpoint row hn bit pref).2 p (rowPrefixSchedule_request row s bit pref p h)

theorem reversePrefixSchedule_request {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (a : Fin n) (bit pref : ℕ) (p : ℚ) (h : (a,bit,pref,p) ∈ reversePrefixSchedule P π) :
    prefixRequest (rationalReverseRow P π a) bit pref = some p ∧
    p = prefixProbability (rationalReverseRow P π a) bit pref ∧ 0 ≤ p ∧ p ≤ 1 := by
  simp only [reversePrefixSchedule, List.mem_flatMap, List.mem_map] at h
  obtain ⟨b,_,⟨i,j,r⟩,hr,heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨rowPrefixSchedule_request _ _ _ _ _ hr,
    rowPrefixSchedule_probability _ (rationalReverseRow_nonneg P π hP hπ _) _ _ _ _ hr⟩

private theorem prefix_width_sum (s : ℕ) : ((List.range s).map (fun i => 2^i)).sum = 2^s-1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih, pow_succ]
    have hp : 0 < 2^s := pow_pos (by decide) _
    omega

theorem rowPrefixSchedule_length_le (row : List ℚ) (s : ℕ) :
    (rowPrefixSchedule row s).length ≤ 2^s-1 := by
  have aux (levels : List ℕ) :
      (levels.flatMap (fun level => (List.range (2^level)).filterMap
        (fun pref => (prefixRequest row (s-level-1) pref).map
          (fun p => (s-level-1,pref,p))))).length ≤ (levels.map (fun i => 2^i)).sum := by
    induction levels with
    | nil => simp
    | cons level levels ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have h := List.length_filterMap_le (l := List.range (2^level))
        (f := fun pref => (prefixRequest row (s-level-1) pref).map (fun p => (s-level-1,pref,p)))
      simp only [List.length_range] at h
      omega
  simpa only [rowPrefixSchedule, prefix_width_sum] using aux (List.range s)

theorem reversePrefixSchedule_length_le {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) :
    (reversePrefixSchedule P π).length ≤ rowRotationSlots n := by
  have aux (as : List (Fin n)) :
      (as.flatMap (fun a => (rowPrefixSchedule (rationalReverseRow P π a) (rowAddressBits n)).map
        (fun (bit,pref,p) => (a,bit,pref,p)))).length ≤ as.length*(2^rowAddressBits n-1) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.add_mul, Nat.one_mul] at ih ⊢
      have h := rowPrefixSchedule_length_le (rationalReverseRow P π a) (rowAddressBits n)
      omega
  simpa [reversePrefixSchedule, rowRotationSlots] using aux (List.finRange n)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
