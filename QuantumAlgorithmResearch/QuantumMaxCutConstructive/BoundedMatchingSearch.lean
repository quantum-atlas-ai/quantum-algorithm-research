import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
import Qatlib.Papers.MUBCompletion26.Completion.MUB6A119Data
open Qatlib.Papers.MUBCompletion26.Completion
set_option backward.isDefEq.respectTransparency false
/-!
# Computable bounded matching exchanges

Candidates enumerate subsets of at most k edges via k rounds of insertion,
not by enumerating all subsets of the graph. The deterministic search uses
strict natural-weight improvements and internal fuel from the total input
weight. Correctness concerns this actual finite program; it does not yet
prove the alternating-window approximation ratio or TM0 bit-time costs.
-/

set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open ConservativeMatchingRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.BoundedMatchingSearch

section Subsets
variable {E : Type*} [DecidableEq E]

/-- Padded insertion words enumerate every subset of cardinality at most k.
Duplicates are allowed; no full powerset is materialized. -/
def subsets (edges : List E) : ℕ → List (Finset E)
  | 0 => [∅]
  | k + 1 =>
      let prev := subsets edges k
      prev ++ edges.flatMap (fun e => prev.map (fun S => insert e S))

/-- Exact coverage of the actual candidate generator, including empty sets,
duplicate input indices, and k=0. -/
theorem mem_subsets (edges : List E) (k : ℕ) (S : Finset E) :
    S ∈ subsets edges k ↔ (∀ e ∈ S, e ∈ edges) ∧ S.card ≤ k := by
  induction k generalizing S with
  | zero =>
    simp only [subsets, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · intro h
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp h.2)
  | succ k ih =>
    simp only [subsets, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · intro h
      rcases h with h | ⟨e, he, T, hT, rfl⟩
      · exact ⟨(ih S).mp h |>.1, ((ih S).mp h).2.trans (Nat.le_succ k)⟩
      · have ht := (ih T).mp hT
        refine ⟨?_, (Finset.card_insert_le e T).trans (Nat.add_le_add_right ht.2 1)⟩
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact he
        · exact ht.1 f hf
    · intro h
      by_cases hsmall : S.card ≤ k
      · exact Or.inl ((ih S).mpr ⟨h.1, hsmall⟩)
      · have hpos : 0 < S.card := by omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        refine Or.inr ⟨e, h.1 e he, S.erase e, ?_, Finset.insert_erase he⟩
        apply (ih (S.erase e)).mpr
        refine ⟨fun f hf => h.1 f (Finset.mem_of_mem_erase hf), ?_⟩
        rw [Finset.card_erase_of_mem he]
        omega

/-- Actual generated list size, counting duplicate and rejected candidates. -/
theorem subsets_length (edges : List E) (k : ℕ) :
    (subsets edges k).length = (edges.length + 1) ^ k := by
  induction k with
  | zero => simp [subsets]
  | succ k ih =>
    have hlen (l : List E) :
        (l.flatMap (fun e => (subsets edges k).map (fun S => insert e S))).length =
          l.length * (subsets edges k).length := by
      induction l with
      | nil => simp
      | cons e rest hr => simp [hr, Nat.add_mul]; omega
    simp only [subsets, List.length_append, hlen, ih, pow_succ]
    ring

end Subsets

section Search
variable {m : ℕ} {V : Type*} [DecidableEq V]
variable (src dst : Fin m → V)

instance independentDecidable (S : Finset (Fin m)) : Decidable (IndependentEdges src dst S) :=
  inferInstanceAs (Decidable (∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ EdgeAdjacent src dst e f))

/-- Every inserted edge is retained; precisely the conflicting/self old
edges are removed, matching the executable Python exchange rule. -/
def exchange (M K : Finset (Fin m)) : Finset (Fin m) :=
  K ∪ M.filter (fun e => ∀ f ∈ K, e ≠ f ∧ ¬ EdgeAdjacent src dst e f)

/-- Old edges actually charged to this insertion, including inserted old
edges themselves. The complementary filter is exactly the survivor bank. -/
def removed (M K : Finset (Fin m)) : Finset (Fin m) :=
  M.filter (fun e => ¬ (∀ f ∈ K, e ≠ f ∧ ¬ EdgeAdjacent src dst e f))

/-- Feasibility holds for the computed exchange itself. -/
theorem exchange_independent (M K : Finset (Fin m))
    (hM : IndependentEdges src dst M) (hK : IndependentEdges src dst K) :
    IndependentEdges src dst (exchange src dst M K) := by
  intro e he f hf hef
  rcases Finset.mem_union.mp he with he | he <;>
    rcases Finset.mem_union.mp hf with hf | hf
  · exact hK e he f hf hef
  · have hh := (Finset.mem_filter.mp hf).2 e he
    exact fun h => hh.2 (edgeAdjacent_symm src dst h)
  · exact ((Finset.mem_filter.mp he).2 f hf).2
  · exact hM e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hef

/-- Finite natural objective: all arithmetic inputs are actual weights. -/
def score (w : Fin m → ℕ) (M : Finset (Fin m)) : ℕ := ∑ e ∈ M, w e

/-- Exact accounting of the computed replacement, including common edges.
No disjointness between the original and inserted matching is assumed. -/
theorem exchange_score (w : Fin m → ℕ) (M K : Finset (Fin m)) :
    score w (exchange src dst M K) + score w (removed src dst M K) =
      score w M + score w K := by
  have hd : Disjoint K
      (M.filter (fun e => ∀ f ∈ K, e ≠ f ∧ ¬ EdgeAdjacent src dst e f)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact ((Finset.mem_filter.mp hf).2 e he).1 rfl
  unfold exchange removed score
  rw [Finset.sum_union hd]
  have hsplit := Finset.sum_filter_add_sum_filter_not M
    (fun e => ∀ f ∈ K, e ≠ f ∧ ¬ EdgeAdjacent src dst e f) w
  omega

/-- Deterministic list of all feasible insertions of at most k edges. -/
def candidates (k : ℕ) : List (Finset (Fin m)) :=
  (subsets (List.finRange m) k).filter (fun K => decide (IndependentEdges src dst K))

/-- First strict improvement; candidates are scanned in their actual order. -/
def findImprove (w : Fin m → ℕ) (M : Finset (Fin m)) : List (Finset (Fin m)) → Option (Finset (Fin m))
  | [] => none
  | K :: rest =>
      if score w M < score w (exchange src dst M K) then some K
      else findImprove w M rest

/-- Actual fuel-bounded program, with no correctness or optimum certificate. -/
def run (w : Fin m → ℕ) (k : ℕ) : ℕ → Finset (Fin m) → Finset (Fin m)
  | 0, M => M
  | fuel + 1, M =>
      match findImprove src dst w M (candidates src dst k) with
      | none => M
      | some K => run w k fuel (exchange src dst M K)

/-- Internal input-weight fuel; includes the final unsuccessful scan. -/
def solve (w : Fin m → ℕ) (k : ℕ) : Finset (Fin m) :=
  run src dst w k ((∑ e, w e) + 1) ∅

/-- Candidate membership is exactly feasibility and the insertion size bound. -/
theorem mem_candidates (k : ℕ) (K : Finset (Fin m)) :
    K ∈ candidates src dst k ↔ K.card ≤ k ∧ IndependentEdges src dst K := by
  simp [candidates, mem_subsets]

/-- The actual feasible-candidate list has at most (m+1)^k entries, counting
all duplicates before feasibility rejection. -/
theorem candidates_length (k : ℕ) :
    (candidates src dst k).length ≤ (m + 1) ^ k := by
  calc
    _ ≤ (subsets (List.finRange m) k).length := List.length_filter_le _ _
    _ = _ := by rw [subsets_length, List.length_finRange]

/-- A successful actual scan returns a listed insertion and strictly raises
its actual exchanged objective. -/
theorem findImprove_some (w : Fin m → ℕ) (M K : Finset (Fin m)) (cs : List (Finset (Fin m)))
    (h : findImprove src dst w M cs = some K) :
    K ∈ cs ∧ score w M < score w (exchange src dst M K) := by
  induction cs with
  | nil => simp [findImprove] at h
  | cons A rest ih =>
    simp only [findImprove] at h
    split_ifs at h with ha
    · cases h
      exact ⟨List.mem_cons_self, ha⟩
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1, hh.2⟩

/-- An unsuccessful actual scan checks every listed insertion. -/
theorem findImprove_none (w : Fin m → ℕ) (M : Finset (Fin m)) (cs : List (Finset (Fin m)))
    (h : findImprove src dst w M cs = none) :
    ∀ K ∈ cs, score w (exchange src dst M K) ≤ score w M := by
  induction cs with
  | nil => simp
  | cons A rest ih =>
    by_cases ha : score w M < score w (exchange src dst M A)
    · simp [findImprove, ha] at h
    · have ht : findImprove src dst w M rest = none := by
        simpa only [findImprove, if_neg ha] using h
      intro K hK
      rcases List.mem_cons.mp hK with rfl | hK
      · exact Nat.le_of_not_gt ha
      · exact ih ht K hK

/-- Every fuel-bounded result of the actual program is a matching. -/
theorem run_independent (w : Fin m → ℕ) (k fuel : ℕ) (M : Finset (Fin m))
    (hM : IndependentEdges src dst M) :
    IndependentEdges src dst (run src dst w k fuel M) := by
  induction fuel generalizing M with
  | zero => exact hM
  | succ fuel ih =>
    cases h : findImprove src dst w M (candidates src dst k) with
    | none => simpa only [run, h] using hM
    | some K =>
      simp only [run, h]
      have hc := (mem_candidates src dst k K).mp
        (findImprove_some src dst w M K _ h).1
      exact ih _ (exchange_independent src dst M K hM hc.2)

/-- The input sum bounds every natural matching score, including malformed
or nonmatching sets, so fuel correctness needs no supplied objective bound. -/
theorem score_le_total (w : Fin m → ℕ) (M : Finset (Fin m)) : score w M ≤ ∑ e, w e := by
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ M)

/-- Internal finite-potential argument: enough remaining fuel guarantees
that the actual returned state has no strictly improving listed exchange. -/
theorem run_terminal (w : Fin m → ℕ) (k fuel : ℕ) (M : Finset (Fin m))
    (hfuel : (∑ e, w e) < score w M + fuel) :
    findImprove src dst w (run src dst w k fuel M) (candidates src dst k) = none := by
  induction fuel generalizing M with
  | zero =>
    have hb := score_le_total w M
    omega
  | succ fuel ih =>
    cases h : findImprove src dst w M (candidates src dst k) with
    | none => simp only [run, h]
    | some K =>
      simp only [run, h]
      have hi := (findImprove_some src dst w M K _ h).2
      apply ih
      omega

/-- Unconditional feasibility and local optimality of the computed solver.
No optimum, local-optimality flag or fuel certificate is an input. -/
theorem solve_correct (w : Fin m → ℕ) (k : ℕ) :
    IndependentEdges src dst (solve src dst w k) ∧
      ∀ K : Finset (Fin m), IndependentEdges src dst K → K.card ≤ k →
        score w (exchange src dst (solve src dst w k) K) ≤ score w (solve src dst w k) := by
  refine ⟨run_independent src dst w k _ ∅ (independentEdges_empty src dst), ?_⟩
  have ht : findImprove src dst w (solve src dst w k) (candidates src dst k) = none := by
    apply run_terminal src dst w k ((∑ e, w e) + 1) ∅
    simp [score]
  intro K hK hk
  exact findImprove_none src dst w _ _ ht K ((mem_candidates src dst k K).mpr ⟨hk, hK⟩)

/-- Actual terminal exchange inequalities in the inserted/removed form
needed by the alternating-window charging argument. -/
theorem solve_exchange_charge (w : Fin m → ℕ) (k : ℕ) (K : Finset (Fin m))
    (hK : IndependentEdges src dst K) (hk : K.card ≤ k) :
    score w K ≤ score w (removed src dst (solve src dst w k) K) := by
  have ht := (solve_correct src dst w k).2 K hK hk
  have hs := exchange_score src dst w (solve src dst w k) K
  omega

/-- Computed index for the existing graph-state consumer. The proof field is
erased; candidate enumeration and all returned edge data remain computable. -/
def solveIndex (w : Fin m → ℕ) (k : ℕ) : GraphMatchingIndex src dst :=
  ⟨solve src dst w k, (solve_correct src dst w k).1⟩

/-- Actual natural weights from the existing rational conservative rule.
This value is computable and contains no optimality or local-search proof input. -/
def solveConservative (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ) : GraphMatchingIndex src dst :=
  solveIndex src dst (fun e => conservativeGainWeight (upper e) omega) k

/-- Same actual conservative solver, in the inserted/removed comparison
needed by the approximation proof. No ratio or optimum premise is supplied. -/
theorem solveConservative_charge (upper : Fin m → ℚ) (omega : ℚ) (k : ℕ) (K : Finset (Fin m))
    (hK : IndependentEdges src dst K) (hk : K.card ≤ k) :
    (∑ e ∈ K, conservativeGainWeight (upper e) omega) ≤
      ∑ e ∈ removed src dst (solveConservative src dst upper omega k).val K,
        conservativeGainWeight (upper e) omega :=
  solve_exchange_charge src dst (fun e => conservativeGainWeight (upper e) omega) k K hK hk

/-- The computed edge index feeds the original physical matching API. -/
theorem solveIndex_isValid [Fintype V] (hne : ∀ e, src e ≠ dst e) (w : Fin m → ℕ) (k : ℕ) :
    PhysicalGlobalState.IsValidMatching
      (graphMatchingCandidate src dst (solveIndex src dst w k)) :=
  graphMatchingCandidate_isValid src dst hne _

/-- Input-derived fuel is at most mW+1 when actual natural weights are bounded
by W. This is a recursion bound, not a TM0 bit-time theorem. -/
theorem fuel_le_of_weights_le (w : Fin m → ℕ) (W : ℕ) (hW : ∀ e, w e ≤ W) :
    (∑ e, w e) + 1 ≤ m * W + 1 := by
  have h := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hW e)
  simpa using Nat.add_le_add_right h 1

end Search
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.BoundedMatchingSearch
