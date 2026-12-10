import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshContinuation
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedMixedState
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # The actual full step repeated after BOTH terminal retry outcomes

The finite tree is a denotation of the compact repeat controller. It is not
claimed to be a polynomial-storage representation. Success and final failure
both continue; all measurement histories and zero-weight leaves are retained.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open ContextualSource
open scoped BigOperators Classical

private noncomputable def continueBoth {I : Type*} (next : ObservedCircuit I) :
    ObservedCircuit I → ObservedCircuit I
  | .halt _ => next
  | .step s p => .step s (continueBoth next p)
  | .measure k label p => .measure k label (fun o => continueBoth next (p o))
  | .project P p q => .project P (continueBoth next p) (continueBoth next q)

private theorem continueBoth_wellFormed {I : Type*} [Fintype I] [DecidableEq I]
    (p next : ObservedCircuit I) (hp : observedWellFormed p) (hn : observedWellFormed next) :
    observedWellFormed (continueBoth next p) := by
  induction p with
  | halt b => exact hn
  | step s p ih =>
    cases s with
    | gate U => exact ⟨hp.1, ih hp.2⟩
    | query => exact ih hp
  | measure k label p ih => exact fun o => ih o (hp o)
  | project P p q ihp ihq => exact ⟨hp.1, ihp hp.2.1, ihq hp.2.2⟩

private theorem continueBoth_relabel {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (p next : ObservedCircuit I) :
    relabelObserved e (continueBoth next p) = continueBoth (relabelObserved e next) (relabelObserved e p) := by
  induction p with
  | halt b => rfl
  | step s p ih => cases s <;> simp only [continueBoth, relabelObserved, ih]
  | measure k label p ih => simp only [continueBoth, relabelObserved, ih]
  | project P p q ihp ihq => simp only [continueBoth, relabelObserved, ihp, ihq]

private theorem leafMap_query {D : ℕ} (p : ObservedCircuit (Fin D)) (A : Operator D) :
    leafMap (.step .query p) A = leafMap p A := by
  rw [leafMap_eq_list, leafMap_eq_list]
  simp only [observedKrausLeaves, List.map_map, Function.comp_def, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend,
    Matrix.mul_one]

private theorem leafMap_project {D : ℕ} (P : Operator D) (p q : ObservedCircuit (Fin D)) (A : Operator D) :
    leafMap (.project P p q) A =
      leafMap p ((1 - P) * A * (1 - P).conjTranspose) + leafMap q (P * A * P.conjTranspose) := by
  rw [leafMap_eq_list, leafMap_eq_list, leafMap_eq_list]
  simp only [observedKrausLeaves, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem continueBoth_map {D : ℕ} (p next : ObservedCircuit (Fin D)) (A : Operator D) :
    leafMap (continueBoth next p) A = leafMap next (leafMap p A) := by
  induction p generalizing A with
  | halt b => simp only [continueBoth, leafMap_halt]
  | step s p ih =>
    cases s with
    | gate U => simp only [continueBoth, leafMap_gate]; exact ih _
    | query => simp only [continueBoth, leafMap_query]; exact ih _
  | measure k label p ih =>
    simp only [continueBoth, leafMap_measure, map_sum]
    apply Finset.sum_congr rfl
    intro o _
    exact ih o _
  | project P p q ihp ihq =>
    simp only [continueBoth, leafMap_project, map_add]
    rw [ihp, ihq]

/-- Exactly m copies of the actual step. Every old final true/false halt is
replaced by the next step; a false retry outcome never aborts the outer loop. -/
noncomputable def compilerRepeatedProgram (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k : ℕ) : ℕ → ObservedCircuit (Reg (compilerQubits n q degree))
  | 0 => .halt true
  | m + 1 => continueBoth (compilerGraphStepProgram n q degree hn rows k)
      (compilerRepeatedProgram n q degree hn rows k m)

/-- Public structural equation for the same repeat, using the pinned
continuation interface. The executed definition and both terminal branches
are unchanged. This equation appends one step after the first m steps. -/
theorem compilerRepeatedProgram_succ_continue (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k m : ℕ) :
    compilerRepeatedProgram n q degree hn rows k (m + 1) =
      continueObserved (compilerRepeatedProgram n q degree hn rows k m)
        (fun _ => compilerGraphStepProgram n q degree hn rows k) := by
  change continueBoth _ (compilerRepeatedProgram n q degree hn rows k m) = _
  generalize compilerRepeatedProgram n q degree hn rows k m = p
  induction p with
  | halt b => rfl
  | step s p ih => simp only [continueBoth, continueObserved, ih]
  | measure a label p ih => simp only [continueBoth, continueObserved, ih]
  | project P p r ihp ihr => simp only [continueBoth, continueObserved, ihp, ihr]

theorem compilerRepeatedProgram_wellFormed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    observedWellFormed (compilerRepeatedProgram n q degree hn rows k m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    exact continueBoth_wellFormed _ _ ih
      (compilerGraphStepProgram_wellFormed G q degree hn rows hrows hmem hdegree k)

/-- A genuine CPTP channel derived from the entire executed repeat tree. -/
noncomputable def compilerRepeatedChannel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  (observedInstrument 1 (by simp)
    (relabelObserved (bitVecEquiv _) (compilerRepeatedProgram n q degree hn rows k m))
    (relabelObserved_wellFormed _ _
      (compilerRepeatedProgram_wellFormed G q degree hn rows hrows hmem hdegree k m))).forget

theorem compilerRepeatedChannel_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k 0).map A = A :=
  labelQuantumMap_halt true A

/-- All-physical, all-complex composition identity, proved from the syntax.
It does not assume clean closure, success, or an abstract bind law. -/
theorem compilerRepeatedChannel_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k (m + 1)).map A =
      (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map A) := by
  change leafMap (relabelObserved (bitVecEquiv _) (continueBoth _ _)) A = _
  rw [continueBoth_relabel, continueBoth_map]
  rfl

private theorem continueBoth_trace_cost {I : Type*} [Fintype I] [DecidableEq I]
    (p next : ObservedCircuit I) (ψ : Qatlib.Foundations.PureStateMath.QState I) (t : BranchTrace I)
    (ht : t ∈ observedTraces 1 (continueBoth next p) ψ) :
    ∃ u ∈ observedTraces 1 p ψ, ∃ v ∈ observedTraces 1 next u.state,
      t.queries = u.queries + v.queries ∧ t.gates = u.gates + v.gates ∧
        t.measurements = u.measurements + v.measurements := by
  induction p generalizing ψ t with
  | halt b =>
    refine ⟨⟨ψ, b, 0, 0, 0, []⟩, by simp [observedTraces], t, ht, ?_⟩
    simp
  | step s p ih =>
    cases s with
    | gate U =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := ih _ _ hs
      refine ⟨{ u with gates := u.gates + 1 }, List.mem_map.mpr ⟨u, hu, rfl⟩, v, hv, ?_⟩
      dsimp
      omega
    | query =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := ih _ _ hs
      refine ⟨{ u with queries := u.queries + 1 }, List.mem_map.mpr ⟨u, hu, rfl⟩, v, hv, ?_⟩
      dsimp
      omega
  | measure k label p ih =>
    obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := ih o _ _ hs
    refine ⟨{ u with measurements := u.measurements + 1, outcomes := (k, o.val) :: u.outcomes },
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨o, rfl⟩, List.mem_map.mpr ⟨u, hu, rfl⟩⟩, v, hv, ?_⟩
    dsimp
    omega
  | project P p q ihp ihq =>
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := ihp _ _ hs
      refine ⟨{ u with measurements := u.measurements + 1, outcomes := (2, 0) :: u.outcomes },
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u, hu, rfl⟩)), v, hv, ?_⟩
      dsimp
      omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := ihq _ _ hs
      refine ⟨{ u with measurements := u.measurements + 1, outcomes := (2, 1) :: u.outcomes },
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)), v, hv, ?_⟩
      dsimp
      omega

/-- Every actual syntactic path, including impossible zero-weight outcomes
and every final retry failure, pays m times the proved full-step bill. -/
theorem compiler_repeated_paths (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (k m : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerRepeatedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) := by
  induction m with
  | zero =>
    intro ψ t ht
    simp only [compilerRepeatedProgram, observedTraces, List.mem_singleton] at ht
    subst t
    simp
  | succ m ih =>
    intro ψ t ht
    obtain ⟨u, hu, v, hv, hq, hg, hm⟩ := continueBoth_trace_cost _ _ ψ t ht
    obtain ⟨huq, hug, hum⟩ := ih ψ u hu
    obtain ⟨hvq, hvg, hvm⟩ := compiler_graph_step_paths n q degree hn rows hdegree hmax k u.state v hv
    refine ⟨by omega, ?_, ?_⟩
    · calc
        t.gates = u.gates + v.gates := hg
        _ ≤ _ := Nat.add_le_add hug hvg
        _ = _ := (Nat.succ_mul m _).symm
    · calc
        t.measurements = u.measurements + v.measurements := hm
        _ ≤ _ := Nat.add_le_add hum hvm
        _ = _ := (Nat.succ_mul m _).symm

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
