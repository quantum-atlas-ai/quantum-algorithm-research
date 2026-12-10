import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BoundedMatchingSearch
import Qatlib.Papers.MUBCompletion26.Completion.MUB6A119Data
open Qatlib.Papers.MUBCompletion26.Completion
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open ConservativeMatchingRounding BoundedMatchingSearch PhysicalGlobalState

-- Full candidate generator semantics, including duplicates and k=0.
example {E : Type*} [DecidableEq E] (edges : List E) (k : ℕ) (S : Finset E) :
    S ∈ subsets edges k ↔ (∀ e ∈ S, e ∈ edges) ∧ S.card ≤ k :=
  mem_subsets edges k S

example {E : Type*} [DecidableEq E] (edges : List E) (k : ℕ) :
    (subsets edges k).length = (edges.length + 1) ^ k := subsets_length edges k

-- Literal unconditional property of the computed solver. No optimum,
-- local-optimality flag, valid-result proof, or fuel certificate is an input.
example {m n : ℕ} (src dst : Fin m → Fin n) (w : Fin m → ℕ) (k : ℕ) :
    IndependentEdges src dst (solve src dst w k) ∧
      ∀ K : Finset (Fin m), IndependentEdges src dst K → K.card ≤ k →
        score w (exchange src dst (solve src dst w k) K) ≤ score w (solve src dst w k) :=
  solve_correct src dst w k

-- Internal input-derived potential ensures the same actual program returns
-- a terminal scan, rather than merely being fuel-bounded syntactically.
example {m n : ℕ} (src dst : Fin m → Fin n) (w : Fin m → ℕ) (k : ℕ) :
    findImprove src dst w (solve src dst w k) (candidates src dst k) = none := by
  apply run_terminal src dst w k ((∑ e, w e) + 1) ∅
  simp [score]

-- Exact inserted/removed score accounting, including shared old/new edges.
example {m n : ℕ} (src dst : Fin m → Fin n) (w : Fin m → ℕ) (M K : Finset (Fin m)) :
    score w (exchange src dst M K) + score w (removed src dst M K) = score w M + score w K :=
  exchange_score src dst w M K

-- Actual rational conservative weights feed the computed matching, with no
-- integer ratio assumption. This is the charge needed by a future cover proof.
example {m n : ℕ} (src dst : Fin m → Fin n) (upper : Fin m → ℚ)
    (omega : ℚ) (k : ℕ) (K : Finset (Fin m))
    (hK : IndependentEdges src dst K) (hk : K.card ≤ k) :
    (∑ e ∈ K, conservativeGainWeight (upper e) omega) ≤
      ∑ e ∈ removed src dst (solveConservative src dst upper omega k).val K,
        conservativeGainWeight (upper e) omega :=
  solveConservative_charge src dst upper omega k K hK hk

-- The actual computed index is accepted by the original physical API.
example {m n : ℕ} (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (w : Fin m → ℕ) (k : ℕ) :
    IsValidMatching (graphMatchingCandidate src dst (solveIndex src dst w k)) :=
  solveIndex_isValid src dst hne w k

example {m n : ℕ} (src dst : Fin m → Fin n) (k : ℕ) :
    (candidates src dst k).length ≤ (m + 1) ^ k := by
  simpa using candidates_length src dst k

example {m : ℕ} (w : Fin m → ℕ) (W : ℕ) (hW : ∀ e, w e ≤ W) :
    (∑ e, w e) + 1 ≤ m * W + 1 := by
  simpa using fuel_le_of_weights_le w W hW

private def pathSrc : Fin 3 → Fin 4 := ![0, 1, 2]
private def pathDst : Fin 3 → Fin 4 := ![1, 2, 3]
private def pathWeight : Fin 3 → ℕ := ![11, 15, 11]

-- Direct kernel reductions of the program, not oracle or Python results.
-- k=1 stops at a suboptimal matching; k=2 actually escapes that local optimum.
example : solve pathSrc pathDst pathWeight 1 = ({1} : Finset (Fin 3)) := by
  decide +kernel

example : solve pathSrc pathDst pathWeight 2 = ({0, 2} : Finset (Fin 3)) := by
  decide +kernel

example : score pathWeight (solve pathSrc pathDst pathWeight 1) <
    score pathWeight ({0, 2} : Finset (Fin 3)) := by
  decide +kernel

example :
    (solveConservative pathSrc pathDst (![-1 / 2, -1, -1 / 2] : Fin 3 → ℚ) (1 / 100) 1).val =
      ({1} : Finset (Fin 3)) := by
  decide +kernel

example : solve pathSrc pathDst pathWeight 0 = (∅ : Finset (Fin 3)) := by
  decide +kernel

example : solve pathSrc pathDst (fun _ => 0) 3 = (∅ : Finset (Fin 3)) := by
  decide +kernel

example : solve (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 (fun _ => 0) 2 = ∅ := by
  decide +kernel

example : (subsets ([0, 1, 2] : List (Fin 3)) 2).length = 16 := by
  decide +kernel

example : exchange pathSrc pathDst ({0, 2} : Finset (Fin 3)) {0} = {0, 2} ∧
    removed pathSrc pathDst ({0, 2} : Finset (Fin 3)) {0} = {0} := by
  decide +kernel
