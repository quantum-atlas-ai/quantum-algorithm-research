import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveMatchingRatio
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedSingletPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Computed cardinality matching and the actual singlet gate branch

Unit natural weights feed the already proved bounded matcher. The unweighted
singlet energy is m/4+3|M|/4, so its cardinality ratio implies an additive
3m/(4(k+1)) loss. The canonical matching list, finite singlet word and encoding
are computable; quality is proved on the actual decoded basis average.
No polynomial dependence on k or actual machine bit-time is asserted.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch ConstructiveMatchingRatio ExecutableUPM FixedSingletPreparation
open ActualBasisPreparation FixedGateExecution FiniteSamplingEnergy FiniteAlgorithmContract

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedSingletMatching

variable {n m : ℕ} (src dst : Fin m → Fin n)

/-- Only actual endpoint arrays and an exchange parameter are inputs. -/
def index (k : ℕ) : GraphMatchingIndex src dst := solveIndex src dst (fun _ => 1) k

def matching (k : ℕ) : List (Fin n × Fin n) := canonicalMatching src dst (index src dst k)

def word (k : ℕ) (bits : Reg n) : List (LocalGate n) := singletWord bits (matching src dst k)
def output (k : ℕ) (bits : Reg n) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (word src dst k bits)

theorem cardinality_ratio (k : ℕ) (j : GraphMatchingIndex src dst) :
    k * j.val.card ≤ (k + 1) * (index src dst k).val.card := by
  simpa [score, index, solveIndex] using solve_ratio src dst (fun _ => 1) k j.val j.property

/-- The real cardinality deficit follows for every legal comparator. -/
theorem cardinality_gap (k : ℕ) (j : GraphMatchingIndex src dst) :
    (j.val.card : ℝ) - (index src dst k).val.card ≤ (m : ℝ) / ((k : ℝ) + 1) := by
  have hratio : (k : ℝ) * j.val.card ≤ ((k : ℝ) + 1) * (index src dst k).val.card := by
    exact_mod_cast cardinality_ratio src dst k j
  have hcard : (j.val.card : ℝ) ≤ m := by
    exact_mod_cast (show j.val.card ≤ m by simpa using Finset.card_le_univ j.val)
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
  nlinarith

theorem matching_valid (hne : ∀ e, src e ≠ dst e) (k : ℕ) : IsValidMatching (matching src dst k) :=
  canonicalMatching_valid src dst hne (index src dst k)

noncomputable section

/-- Canonical runtime lists have exactly the same indexed objective as the reference lists. -/
theorem energy_cardinality (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (j : GraphMatchingIndex src dst) (L : List (Fin n × Fin n))
    (hL : L.Perm (graphMatchingCandidate src dst j)) :
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * globalSingletDensity L)).re =
      (m : ℝ) / 4 + (3 / 4 : ℝ) * j.val.card := by
  have hvalid : IsValidMatching L := by
    change (matchingVertices L).Nodup
    exact (hL.flatMap_right (fun p : Fin n × Fin n => [p.1, p.2])).nodup_iff.mpr
      (graphMatchingCandidate_isValid src dst hne j)
  have hreverse (e : Fin m) : (dst e, src e) ∉ L := by
    intro h
    exact reverse_not_mem_edgeSetMatching src dst hne hsimple j.val e (hL.mem_iff.mp h)
  have hmem (e : Fin m) : (src e, dst e) ∈ L ↔ e ∈ j.val :=
    hL.mem_iff.trans (mem_edgeSetMatching_iff src dst hsimple j.val e)
  rw [globalGraphHamiltonian_singlet_energy_decomposition (fun _ : Fin m => 1)
    src dst hne L hvalid hreverse]
  simp_rw [one_mul, hmem]
  rw [Finset.sum_add_distrib]
  have hs : (∑ e : Fin m, if e ∈ j.val then (3 / 4 : ℝ) else 0) =
      (j.val.card : ℝ) * (3 / 4 : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Quality of the actual singlet density, without an externally chosen optimum. -/
theorem energy_gap (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (k : ℕ) (j : GraphMatchingIndex src dst) :
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      globalSingletDensity (graphMatchingCandidate src dst j))).re -
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      globalSingletDensity (matching src dst k))).re ≤
        (3 / 4 : ℝ) * m / ((k : ℝ) + 1) := by
  unfold matching
  rw [energy_cardinality src dst hne hsimple j _ (List.Perm.refl _),
    energy_cardinality src dst hne hsimple (index src dst k) _ (canonicalMatching_perm src dst _)]
  have h := mul_le_mul_of_nonneg_left (cardinality_gap src dst k j) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

/-- Actual canonical output decodes to the exact generated word. -/
theorem decode_output (k : ℕ) (bits : Reg n) :
    decodeWord n (output src dst k bits) = some (word src dst k bits) := decodeWord_wordBits _

theorem decoded_output (k : ℕ) (bits : Reg n) :
    decodedWord n (output src dst k bits) = word src dst k bits := by
  simp only [decodedWord, decode_output, Option.getD_some]

/-- The literal basis average of executed decoded words is the computed singlet density. -/
theorem average_decoded (hne : ∀ e, src e ≠ dst e) (k : ℕ) :
    fairBitAverageDensity n (fun bits => executeDensity (decodedWord n (output src dst k bits))) =
      globalSingletDensity (matching src dst k) := by
  simp_rw [decoded_output]
  exact average_executeDensity_singletWord _ (matching_valid src dst hne k)

/-- Complete physical/query/gate/output-size guarantees for the generated branch. -/
theorem decoded_properties (hne : ∀ e, src e ≠ dst e) (k : ℕ) (bits : Reg n) :
    let w := decodedWord n (output src dst k bits)
    (executeDensity w).PosSemidef ∧ Matrix.trace (executeDensity w) = 1 ∧
      QueryCount (fixedCircuit w) = 0 ∧ GateCount (fixedCircuit w) = w.length ∧
      w.length ≤ 4 * n ∧ (output src dst k bits).length ≤ (4 * n + 19) * (4 * n) + 1 := by
  intro w
  have hv := matching_valid src dst hne k
  rw [show w = word src dst k bits from decoded_output src dst k bits]
  have hp := executeDensity_physical (word src dst k bits)
  have hc := fixedCircuit_counts (word src dst k bits)
  refine ⟨hp.1, hp.2, hc.1, hc.2.1, singletWord_length bits _ hv, ?_⟩
  exact singletOutput_length bits _ hv

/-- The actual basis-average energy is within 3m/(4(k+1)) of every reference matching. -/
theorem decoded_energy_gap (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (k : ℕ) (j : GraphMatchingIndex src dst) :
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      globalSingletDensity (graphMatchingCandidate src dst j))).re -
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      fairBitAverageDensity n (fun bits => executeDensity (decodedWord n (output src dst k bits))))).re ≤
      (3 / 4 : ℝ) * m / ((k : ℝ) + 1) := by
  rw [average_decoded src dst hne k]
  exact energy_gap src dst hne hsimple k j

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedSingletMatching
