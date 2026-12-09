import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeRawBridge
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEmbeddingNorm
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetEnvelope
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Physical tensor locality bounds the actual Frozen raw tuple and original
ordered-prefix budget. Source positions remain list positions throughout. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

theorem positions_norm_sum_eq_mass
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) :
    (∑ i : Fin xs.length, ‖xs.get i‖) = suzukiMass xs := by
  exact TrotterNonquadraticResearch.sum_get_positions xs (fun X => ‖X‖)

/-- Full raw tuples of the supplied actual list; no nonzero or nonempty premise. -/
theorem raw_commutator_locality_bound
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ))
    (support : Fin xs.length → Finset V)
    (hH : ∀ i, TensorSupported (support i) (xs.get i))
    (hcard : ∀ i, (support i).card ≤ 2)
    (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (hinc : ∀ v, (∑ i : Fin xs.length,
      if v ∈ support i then ‖xs.get i‖ else 0) ≤ localStrength) (p : ℕ) :
    pfCommAlphaSelf xs (p+1) ≤
      2^p*((p+1).factorial : ℝ)*suzukiMass xs*localStrength^p := by
  rw [pfCommAlphaSelf_eq_localTailMass_sum]
  simpa only [positions_norm_sum_eq_mass] using
    localTailMass_all_roots_bound (fun i : Fin xs.length => xs.get i) support hH hcard
      localStrength hlocal hinc p

/-- The original ordered budget is bounded only by domination; no extra p! division. -/
theorem ordered_prefix_locality_bound
    (xs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ))
    (support : Fin xs.length → Finset V)
    (hH : ∀ i, TensorSupported (support i) (xs.get i))
    (hcard : ∀ i, (support i).card ≤ 2)
    (localStrength : ℝ) (hlocal : 0 ≤ localStrength)
    (hinc : ∀ v, (∑ i : Fin xs.length,
      if v ∈ support i then ‖xs.get i‖ else 0) ≤ localStrength) (p : ℕ) :
    orderedPrefixBudget xs p ≤
      2^p*((p+1).factorial : ℝ)*suzukiMass xs*localStrength^p :=
  (TrotterNearOppositeResearch.budget_ordered_prefix_le_raw xs p).trans
    (raw_commutator_locality_bound xs support hH hcard localStrength hlocal hinc p)

/-- The same genuine recursive word, same order, same exact visits and full
error. Stage incidence inputs will be supplied by the tagged source construction. -/
theorem recursive_suzuki_stage_locality_execution
    (hs : List (Matrix (V → Fin 2) (V → Fin 2) ℂ)) (k r : ℕ) (t localStrength : ℝ)
    (hlocal : 0 ≤ localStrength) (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r)
    (support : Fin (recursiveSuzukiGenerators hs k).length → Finset V)
    (hH : ∀ i, TensorSupported (support i) ((recursiveSuzukiGenerators hs k).get i))
    (hcard : ∀ i, (support i).card ≤ 2)
    (hinc : ∀ v, (∑ i : Fin (recursiveSuzukiGenerators hs k).length,
      if v ∈ support i then ‖(recursiveSuzukiGenerators hs k).get i‖ else 0) ≤ localStrength) :
    let p := 2*(k+1)
    let xs := recursiveSuzukiGenerators hs k
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧ w.length = r*(2*hs.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤
        2^p*(p.factorial : ℝ)*suzukiMass xs*localStrength^p*|t|^(p+1)/(r : ℝ)^p := by
  dsimp only
  -- The inherited statement fixes Classical equality internally. Transport the
  -- whole proposition before consuming its unitary, fee and error components.
  let ExecutionAt (d : DecidableEq (V → Fin 2)) : Prop :=
    letI : DecidableEq (V → Fin 2) := d
    let p := 2*(k+1)
    let xs := recursiveSuzukiGenerators hs k
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧ w.length = r*(2*hs.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤
        orderedPrefixBudget xs p*|t|^(p+1)/(((p+1 : ℕ) : ℝ)*(r : ℝ)^p)
  have hcanonical : ExecutionAt (fun a b => Classical.propDecidable (a=b)) :=
    recursive_suzuki_ordered_simulation_and_cost hs k r t hhs hr
  have hd : (fun a b : V → Fin 2 => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (V → Fin 2)) := Subsingleton.elim _ _
  have hfull : ExecutionAt (inferInstance : DecidableEq (V → Fin 2)) :=
    Eq.mp (congrArg ExecutionAt hd) hcanonical
  obtain ⟨hu,hl,he⟩ := hfull
  refine ⟨hu,hl,he.trans ?_⟩
  let p := 2*(k+1)
  let xs := recursiveSuzukiGenerators hs k
  have hb := ordered_prefix_locality_bound xs support hH hcard localStrength hlocal hinc p
  change orderedPrefixBudget xs p*|t|^(p+1)/(((p+1 : ℕ) : ℝ)*(r : ℝ)^p) ≤ _
  calc
    _ ≤ (2^p*((p+1).factorial : ℝ)*suzukiMass xs*localStrength^p)*|t|^(p+1)/
        (((p+1 : ℕ) : ℝ)*(r : ℝ)^p) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
    _ = _ := by
      change _ = 2^p*(p.factorial : ℝ)*suzukiMass xs*localStrength^p*|t|^(p+1)/(r : ℝ)^p
      have hp : ((p+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hp,hrr]

#print axioms positions_norm_sum_eq_mass
#print axioms raw_commutator_locality_bound
#print axioms ordered_prefix_locality_bound
#print axioms recursive_suzuki_stage_locality_execution
end TrotterLongRangeResearch
