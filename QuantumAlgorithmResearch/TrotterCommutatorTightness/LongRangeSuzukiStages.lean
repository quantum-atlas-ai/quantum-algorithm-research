import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeTensorSupport
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels

/-! Physical source supports attached to every original signed Suzuki position.
The matrix projection is the Frozen execution list. Weighted norm mass retains
zero and repeated positions and uses the exact common rho, not a 3^k bound. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open TrotterNonquadraticResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev LocalSource (V : Type*) := Finset V × Matrix (V → Fin 2) (V → Fin 2) ℂ

variable {V : Type} [Fintype V] [DecidableEq V]

def sourceScale (c : ℝ) (xs : List (LocalSource V)) : List (LocalSource V) :=
  xs.map (fun z => (z.1, c • z.2))

def localSourceStages (base : List (LocalSource V)) : ℕ → List (LocalSource V)
  | 0 => sourceScale (1/2) base ++ sourceScale (1/2) base.reverse
  | k+1 =>
    let xs := localSourceStages base k
    let a := recursiveSuzukiScale k
    let outer := sourceScale a xs
    let middle := sourceScale (1-4*a) xs
    outer ++ outer ++ middle ++ outer ++ outer

def localSourceWeightedMass (f : Finset V → ℝ) (xs : List (LocalSource V)) : ℝ :=
  (xs.map (fun z => f z.1 * ‖z.2‖)).sum

omit [Fintype V] [DecidableEq V] in
private theorem sourceScale_map_snd (c : ℝ) (xs : List (LocalSource V)) :
    (sourceScale c xs).map Prod.snd = (xs.map Prod.snd).map (fun X => c • X) := by
  simp only [sourceScale, List.map_map, Function.comp_def]

theorem localSourceStages_map_snd (base : List (LocalSource V)) (k : ℕ) :
    (localSourceStages base k).map Prod.snd =
      recursiveSuzukiGenerators (base.map Prod.snd) k := by
  induction k with
  | zero =>
    simp only [localSourceStages, recursiveSuzukiGenerators, List.map_append,
      sourceScale_map_snd, List.map_reverse]
  | succ k ih =>
    simp only [localSourceStages, recursiveSuzukiGenerators, List.map_append,
      sourceScale_map_snd, ih]

theorem localSourceStages_length (base : List (LocalSource V)) (k : ℕ) :
    (localSourceStages base k).length = 2*base.length*5^k := by
  have h := congrArg List.length (localSourceStages_map_snd base k)
  simp only [List.length_map] at h
  exact h.trans (by simpa only [List.length_map] using
    (recursive_suzuki_length_and_mass (V → Fin 2) (base.map Prod.snd) k).1)

omit [Fintype V] [DecidableEq V] in
private theorem localSourceStages_all (base : List (LocalSource V)) (k : ℕ)
    (P : LocalSource V → Prop)
    (hscale : ∀ (c : ℝ) z, P z → P (z.1, c • z.2))
    (hbase : ∀ z ∈ base, P z) : ∀ z ∈ localSourceStages base k, P z := by
  have hscaled (c : ℝ) (xs : List (LocalSource V)) (hxs : ∀ z ∈ xs, P z) :
      ∀ z ∈ sourceScale c xs, P z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact hscale c w (hxs w hw)
  induction k with
  | zero =>
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hscaled _ base hbase z hz
    · exact hscaled _ base.reverse (by
        intro w hw
        exact hbase w (List.mem_reverse.mp hw)) z hz
  | succ k ih =>
    have ho := hscaled (recursiveSuzukiScale k) (localSourceStages base k) ih
    have hm := hscaled (1-4*recursiveSuzukiScale k) (localSourceStages base k) ih
    intro z hz
    simp only [localSourceStages, List.mem_append] at hz
    rcases hz with (((hz | hz) | hz) | hz) | hz
    · exact ho z hz
    · exact ho z hz
    · exact hm z hz
    · exact ho z hz
    · exact ho z hz

theorem localSourceStages_supported (base : List (LocalSource V)) (k : ℕ)
    (hbase : ∀ z ∈ base, TensorSupported z.1 z.2) :
    ∀ z ∈ localSourceStages base k, TensorSupported z.1 z.2 := by
  apply localSourceStages_all base k (fun z => TensorSupported z.1 z.2) _ hbase
  intro c z hz
  exact ((localAlgebra z.1).restrictScalars ℝ).smul_mem hz c

omit [Fintype V] [DecidableEq V] in
theorem localSourceStages_card (base : List (LocalSource V)) (k : ℕ)
    (hbase : ∀ z ∈ base, z.1.card ≤ 2) :
    ∀ z ∈ localSourceStages base k, z.1.card ≤ 2 :=
  localSourceStages_all base k (fun z => z.1.card ≤ 2) (fun _ _ hz => hz) hbase

private theorem weightedMass_append (f : Finset V → ℝ) (xs ys : List (LocalSource V)) :
    localSourceWeightedMass f (xs ++ ys) =
      localSourceWeightedMass f xs + localSourceWeightedMass f ys := by
  simp only [localSourceWeightedMass, List.map_append, List.sum_append]

private theorem weightedMass_reverse (f : Finset V → ℝ) (xs : List (LocalSource V)) :
    localSourceWeightedMass f xs.reverse = localSourceWeightedMass f xs := by
  simp only [localSourceWeightedMass, List.map_reverse, List.sum_reverse]

private theorem weightedMass_scale (f : Finset V → ℝ) (c : ℝ)
    (xs : List (LocalSource V)) :
    localSourceWeightedMass f (sourceScale c xs) = |c| * localSourceWeightedMass f xs := by
  induction xs with
  | nil => simp [sourceScale, localSourceWeightedMass]
  | cons z xs ih =>
    simp only [sourceScale, List.map_cons, localSourceWeightedMass, List.sum_cons,
      norm_smul, Real.norm_eq_abs] at ih ⊢
    rw [ih]
    ring

theorem localSourceStages_weighted_mass_eq (base : List (LocalSource V)) (k : ℕ)
    (f : Finset V → ℝ) :
    localSourceWeightedMass f (localSourceStages base k) =
      rho k * localSourceWeightedMass f base := by
  induction k with
  | zero =>
    simp only [localSourceStages, weightedMass_append, weightedMass_scale,
      weightedMass_reverse, rho_zero]
    norm_num
    ring
  | succ k ih =>
    have ha : 0 < recursiveSuzukiScale k := by
      have h := (recursiveSuzukiScale_bounds k).1
      linarith
    have hb : 1-4*recursiveSuzukiScale k < 0 := by
      have h := (recursiveSuzukiScale_bounds k).1
      linarith
    simp only [localSourceStages, weightedMass_append, weightedMass_scale,
      ih, abs_of_pos ha, abs_of_neg hb]
    rw [rho_succ]
    ring

theorem localSourceStages_weighted_mass_le (base : List (LocalSource V)) (k : ℕ)
    (f : Finset V → ℝ) (hf : ∀ z ∈ base, 0 ≤ f z.1) :
    localSourceWeightedMass f (localSourceStages base k) ≤
      (7/3 : ℝ)^k * localSourceWeightedMass f base := by
  have hm : 0 ≤ localSourceWeightedMass f base := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hf z hz) (norm_nonneg _)
  rw [localSourceStages_weighted_mass_eq]
  exact mul_le_mul_of_nonneg_right (rho_le k) hm

theorem localSourceStages_total_mass_eq (base : List (LocalSource V)) (k : ℕ) :
    ((localSourceStages base k).map (fun z => ‖z.2‖)).sum =
      rho k * (base.map (fun z => ‖z.2‖)).sum := by
  simpa only [localSourceWeightedMass, one_mul] using
    localSourceStages_weighted_mass_eq base k (fun _ => 1)

theorem localSourceStages_incident_mass_eq (base : List (LocalSource V)) (k : ℕ) (v : V) :
    ((localSourceStages base k).map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum =
      rho k * (base.map (fun z => if v ∈ z.1 then ‖z.2‖ else 0)).sum := by
  simpa only [localSourceWeightedMass, ite_mul, one_mul, zero_mul] using
    localSourceStages_weighted_mass_eq base k (fun S => if v ∈ S then 1 else 0)

#print axioms LocalSource
#print axioms sourceScale
#print axioms localSourceStages
#print axioms localSourceWeightedMass
#print axioms localSourceStages_map_snd
#print axioms localSourceStages_length
#print axioms localSourceStages_supported
#print axioms localSourceStages_card
#print axioms localSourceStages_weighted_mass_eq
#print axioms localSourceStages_weighted_mass_le
#print axioms localSourceStages_total_mass_eq
#print axioms localSourceStages_incident_mass_eq
end TrotterLongRangeResearch
