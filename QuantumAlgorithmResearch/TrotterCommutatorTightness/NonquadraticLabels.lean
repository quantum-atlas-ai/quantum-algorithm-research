import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPolynomial
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialSource
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Original source labels and signed Suzuki positions. Labels are never
identified by their matrix values, including zero-coupling positions. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev SourceLabel (N : ℕ) := (Fin N × Bool) ⊕ Fin (N-1)

private theorem sourceLabel_lawfulBEq (N : ℕ) : LawfulBEq (SourceLabel N) := by
  exact {
    eq_of_beq := by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change (a == b) = true at h
          exact congrArg Sum.inl (eq_of_beq h)
        | inr b => cases h
      | inr a =>
        cases b with
        | inl b => cases h
        | inr b =>
          change (a == b) = true at h
          exact congrArg Sum.inr (eq_of_beq h)
    rfl := by
      intro a
      cases a with
      | inl a =>
        change (a == a) = true
        simp
      | inr a =>
        change (a == a) = true
        simp }

attribute [local instance] sourceLabel_lawfulBEq

def sourceLabels (N : ℕ) : List (SourceLabel N) :=
  (List.finRange N).flatMap (fun j => [Sum.inl (j,false), Sum.inl (j,true)]) ++
    List.ofFn Sum.inr

def labelJoint {N : ℕ} : SourceLabel N → Joint (RegisterMatrix N)
  | Sum.inl (j,false) => jointA j
  | Sum.inl (j,true) => jointB j
  | Sum.inr e => jointC e

theorem sourceLabels_map_joint (N : ℕ) :
    (sourceLabels N).map labelJoint = jointInput N := by
  simp only [sourceLabels, jointInput, List.map_append, List.map_flatMap,
    List.map_cons, List.map_nil, List.map_ofFn, Function.comp_def, labelJoint]

theorem sourceLabels_length (N : ℕ) : (sourceLabels N).length = 3*N-1 := by
  have h := congrArg List.length (sourceLabels_map_joint N)
  have he := congrArg List.length (jointInput_eval N 0 0)
  simp only [List.length_map] at h he
  exact h.trans (he.trans (input_length N 0 0))

private theorem paired_count {N : ℕ} (i j : Fin N) (b : Bool) :
    ([Sum.inl (i,false), Sum.inl (i,true)] : List (SourceLabel N)).count (Sum.inl (j,b)) =
      if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst i
    cases b <;> simp
  · cases b <;> simp [h]

/-- Every original A, B and edge label occurs exactly once in the source. -/
theorem sourceLabels_count (N : ℕ) (l : SourceLabel N) : (sourceLabels N).count l = 1 := by
  rcases l with ⟨j,b⟩ | e
  · have hz : (List.ofFn (fun e : Fin (N-1) =>
        (Sum.inr e : SourceLabel N))).count (Sum.inl (j,b)) = 0 := by
      apply List.count_eq_zero.mpr
      simp
    have hs : ((List.finRange N).flatMap (fun i =>
        [Sum.inl (i,false), Sum.inl (i,true)] : Fin N → List (SourceLabel N))).count
          (Sum.inl (j,b)) = 1 := by
      rw [List.count_flatMap]
      simp only [Function.comp_def]
      simp_rw [paired_count]
      simp [List.finRange, List.map_ofFn, List.sum_ofFn]
    simpa only [sourceLabels, List.count_append, hz, add_zero] using hs
  · have hz : ((List.finRange N).flatMap (fun i =>
        [Sum.inl (i,false), Sum.inl (i,true)] : Fin N → List (SourceLabel N))).count
          (Sum.inr e) = 0 := by
      apply List.count_eq_zero.mpr
      simp
    have he : (List.ofFn (fun i : Fin (N-1) =>
        (Sum.inr i : SourceLabel N))).count (Sum.inr e) = 1 := by
      rw [List.ofFn_eq_map]
      simpa using List.count_map_of_injective (List.finRange (N-1))
        (Sum.inr : Fin (N-1) → SourceLabel N)
        (by intro i j h; exact Sum.inr.inj h) e
    simpa only [sourceLabels, List.count_append, hz, zero_add] using he

theorem sourceLabels_mem (N : ℕ) (l : SourceLabel N) : l ∈ sourceLabels N := by
  apply List.count_pos_iff.mp
  rw [sourceLabels_count]
  decide

theorem sourceLabels_nodup (N : ℕ) : (sourceLabels N).Nodup :=
  List.nodup_iff_count_eq_one.mpr (fun l _ => sourceLabels_count N l)

abbrev TaggedStage (N : ℕ) := ℝ × SourceLabel N

def taggedSource (N : ℕ) : List (TaggedStage N) :=
  (sourceLabels N).map (fun l => (1,l))

def scaleTagged {N : ℕ} (a : ℝ) (xs : List (TaggedStage N)) : List (TaggedStage N) :=
  xs.map (fun z => (a*z.1,z.2))

def taggedStages (N : ℕ) : ℕ → List (TaggedStage N)
  | 0 => scaleTagged (1/2) (taggedSource N) ++ scaleTagged (1/2) (taggedSource N).reverse
  | k+1 =>
    let xs := taggedStages N k
    let a := recursiveSuzukiScale k
    let outer := scaleTagged a xs
    let middle := scaleTagged (1-4*a) xs
    outer ++ outer ++ middle ++ outer ++ outer

def taggedValue {N : ℕ} (z : TaggedStage N) : Joint (RegisterMatrix N) :=
  z.1 • labelJoint z.2

theorem taggedSource_map_value (N : ℕ) :
    (taggedSource N).map taggedValue = jointInput N := by
  simpa only [taggedSource, List.map_map, Function.comp_def, taggedValue, one_smul] using
    sourceLabels_map_joint N

theorem scaleTagged_map_value {N : ℕ} (a : ℝ) (xs : List (TaggedStage N)) :
    (scaleTagged a xs).map taggedValue = (xs.map taggedValue).map (fun p => a • p) := by
  simp only [scaleTagged, List.map_map, Function.comp_def, taggedValue, mul_smul]

/-- Exact polynomial list equality, with all original signed positions. -/
theorem taggedStages_map_joint (N k : ℕ) :
    (taggedStages N k).map taggedValue = jointSuzuki (jointInput N) k := by
  induction k with
  | zero =>
    simp only [taggedStages, jointSuzuki, List.map_append, scaleTagged_map_value,
      List.map_reverse, taggedSource_map_value]
  | succ k ih =>
    rw [taggedStages, jointSuzuki]
    simp only [List.map_append, scaleTagged_map_value, ih]

theorem taggedStages_map_actual (N k : ℕ) (ε g : ℝ) :
    ((taggedStages N k).map taggedValue).map (jointEval ε g) =
      recursiveSuzukiGenerators (input N ε g) k := by
  rw [taggedStages_map_joint, original_joint_stages]

theorem taggedStages_length (N k : ℕ) :
    (taggedStages N k).length = 2*(3*N-1)*5^k := by
  have h := congrArg List.length (taggedStages_map_actual N k 0 0)
  simp only [List.length_map] at h
  exact h.trans (by
    rw [(recursive_suzuki_length_and_mass _ (input N 0 0) k).1, input_length])

def originMass {N : ℕ} (xs : List (TaggedStage N)) (l : SourceLabel N) : ℝ :=
  (xs.map (fun z => if z.2=l then |z.1| else 0)).sum

theorem originMass_nonneg {N : ℕ} (xs : List (TaggedStage N)) (l : SourceLabel N) :
    0 ≤ originMass xs l := by
  unfold originMass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem originMass_append {N : ℕ} (xs ys : List (TaggedStage N)) (l : SourceLabel N) :
    originMass (xs++ys) l = originMass xs l + originMass ys l := by
  simp only [originMass, List.map_append, List.sum_append]

theorem originMass_reverse {N : ℕ} (xs : List (TaggedStage N)) (l : SourceLabel N) :
    originMass xs.reverse l = originMass xs l := by
  simp only [originMass, List.map_reverse, List.sum_reverse]

theorem originMass_scale {N : ℕ} (a : ℝ) (xs : List (TaggedStage N)) (l : SourceLabel N) :
    originMass (scaleTagged a xs) l = |a| * originMass xs l := by
  simp only [originMass, scaleTagged, List.map_map, Function.comp_def]
  change (xs.map (fun z => if z.2=l then |a*z.1| else 0)).sum =
    |a| * (xs.map (fun z => if z.2=l then |z.1| else 0)).sum
  have he : (fun z : TaggedStage N => if z.2=l then |a*z.1| else 0) =
      (fun z => |a| * (if z.2=l then |z.1| else 0)) := by
    funext z
    by_cases h : z.2=l
    · simp only [if_pos h, abs_mul]
    · simp only [if_neg h, mul_zero]
  rw [he]
  exact List.sum_map_mul_left xs (fun z => if z.2=l then |z.1| else 0) |a|

private theorem indicator_sum_count {N : ℕ} (xs : List (SourceLabel N)) (l : SourceLabel N) :
    (xs.map (fun x => if x=l then (1 : ℝ) else 0)).sum = (xs.count l : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, Nat.cast_add]
    by_cases h : x=l
    · simp [h, ih]
      exact add_comm _ _
    · simp [h, ih]

theorem originMass_taggedSource (N : ℕ) (l : SourceLabel N) :
    originMass (taggedSource N) l = 1 := by
  simp only [originMass, taggedSource, List.map_map, Function.comp_def, abs_one]
  rw [indicator_sum_count, sourceLabels_count]
  norm_num

def rho (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (8*recursiveSuzukiScale j-1)

@[simp] theorem rho_zero : rho 0 = 1 := by simp [rho]

theorem rho_succ (k : ℕ) : rho (k+1) = rho k * (8*recursiveSuzukiScale k-1) := by
  simp only [rho, Finset.prod_range_succ]

theorem rho_nonneg (k : ℕ) : 0 ≤ rho k := by
  unfold rho
  apply Finset.prod_nonneg
  intro j _
  have h := (recursiveSuzukiScale_bounds j).1
  linarith

theorem rho_le (k : ℕ) : rho k ≤ (7/3 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rho_succ, pow_succ]
    have hlow : 0 ≤ 8*recursiveSuzukiScale k-1 := by
      have h := (recursiveSuzukiScale_bounds k).1
      linarith
    have hhigh : 8*recursiveSuzukiScale k-1 ≤ (7/3 : ℝ) := by
      have h := TrotterNearOppositeResearch.recursiveScale_lt_five_twelfths k
      linarith
    exact (mul_le_mul_of_nonneg_right ih hlow).trans
      (mul_le_mul_of_nonneg_left hhigh (pow_nonneg (by norm_num) k))

theorem rho_bounds (k : ℕ) : 0 ≤ rho k ∧ rho k ≤ (7/3 : ℝ)^k :=
  ⟨rho_nonneg k, rho_le k⟩

/-- Every original label has exactly the same accumulated absolute mass. -/
theorem originMass_taggedStages (N k : ℕ) (l : SourceLabel N) :
    originMass (taggedStages N k) l = rho k := by
  induction k with
  | zero =>
    simp only [taggedStages, originMass_append, originMass_scale,
      originMass_reverse, originMass_taggedSource, rho_zero]
    norm_num
  | succ k ih =>
    have ha : 0 < recursiveSuzukiScale k := by
      have h := (recursiveSuzukiScale_bounds k).1
      linarith
    have hb : 1-4*recursiveSuzukiScale k < 0 := by
      have h := (recursiveSuzukiScale_bounds k).1
      linarith
    rw [taggedStages]
    simp only [originMass_append, originMass_scale, ih, abs_of_pos ha, abs_of_neg hb]
    rw [rho_succ]
    ring

#print axioms sourceLabels_map_joint
#print axioms sourceLabels_length
#print axioms sourceLabels_count
#print axioms sourceLabels_mem
#print axioms sourceLabels_nodup
#print axioms taggedSource_map_value
#print axioms scaleTagged_map_value
#print axioms taggedStages_map_joint
#print axioms taggedStages_map_actual
#print axioms taggedStages_length
#print axioms originMass_nonneg
#print axioms originMass_append
#print axioms originMass_reverse
#print axioms originMass_scale
#print axioms originMass_taggedSource
#print axioms rho_zero
#print axioms rho_succ
#print axioms rho_nonneg
#print axioms rho_le
#print axioms rho_bounds
#print axioms originMass_taggedStages
end TrotterNonquadraticResearch
