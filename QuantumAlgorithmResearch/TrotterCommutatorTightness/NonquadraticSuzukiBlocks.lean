import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels

/-! Exact decomposition of the original signed Suzuki positions into scaled
Strang blocks. Neither zero letters nor repeated source positions are removed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Classical BigOperators

def suzukiBlockScales : ℕ → List ℝ
  | 0 => [1]
  | k+1 =>
    let u := recursiveSuzukiScale k
    let outer := (suzukiBlockScales k).map (fun a => u*a)
    let middle := (suzukiBlockScales k).map (fun a => (1-4*u)*a)
    outer ++ outer ++ middle ++ outer ++ outer

theorem scaleTagged_one {N : ℕ} (xs : List (TaggedStage N)) :
    scaleTagged 1 xs = xs := by
  simp [scaleTagged]

theorem scaleTagged_mul {N : ℕ} (a b : ℝ) (xs : List (TaggedStage N)) :
    scaleTagged a (scaleTagged b xs) = scaleTagged (a*b) xs := by
  simp only [scaleTagged, List.map_map, Function.comp_def, mul_assoc]

private theorem scaleTagged_blocks {N : ℕ} (a : ℝ) (cs : List ℝ)
    (xs : List (TaggedStage N)) :
    scaleTagged a (cs.flatMap (fun c => scaleTagged c xs)) =
      cs.flatMap (fun c => scaleTagged (a*c) xs) := by
  simp only [scaleTagged, List.map_flatMap, List.map_map, Function.comp_def, mul_assoc]

theorem taggedStages_eq_blocks (N k : ℕ) :
    taggedStages N k =
      (suzukiBlockScales k).flatMap (fun c => scaleTagged c (taggedStages N 0)) := by
  induction k with
  | zero => simp [suzukiBlockScales, scaleTagged_one]
  | succ k ih =>
    simp only [taggedStages] at ih ⊢
    rw [ih]
    simp only [suzukiBlockScales, scaleTagged_blocks, List.flatMap_append,
      List.flatMap_map]

theorem suzukiBlockScales_length (k : ℕ) : (suzukiBlockScales k).length = 5^k := by
  induction k with
  | zero => simp [suzukiBlockScales]
  | succ k ih =>
    simp only [suzukiBlockScales, List.length_append, List.length_map, ih, pow_succ]
    omega

theorem suzukiBlockScales_abs_le_one (k : ℕ) :
    ∀ a ∈ suzukiBlockScales k, |a| ≤ 1 := by
  induction k with
  | zero => simp [suzukiBlockScales]
  | succ k ih =>
    have hu := recursiveSuzukiScale_bounds k
    have ho : |recursiveSuzukiScale k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : |1-4*recursiveSuzukiScale k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmap (c : ℝ) (hc : |c| ≤ 1) (a : ℝ)
        (ha : a ∈ (suzukiBlockScales k).map (fun b => c*b)) : |a| ≤ 1 := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [abs_mul]
      exact (mul_le_mul hc (ih b hb) (abs_nonneg b) (by norm_num)).trans_eq (by ring)
    intro a ha
    simp only [suzukiBlockScales, List.mem_append] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact hmap _ ho a h
    · exact hmap _ ho a h
    · exact hmap _ hm a h
    · exact hmap _ ho a h
    · exact hmap _ ho a h

theorem scaleTagged_base_length (N : ℕ) (a : ℝ) :
    (scaleTagged a (taggedStages N 0)).length = 2*(3*N-1) := by
  simp only [scaleTagged, List.length_map, taggedStages_length, pow_zero, mul_one]

/-- Every original stage has a scale of absolute value at most one half.
Its source label and its original position are retained. -/
theorem taggedStages_scale_le_half (N k : ℕ) :
    ∀ z ∈ taggedStages N k, |z.1| ≤ 1/2 := by
  have hbase : ∀ z ∈ taggedStages N 0, |z.1| ≤ 1/2 := by
    intro z hz
    simp only [taggedStages, scaleTagged, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
    all_goals
      have hs : w.1=1 := by
        have hm : w ∈ taggedSource N := by simpa only [List.mem_reverse] using hw
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
        rfl
      simp [hs]
  intro z hz
  rw [taggedStages_eq_blocks] at hz
  obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  change |a*v.1| ≤ 1/2
  rw [abs_mul]
  exact (mul_le_mul (suzukiBlockScales_abs_le_one k a ha) (hbase v hv)
    (abs_nonneg v.1) (by norm_num)).trans_eq (by ring)

#print axioms suzukiBlockScales
#print axioms scaleTagged_one
#print axioms scaleTagged_mul
#print axioms taggedStages_eq_blocks
#print axioms suzukiBlockScales_length
#print axioms suzukiBlockScales_abs_le_one
#print axioms scaleTagged_base_length
#print axioms taggedStages_scale_le_half
end TrotterNonquadraticResearch
