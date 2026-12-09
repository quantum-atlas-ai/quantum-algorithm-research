import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticOriginalPrefixCone
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.NonquadraticPolynomialTests
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal full-product consumers of the original-position prefix cone.
The target is the actual next stage and both formal inverse factors are explicit. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticPrefixConeTests
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (coefficientExp)
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Every target index is an actual original stage position. Both sides are
complete formal products, with all joint epsilon/coupling coefficients retained. -/
theorem literal_original_prefix_cone (N k : ℕ) (j : Fin (taggedStages N k).length) :
    let xs := taggedStages N k
    let F := PowerSeries.C (taggedValue (xs.get j))
    ∃ (ys : List (TaggedStage N)) (lo hi : ℕ),
      lo ≤ hi ∧ hi-lo ≤ 2+2*5^k ∧ ys.length ≤ 64*(5^k)^2 ∧
      2*(ys.map (fun z : TaggedStage N => jointMass (taggedValue z))).sum ≤ 192*((5 : ℝ)^k)^2 ∧
      (((xs.take j.val).map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          ((xs.take j.val).reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) =
        ((ys.map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          (ys.reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) ∧
      SeriesSpatialSupport lo hi
        ((ys.map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          (ys.reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) ∧
      ∃ ws : List (TaggedStage N), ws.Perm (xs.take j.val) ∧ ys.Sublist ws := by
  simpa only [sourceSeriesConjList, sourceSeriesWord, sourceSeriesExp] using!
    originalPrefix_cone N k j

/-- One Strang block gives the independent width/length/mass constants 4,64,192. -/
theorem literal_base_prefix_cone (N : ℕ) (j : Fin (taggedStages N 0).length) :
    let xs := taggedStages N 0
    let F := PowerSeries.C (taggedValue (xs.get j))
    ∃ (ys : List (TaggedStage N)) (lo hi : ℕ),
      lo ≤ hi ∧ hi-lo ≤ 4 ∧ ys.length ≤ 64 ∧
      2*(ys.map (fun z : TaggedStage N => jointMass (taggedValue z))).sum ≤ 192 ∧
      (((xs.take j.val).map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          ((xs.take j.val).reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) =
        ((ys.map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          (ys.reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) ∧
      SeriesSpatialSupport lo hi
        ((ys.map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
          (ys.reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod) ∧
      ∃ ws : List (TaggedStage N), ws.Perm (xs.take j.val) ∧ ys.Sublist ws := by
  simpa only [show 2+2*5^0=4 by norm_num,
    show 64*(5^0)^2=64 by norm_num,
    show (192 : ℝ)*((5 : ℝ)^0)^2=192 by norm_num] using!
      literal_original_prefix_cone N 0 j

/-- Tags and the actual evaluated generator list have the same uncompressed count. -/
theorem actual_stage_counts (N k : ℕ) (ε g : ℝ) :
    (taggedStages N k).length = 2*(3*N-1)*5^k ∧
      (recursiveSuzukiGenerators (input N ε g) k).length = 2*(3*N-1)*5^k := by
  refine ⟨taggedStages_length N k, ?_⟩
  have h := congrArg List.length (taggedStages_map_actual N k ε g)
  simpa only [List.length_map, taggedStages_length] using! h.symm

/-- At N=0 there is no actual next-stage index to which a cone could be attached. -/
theorem empty_register_no_stage (k : ℕ) (ε g : ℝ) :
    (taggedStages 0 k).length = 0 ∧
      (recursiveSuzukiGenerators (input 0 ε g) k).length = 0 ∧
      IsEmpty (Fin (taggedStages 0 k).length) := by
  have h := actual_stage_counts 0 k ε g
  have ht : (taggedStages 0 k).length = 0 := by simpa using! h.1
  refine ⟨ht, by simpa using! h.2, ⟨?_⟩⟩
  intro j
  exact Fin.elim0 (Fin.cast ht j)

/-- The zero-length original prefix conjugates its actual target by empty products. -/
theorem literal_first_prefix (N k : ℕ) (j : Fin (taggedStages N k).length)
    (hj : j.val = 0) :
    let xs := taggedStages N k
    let F := PowerSeries.C (taggedValue (xs.get j))
    ((xs.take j.val).map (fun z : TaggedStage N => coefficientExp (taggedValue z) 1)).prod * F *
      ((xs.take j.val).reverse.map (fun z : TaggedStage N => coefficientExp (taggedValue z) (-1))).prod = F := by
  simp only [hj, List.take_zero, List.map_nil, List.reverse_nil,
    List.prod_nil, one_mul, mul_one]

/-- Same-site A/B factors cannot be freely exchanged in the layer normalization. -/
theorem same_site_half_stage_negative_control :
    let A := (1/2 : ℝ) • slot (0 : Fin 1) (localA (1/2) (1/2))
    let B := (1/2 : ℝ) • slot (0 : Fin 1) (localB (1/2) (1/2))
    pfComm A B (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = (-1/8 : ℂ) ∧
      ¬ Commute A B := by
  have he := TrotterNonquadraticPolynomialTests.actual_nonzero_half_stage_entry
  change pfComm
    (jointEval (1/2) (1/2) ((1/2 : ℝ) • jointA (0 : Fin 1)))
    (jointEval (1/2) (1/2) ((1/2 : ℝ) • jointB (0 : Fin 1)))
      (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = (-1/8 : ℂ) at he
  simp only [map_smul, jointA_eval, jointB_eval] at he
  refine ⟨he, ?_⟩
  intro hc
  have hz := sub_eq_zero.mpr hc.eq
  have hentry := congrArg
    (fun M : RegisterMatrix 1 => M (fun _ => 0) (fun _ => 1)) hz
  change pfComm _ _ (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = 0 at hentry
  rw [he] at hentry
  norm_num at hentry

#print axioms literal_original_prefix_cone
#print axioms literal_base_prefix_cone
#print axioms actual_stage_counts
#print axioms empty_register_no_stage
#print axioms literal_first_prefix
#print axioms same_site_half_stage_negative_control
end TrotterNonquadraticPrefixConeTests
