import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticStrangLocalLayers
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticBlockPrefixes
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticConeBound
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Every original Suzuki prefix has an exact formal conjugation cone with
order-only size and generator mass. This is not a finite-time tail theorem. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def completeLocalLayers (N : ℕ) (cs : List ℝ) : List (LocalSourceLayer N) :=
  cs.flatMap (fun c => strangLocalLayers N c (2*(3*N-1)))

private theorem bondCount_append {N : ℕ} (xs ys : List (LocalSourceLayer N)) :
    layerBondCount (xs++ys) = layerBondCount xs+layerBondCount ys := by
  simp only [layerBondCount,List.map_append,List.sum_append]

private theorem gates_append {N : ℕ} (xs ys : List (LocalSourceLayer N)) :
    layerGates (xs++ys) = layerGates xs++layerGates ys := by
  simp only [layerGates,List.flatMap_append]

private theorem strangPrefix_full (N : ℕ) (c : ℝ) :
    strangPrefix N c (2*(3*N-1)) = scaleTagged c (taggedStages N 0) := by
  rw [strangPrefix, ← scaleTagged_base_length N c]
  exact List.take_length

private theorem completeLocalLayers_count (N : ℕ) (cs : List ℝ) :
    (completeLocalLayers N cs).length = 5*cs.length ∧
      layerBondCount (completeLocalLayers N cs) = cs.length := by
  induction cs with
  | nil => simp [completeLocalLayers,layerBondCount]
  | cons c cs ih =>
    simp only [completeLocalLayers,List.flatMap_cons,List.length_append,
      strangLocalLayers_length,List.length_cons]
    change 5+(completeLocalLayers N cs).length=5*(cs.length+1) ∧ _
    constructor
    · rw [ih.1]; omega
    · change layerBondCount (strangLocalLayers N c (2*(3*N-1)) ++
        completeLocalLayers N cs) = cs.length+1
      rw [bondCount_append,strangLocalLayers_bondCount,ih.2]
      omega

private theorem completeLocalLayers_word (N : ℕ) (cs : List ℝ) (a : ℝ) :
    sourceSeriesWord (cs.flatMap (fun c => scaleTagged c (taggedStages N 0))) a =
      sourceSeriesWord (layerGates (completeLocalLayers N cs)) a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change sourceSeriesWord (scaleTagged c (taggedStages N 0) ++
      cs.flatMap (fun c => scaleTagged c (taggedStages N 0))) a = _
    have hc := strangLocalLayers_word N c a (2*(3*N-1))
    rw [strangPrefix_full] at hc
    simp only [completeLocalLayers,List.flatMap_cons,layerGates,List.flatMap_append,
      sourceSeriesWord_append,ih,hc]

private theorem completeLocalLayers_perm (N : ℕ) (cs : List ℝ) :
    (layerGates (completeLocalLayers N cs)).Perm
      (cs.flatMap (fun c => scaleTagged c (taggedStages N 0))) := by
  induction cs with
  | nil => exact List.Perm.refl []
  | cons c cs ih =>
    have hc := strangLocalLayers_gates_perm N c (2*(3*N-1))
    rw [strangPrefix_full] at hc
    change (layerGates (strangLocalLayers N c (2*(3*N-1)) ++
      completeLocalLayers N cs)).Perm
      (scaleTagged c (taggedStages N 0) ++ cs.flatMap (fun c => scaleTagged c (taggedStages N 0)))
    rw [gates_append]
    exact hc.append ih

private theorem completeLocalLayers_scale (N : ℕ) (cs : List ℝ)
    (hs : ∀ c ∈ cs, |c| ≤ 1) :
    ∀ L ∈ completeLocalLayers N cs, ∀ z ∈ L.gates, |z.1| ≤ 1/2 := by
  intro L hL z hz
  obtain ⟨c,hc,hL⟩ := List.mem_flatMap.mp hL
  exact strangLocalLayers_scale_le_half N c (2*(3*N-1)) (hs c hc) L hL z hz

/-- All layer promises are derived from the original prefix, including its
five-block signs, same-site order and exact occurrence permutation. -/
theorem originalPrefix_local_layers (N k : ℕ) (j : Fin (taggedStages N k).length) :
    ∃ Ls : List (LocalSourceLayer N),
      Ls.length ≤ 5*5^k ∧ layerBondCount Ls ≤ 5^k ∧
      (∀ L ∈ Ls, ∀ z ∈ L.gates, |z.1| ≤ 1) ∧
      (∀ a : ℝ, sourceSeriesWord ((taggedStages N k).take j.val) a =
        sourceSeriesWord (layerGates Ls) a) ∧
      (layerGates Ls).Perm ((taggedStages N k).take j.val) := by
  obtain ⟨i,r,_hr,_he,hprefix⟩ := originalPrefix_block_decomposition N k j
  let cs := (suzukiBlockScales k).take i.val
  let c := (suzukiBlockScales k).get i
  let Ls := completeLocalLayers N cs ++ strangLocalLayers N c r
  have hcs : cs.length=i.val := by
    simp only [cs,List.length_take,Nat.min_eq_left i.isLt.le]
  have hsc : ∀ c ∈ cs, |c| ≤ 1 := by
    intro d hd
    exact suzukiBlockScales_abs_le_one k d (List.mem_of_mem_take hd)
  have hc : |c| ≤ 1 :=
    suzukiBlockScales_abs_le_one k c (List.get_mem _ _)
  have hblock := originalPrefix_block_count k i
  have hlencs := completeLocalLayers_count N cs
  have hlen : Ls.length=5*(i.val+1) := by
    simp only [Ls,List.length_append,hlencs.1,strangLocalLayers_length,hcs]
    omega
  have hb : layerBondCount Ls=i.val+1 := by
    change layerBondCount (completeLocalLayers N cs ++ strangLocalLayers N c r)=i.val+1
    rw [bondCount_append,hlencs.2,strangLocalLayers_bondCount,hcs]
  refine ⟨Ls,?_,?_,?_,?_,?_⟩
  · rw [hlen]; exact Nat.mul_le_mul_left 5 hblock
  · rw [hb]; exact hblock
  · intro L hL z hz
    rcases List.mem_append.mp hL with hL | hL
    · have h := completeLocalLayers_scale N cs hsc L hL z hz
      linarith
    · have h := strangLocalLayers_scale_le_half N c r hc L hL z hz
      linarith
  · intro a
    rw [hprefix]
    change sourceSeriesWord (cs.flatMap (fun c => scaleTagged c (taggedStages N 0)) ++
      strangPrefix N c r) a = _
    rw [sourceSeriesWord_append,completeLocalLayers_word,
      strangLocalLayers_word N c a r]
    simp only [Ls,layerGates,List.flatMap_append,sourceSeriesWord_append]
  · rw [hprefix]
    change (layerGates (completeLocalLayers N cs ++ strangLocalLayers N c r)).Perm
      (cs.flatMap (fun c => scaleTagged c (taggedStages N 0)) ++ strangPrefix N c r)
    rw [gates_append]
    exact (completeLocalLayers_perm N cs).append (strangLocalLayers_gates_perm N c r)

/-- The target is the original next stage. Both epsilon and coupling remain
formal variables throughout the exact equality and the cone mass estimate. -/
theorem originalPrefix_cone (N k : ℕ) (j : Fin (taggedStages N k).length) :
    let F := PowerSeries.C (taggedValue ((taggedStages N k).get j))
    ∃ (ys : List (TaggedStage N)) (lo hi : ℕ),
      lo ≤ hi ∧ hi-lo ≤ 2+2*5^k ∧ ys.length ≤ 64*(5^k)^2 ∧
      2*(ys.map (fun z => jointMass (taggedValue z))).sum ≤ 192*((5 : ℝ)^k)^2 ∧
      sourceSeriesConjList ((taggedStages N k).take j.val) 1 F =
        sourceSeriesConjList ys 1 F ∧
      SeriesSpatialSupport lo hi (sourceSeriesConjList ys 1 F) ∧
      ∃ ws : List (TaggedStage N), ws.Perm ((taggedStages N k).take j.val) ∧ ys.Sublist ws := by
  dsimp only
  let z := (taggedStages N k).get j
  let F := PowerSeries.C (taggedValue z)
  obtain ⟨Ls,hcount,hbonds,hscale,hword,hperm⟩ := originalPrefix_local_layers N k j
  have hI := label_interval_geometry z.2
  have hF : SeriesSpatialSupport (labelLo z.2) (labelHi z.2) F :=
    seriesSpatialSupport_C _ _ _ (taggedValue_spatialSupport _ _ z hI.2.1)
  have hB : 1 ≤ 5^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  obtain ⟨ys,l,h,hlh,hw,hlen,hmass,he,hsp,_hys,hsub⟩ :=
    localSourceLayers_bounded_cone Ls (5^k) _ _ hB hI.1 hI.2.2
      hcount hbonds hscale 1 F hF
  refine ⟨ys,l,h,hlh,hw,hlen,?_,?_,hsp,layerGates Ls,hperm,hsub⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hmass
  · exact (sourceSeriesConjList_eq_of_word_eq _ _ 1 F (hword 1)).trans he

#print axioms originalPrefix_local_layers
#print axioms originalPrefix_cone
end TrotterNonquadraticResearch
