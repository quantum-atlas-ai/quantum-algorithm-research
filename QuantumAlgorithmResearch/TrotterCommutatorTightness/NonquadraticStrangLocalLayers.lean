import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticStrangLayers
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSuzukiBlocks
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLayerCone
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators

private theorem strangLayer_get_mem (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin 5) :
    (strangLayers N c n).getD i.val [] ∈ strangLayers N c n := by
  have hi : i.val < (strangLayers N c n).length := by
    rw [strangLayers_length]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private def strangLocalLayer (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin 5) : LocalSourceLayer N where
  shape := if i.val=2 then none else some (decide (i.val=1 ∨ i.val=3))
  gates := (strangLayers N c n).getD i.val []
  commutes := strangLayers_commute N c n _ (strangLayer_get_mem N c n i)
  kind := by
    by_cases hi : i.val=2
    · simpa only [if_pos hi, hi, ite_true] using strangLayers_bond_kind N c n
    · simp only [if_neg hi]
      exact strangLayers_onsite_kind N c n i hi
  multiplicity := by
    intro l
    by_cases hi : i.val=2
    · simpa [hi] using strangLayers_multiplicity N c n i l
    · simpa [hi] using strangLayers_multiplicity N c n i l

/-- The five actual commuting lists, including empty lists and both central
bond visits, packaged with their proved source metadata. -/
def strangLocalLayers (N : ℕ) (c : ℝ) (n : ℕ) : List (LocalSourceLayer N) :=
  List.ofFn (fun i : Fin 5 => strangLocalLayer N c n i)

theorem strangLocalLayers_length (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangLocalLayers N c n).length = 5 := by
  simp only [strangLocalLayers, List.length_ofFn]

theorem strangLocalLayers_shapes (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangLocalLayers N c n).map LocalSourceLayer.shape =
      [some false,some true,none,some true,some false] := by
  simp [strangLocalLayers, strangLocalLayer, List.ofFn_succ]

theorem strangLocalLayers_bondCount (N : ℕ) (c : ℝ) (n : ℕ) :
    layerBondCount (strangLocalLayers N c n) = 1 := by
  simp [layerBondCount, layerBondWeight, strangLocalLayers, strangLocalLayer, List.ofFn_succ]

theorem strangLocalLayers_map_gates (N : ℕ) (c : ℝ) (n : ℕ) :
    (strangLocalLayers N c n).map LocalSourceLayer.gates = strangLayers N c n := by
  simp [strangLocalLayers, strangLocalLayer, List.ofFn_succ, strangLayers]

theorem strangLocalLayers_gates (N : ℕ) (c : ℝ) (n : ℕ) :
    layerGates (strangLocalLayers N c n) = (strangLayers N c n).flatten := by
  change ((strangLocalLayers N c n).map LocalSourceLayer.gates).flatten = _
  rw [strangLocalLayers_map_gates]

private theorem sourceSeriesWord_flatten {N : ℕ} (xss : List (List (TaggedStage N)))
    (a : ℝ) : sourceSeriesWord xss.flatten a =
      (xss.map (fun xs => sourceSeriesWord xs a)).prod := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, sourceSeriesWord_append, List.map_cons, List.prod_cons, ih]

theorem strangLocalLayers_word (N : ℕ) (c a : ℝ) (n : ℕ) :
    sourceSeriesWord (strangPrefix N c n) a =
      sourceSeriesWord (layerGates (strangLocalLayers N c n)) a := by
  rw [strangLocalLayers_gates, sourceSeriesWord_flatten]
  exact strangPrefix_product_layers N c a n

/-- The stated orientation transports packaged gates back to their actual
original prefix positions; it does not assert literal list equality. -/
theorem strangLocalLayers_gates_perm (N : ℕ) (c : ℝ) (n : ℕ) :
    (layerGates (strangLocalLayers N c n)).Perm (strangPrefix N c n) := by
  rw [strangLocalLayers_gates]
  exact (strangPrefix_perm_layers N c n).symm

theorem strangLocalLayers_gate_mem (N : ℕ) (c : ℝ) (n : ℕ) :
    ∀ L ∈ strangLocalLayers N c n, ∀ z ∈ L.gates, z ∈ strangPrefix N c n := by
  intro L hL z hz
  have hLg : L.gates ∈ strangLayers N c n := by
    rw [← strangLocalLayers_map_gates]
    exact List.mem_map.mpr ⟨L,hL,rfl⟩
  exact strangLayers_gate_mem N c n _ hLg z hz

theorem strangLocalLayers_scale_le_half (N : ℕ) (c : ℝ) (n : ℕ) (hc : |c| ≤ 1) :
    ∀ L ∈ strangLocalLayers N c n, ∀ z ∈ L.gates, |z.1| ≤ 1/2 := by
  intro L hL z hz
  have hp := strangLocalLayers_gate_mem N c n L hL z hz
  have hm : z ∈ scaleTagged c (taggedStages N 0) := List.mem_of_mem_take hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  change |c*w.1| ≤ 1/2
  rw [abs_mul]
  exact (mul_le_mul hc (taggedStages_scale_le_half N 0 w hw)
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

#print axioms strangLocalLayers
#print axioms strangLocalLayers_length
#print axioms strangLocalLayers_shapes
#print axioms strangLocalLayers_bondCount
#print axioms strangLocalLayers_map_gates
#print axioms strangLocalLayers_gates
#print axioms strangLocalLayers_word
#print axioms strangLocalLayers_gates_perm
#print axioms strangLocalLayers_gate_mem
#print axioms strangLocalLayers_scale_le_half
end TrotterNonquadraticResearch
