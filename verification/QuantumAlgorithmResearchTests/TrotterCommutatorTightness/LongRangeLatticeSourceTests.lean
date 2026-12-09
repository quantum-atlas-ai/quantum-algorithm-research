import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeSources
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Concrete source-order regressions. These tests compare lists, rather than
permutations or commutative Hamiltonian sums. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeSourceTests
open TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist_le_diameter)
open scoped Classical

private theorem cons_empty_const {L : ℕ} (a : Fin L) :
    Fin.cons a (Fin.elim0 : Fin 0 → Fin L) = (fun _ : Fin 1 => a) := by
  funext i
  have hi : i=0 := Fin.ext (by have h := i.isLt; omega)
  subst i
  rfl

private theorem cubeSeq_one (L : ℕ) :
    cubeSeq 1 L = (List.finRange L).map (fun a => fun _ : Fin 1 => a) := by
  simp only [cubeSeq,List.map_singleton,cons_empty_const]
  exact List.map_eq_flatMap.symm

private theorem block_eq_of_origins {d L : ℕ} (v : Fin d → ℤ)
    (ys : List (LatticeSite d L × LatticeSite d L))
    (hys : ∀ p ∈ ys, latticeDisplacement p.1 p.2=v)
    (hfirst : (pairOffsetBlock d L v).map Prod.fst = ys.map Prod.fst) :
    pairOffsetBlock d L v=ys := by
  apply List.ext_getElem (by simpa only [List.length_map] using! congrArg List.length hfirst)
  intro i hi hj
  have hf : ((pairOffsetBlock d L v)[i]).1 = (ys[i]).1 := by
    have hi' : i < ((pairOffsetBlock d L v).map Prod.fst).length := by simpa using! hi
    have hj' : i < (ys.map Prod.fst).length := by simpa using! hj
    calc
      _ = ((pairOffsetBlock d L v).map Prod.fst)[i] := (List.getElem_map _).symm
      _ = (ys.map Prod.fst)[i] := List.getElem_of_eq hfirst hi'
      _ = _ := List.getElem_map _
  have hb := (mem_pairOffsetBlock v _ _).mp (List.getElem_mem hi)
  have hy := hys (ys[i]) (List.getElem_mem hj)
  apply Prod.ext hf
  funext j
  apply Fin.ext
  have hb' := congrFun hb j
  have hy' := congrFun hy j
  have hf' := congrArg (fun x : LatticeSite d L => (x j).val) hf
  dsimp only [latticeDisplacement] at hb' hy'
  simp only [List.get_eq_getElem] at hb' hy' hf'
  omega

private theorem one_step_block : pairOffsetBlock 1 3 (fun _ => 1) =
    [((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (1 : Fin 3))),
     ((fun _ : Fin 1 => (1 : Fin 3)),(fun _ => (2 : Fin 3)))] := by
  apply block_eq_of_origins
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> funext i <;> norm_num [latticeDisplacement]
  · rw [pairOffsetBlock_origins,cubeSeq_one]
    norm_num [List.finRange,Fin.forall_fin_one]

private theorem two_step_block : pairOffsetBlock 1 3 (fun _ => 2) =
    [((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (2 : Fin 3)))] := by
  apply block_eq_of_origins
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    funext i
    norm_num [latticeDisplacement]
  · rw [pairOffsetBlock_origins,cubeSeq_one]
    norm_num [List.finRange,Fin.forall_fin_one]

private theorem line_offsets_two : offsetSeq 1 2 = [(fun _ => 1),(fun _ => 2)] := by
  simp [offsetSeq,cubeSeq_one,List.finRange,FirstPositive,Fin.exists_fin_one]

private theorem line_offsets_one : offsetSeq 1 1 = [(fun _ => 1)] := by
  simp [offsetSeq,cubeSeq_one,List.finRange,FirstPositive,Fin.exists_fin_one]

/-- The actual offset-major enumeration, including the order of the last two edges. -/
theorem literal_three_site_pair_order :
    pairSeq 1 3 2 =
      [((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (1 : Fin 3))),
       ((fun _ : Fin 1 => (1 : Fin 3)),(fun _ => (2 : Fin 3))),
       ((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (2 : Fin 3)))] := by
  rw [pairSeq,line_offsets_two]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,one_step_block,two_step_block]
  rfl

/-- A site-major replacement would change the actual matrix-product word. -/
theorem literal_not_site_major :
    pairSeq 1 3 2 ≠
      [((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (1 : Fin 3))),
       ((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (2 : Fin 3))),
       ((fun _ : Fin 1 => (1 : Fin 3)),(fun _ => (2 : Fin 3)))] := by
  rw [literal_three_site_pair_order]
  intro h
  have hi := congrArg (fun xs : List (LatticeSite 1 3 × LatticeSite 1 3) =>
    (((xs.getD 1 ((fun _ => 0),(fun _ => 0))).1) 0).val) h
  norm_num at hi

theorem literal_three_site_pair_count : (pairSeq 1 3 2).length = 3 := by
  rw [literal_three_site_pair_order]
  rfl

theorem literal_nearest_pair_order : pairSeq 1 3 1 =
    [((fun _ : Fin 1 => (0 : Fin 3)),(fun _ => (1 : Fin 3))),
     ((fun _ : Fin 1 => (1 : Fin 3)),(fun _ => (2 : Fin 3)))] := by
  rw [pairSeq,line_offsets_one]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,one_step_block]

theorem literal_nearest_pair_count : (pairSeq 1 3 1).length = 2 := by
  rw [literal_nearest_pair_order]
  rfl

theorem zero_cutoff_has_no_pairs (d L : ℕ) : pairSeq d L 0 = [] :=
  pairSeq_zero_cutoff d L

/-- Full cutoff covers every nonself unordered pair; only one direction is present. -/
theorem full_cutoff_unordered_membership {d L : ℕ} (x y : LatticeSite d L) :
    ((x,y) ∈ pairSeq d L (L-1) ∨ (y,x) ∈ pairSeq d L (L-1)) ↔ x ≠ y := by
  constructor
  · intro h hxy
    subst y
    exact h.elim (pairSeq_no_self d L (L-1) x) (pairSeq_no_self d L (L-1) x)
  · intro hxy
    exact (pairSeq_unordered_complete (L-1) x y hxy (latticeDist_le_diameter x y)).1

#print axioms literal_three_site_pair_order
#print axioms literal_not_site_major
#print axioms literal_three_site_pair_count
#print axioms literal_nearest_pair_order
#print axioms literal_nearest_pair_count
#print axioms zero_cutoff_has_no_pairs
#print axioms full_cutoff_unordered_membership
end TrotterLongRangeSourceTests
