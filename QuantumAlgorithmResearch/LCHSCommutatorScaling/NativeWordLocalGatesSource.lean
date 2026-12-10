import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordLocalGates
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Exact expanded source reflection, retaining every elementary instruction. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix

private theorem stage_denote (n : ℕ) (i : Fin ((2+n)-1)) :
    denote n (andStage (2+n) i.val) =
      (localAndStage (2+n) i).map (fun g => .gate (reflectionGateMatrix g)) := by
  unfold andStage localAndStage
  by_cases hi : i.val=0
  · rw [if_pos hi,dif_pos hi]
    have h := toffoli_denote n
      (reflectionDataWire (2+n) ⟨0,by omega⟩)
      (reflectionDataWire (2+n) ⟨1,by omega⟩)
      (reflectionWorkWire (2+n) i)
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    simpa only [reflectionDataWire,reflectionWorkWire,Fin.val_castAdd,
      Fin.val_natAdd,hi,Nat.add_zero] using h
  · rw [if_neg hi,dif_neg hi]
    have h := toffoli_denote n
      (reflectionDataWire (2+n) ⟨i.val+1,by omega⟩)
      (reflectionWorkWire (2+n) ⟨i.val-1,by omega⟩)
      (reflectionWorkWire (2+n) i)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    have he : 2+n+i.val-1=2+n+(i.val-1) := by omega
    simpa only [reflectionDataWire,reflectionWorkWire,Fin.val_castAdd,
      Fin.val_natAdd,he] using h

private theorem prefix_denote (n k : ℕ) (hk : k≤(2+n)-1) :
    denote n ((List.range k).flatMap (andStage (2+n))) =
      (localAndPrefix (2+n) k).map (fun g => .gate (reflectionGateMatrix g)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : k<(2+n)-1 := by omega
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      denote_append,localAndPrefix,dif_pos hl,List.map_append]
    rw [ih (by omega),stage_denote n ⟨k,hl⟩]

theorem andSteps_denote (n : ℕ) :
    denote n (andSteps (2+n)) =
      (localAndSteps (2+n)).map (fun g => .gate (reflectionGateMatrix g)) :=
  prefix_denote n ((2+n)-1) le_rfl

private theorem flip_prefix_denote (n k : ℕ) (hk : k≤2+n) :
    denote n ((List.range k).map Opcode.x) =
      (reflectionFlipPrefix (2+n) k).map (fun g => .gate (reflectionGateMatrix g)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : k<2+n := by omega
    simp only [List.range_succ,List.map_append,
      denote_append,reflectionFlipPrefix,dif_pos hl,List.map_cons,List.map_nil]
    rw [ih (by omega)]
    congr 1
    exact congrArg List.singleton (denote_x n (reflectionDataWire (2+n) ⟨k,hl⟩))

private theorem reflection_adjoint_map {m : ℕ} (gs : List (ReflectionGate m))
    (hgs : reflectionLegal gs) :
    (reflectionAdjoint gs).map (fun g => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (reflectionGateMatrix g)) =
      adjointCircuit (gs.map (fun g => .gate (reflectionGateMatrix g))) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have ht : reflectionLegal gs := fun a ha => hgs a (List.mem_cons_of_mem _ ha)
    simp only [reflectionAdjoint,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,adjointCircuit,adjointInstruction]
    rw [show (gs.reverse.map reflectionGateAdjoint).map
        (fun g => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (reflectionGateMatrix g)) =
        adjointCircuit (gs.map (fun g => .gate (reflectionGateMatrix g))) from ih ht,
      reflectionGateAdjoint_matrix g (hgs g List.mem_cons_self)]

theorem zeroReflection_denote (n : ℕ) :
    denote n (zeroReflectionSteps (2+n)) =
      (localZeroReflectionSteps (2+n)).map
        (fun g => .gate (reflectionGateMatrix g)) := by
  have h0 : 2+n≠0 := by omega
  have h1 : 2+n≠1 := by omega
  simp only [zeroReflectionSteps,if_neg h0,if_neg h1,
    localZeroReflectionSteps,dif_neg h0,dif_neg h1,List.map_append,denote_append]
  have hadj := reflection_adjoint_map (localAndSteps (2+n))
    (show reflectionLegal (localAndSteps (2+n)) from
      localAndPrefix_legal (2+n) ((2+n)-1))
  rw [andSteps_denote,denote_adjoint,andSteps_denote,
    hadj,
    flip_prefix_denote n (2+n) le_rfl]
  have ht := denote_rzPi n (reflectionWorkWire (2+n) ⟨(2+n)-2,by omega⟩)
  have hx := denote_x n (reflectionWorkWire (2+n) ⟨0,by omega⟩)
  have hz := denote_rzPi n (reflectionWorkWire (2+n) ⟨0,by omega⟩)
  have he : 2*(2+n)-2=2+n+((2+n)-2) := by omega
  simp only [denote,List.map_cons,List.map_nil,reflectionDataFlips] at *
  simp only [reflectionWorkWire,Fin.val_natAdd,Nat.add_zero] at ht hx hz
  rw [he,ht,hx,hz]

private theorem join_low (n : ℕ) (x : Reg n) (i : Fin 2) :
    localDataJoin n (explicitThreeLabelCode none,x) (i.castAdd n)=false := by
  have h := congrArg (fun y : Reg 2 × Reg n => y.1 i)
    ((regAppendEquiv 2 n).apply_symm_apply (explicitThreeLabelCode none,x))
  change localDataJoin n (explicitThreeLabelCode none,x) (i.castAdd n)=
    explicitThreeLabelCode none i at h
  exact h.trans (by fin_cases i <;> rfl)

private theorem join_high (n : ℕ) (x : Reg n) (i : Fin n) :
    localDataJoin n (explicitThreeLabelCode none,x) (i.natAdd 2)=x i := by
  exact congrArg (fun y : Reg 2 × Reg n => y.2 i)
    ((regAppendEquiv 2 n).apply_symm_apply (explicitThreeLabelCode none,x))

theorem sourceFlips_denote (n : ℕ) (x : Reg n) :
    denote n (sourceFlips x) =
      (localSourceFlips (2+n) (localDataJoin n (explicitThreeLabelCode none,x))).map
        (fun g => .gate (reflectionGateMatrix g)) := by
  unfold localSourceFlips
  rw [List.ofFn_add]
  simp only [List.flatMap_append,List.map_append]
  have hlo : (List.ofFn (fun i : Fin 2 => (i.castLE (Nat.le_add_right 2 n)))).flatMap
      (fun i => if localDataJoin n (explicitThreeLabelCode none,x) i then
        ([Sum.inl (reflectionDataWire (2+n) i,PauliX)] :
          List (ReflectionGate ((2+n)+((2+n)-1)))) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    have he : j.castLE (Nat.le_add_right 2 n)=j.castAdd n := Fin.ext rfl
    rw [he,join_low]
    rfl
  rw [hlo,List.map_nil,List.nil_append]
  rw [show (List.ofFn (fun i : Fin n => i.natAdd 2)) =
    (List.ofFn (fun i : Fin n => i)).map (fun i => i.natAdd 2) from by
      simpa only [Function.comp_def] using
        (List.map_ofFn (f := fun i : Fin n => i)
          (g := fun i : Fin n => i.natAdd 2)).symm]
  simp only [sourceFlips,denote,List.map_flatMap,List.flatMap_map]
  apply congrArg (fun f => (List.ofFn (fun i : Fin n => i)).flatMap f)
  funext i
  simp only [join_high]
  cases hx : x i
  · simp
  · exact congrArg List.singleton
      (denote_x n (reflectionDataWire (2+n) (i.natAdd 2)))

/-- Exact equality of the full source instruction list, including its sign correction. -/
theorem source_denote (n : ℕ) (x : Reg n) :
    denote n (source x) = localPhysicalSourceWord n x := by
  simp only [source,denote_reverse,denote_append,sourceFlips_denote,
    zeroReflection_denote,localPhysicalSourceWord,localSourceSteps,
    List.reverse_append,List.map_append,List.map_reverse]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
