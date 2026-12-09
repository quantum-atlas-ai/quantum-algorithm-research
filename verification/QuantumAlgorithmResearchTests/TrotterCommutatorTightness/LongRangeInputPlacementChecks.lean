import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeInputPlacement

/-! Independent literal register consumers. The four physical sites in the
two-data example are named by their coordinate, and every auxiliary output
row is kept. These are exact matrix equalities, not compressed blocks. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite manhattanPath manhattanPath_self)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def checkLineSite {L : ℕ} (n : Fin L) : LatticeSite 1 L := fun _ => n

private theorem checkLineSite_surjective {L : ℕ} (w : LatticeSite 1 L) :
    ∃ n : Fin L, w=checkLineSite n := by
  refine ⟨w 0,?_⟩
  funext i
  fin_cases i
  rfl

def placementCheckInputBits (x : LatticeSite 1 2 → Fin 2) : LatticeSite 1 4 → Bool :=
  fun w => if w 0=0 then boolEquivFin2.symm (x (checkLineSite 0))
    else if w 0=1 then boolEquivFin2.symm (x (checkLineSite 1)) else false

def placementCheckOutputBits (x : LatticeSite 1 2 → Fin 2) : LatticeSite 1 4 → Bool :=
  fun w => if w 0=0 then boolEquivFin2.symm (x (checkLineSite 0))
    else if w 0=2 then boolEquivFin2.symm (x (checkLineSite 1)) else false

/-- Literal input: original data at wires 0,1 and fresh zero wires 2,3. -/
def placementCheckInput :
    Matrix (LatticeSite 1 4 → Bool) (LatticeSite 1 2 → Fin 2) ℂ :=
  fun p x => if p=placementCheckInputBits x then 1 else 0

/-- Literal output: original data at wires 0,2 and zero wires 1,3. -/
def placementCheckOutput :
    Matrix (LatticeSite 1 4 → Bool) (LatticeSite 1 2 → Fin 2) ℂ :=
  fun p x => if p=placementCheckOutputBits x then 1 else 0

private theorem check_original_aux (n : Fin 4) (hn : 2 ≤ n.val) :
    ¬ ∃ i : LatticeSite 1 2, originalSite i=checkLineSite n := by
  rintro ⟨i,hi⟩
  have he := congrArg (fun w : LatticeSite 1 4 => (w 0).val) hi
  have hb := (i 0).isLt
  change (i 0).val=n.val at he
  omega

private theorem check_doubled_aux (n : Fin 4) (hn : n.val % 2=1) :
    ¬ ∃ i : LatticeSite 1 2, doubledSite i=checkLineSite n := by
  rintro ⟨i,hi⟩
  have he := congrArg (fun w : LatticeSite 1 4 => (w 0).val) hi
  change 2*(i 0).val=n.val at he
  omega

private theorem check_input_bits (x : LatticeSite 1 2 → Fin 2) :
    globalCleanBits originalSite (latticeFin2BoolEquiv _ x)=placementCheckInputBits x := by
  funext w
  obtain ⟨n,rfl⟩ := checkLineSite_surjective w
  fin_cases n
  · simpa only [originalSite,checkLineSite,placementCheckInputBits,latticeFin2BoolEquiv,
      Equiv.coe_fn_mk,ite_true] using!
      globalCleanBits_data originalSite (originalSite_injective 1 2)
        (latticeFin2BoolEquiv _ x) (checkLineSite 0)
  · simpa [originalSite,checkLineSite,placementCheckInputBits,latticeFin2BoolEquiv] using!
      globalCleanBits_data originalSite (originalSite_injective 1 2)
        (latticeFin2BoolEquiv _ x) (checkLineSite 1)
  · simpa [checkLineSite,placementCheckInputBits] using!
      globalCleanBits_aux originalSite (latticeFin2BoolEquiv _ x) (checkLineSite (2 : Fin 4))
        (check_original_aux 2 (by decide))
  · simpa [checkLineSite,placementCheckInputBits] using!
      globalCleanBits_aux originalSite (latticeFin2BoolEquiv _ x) (checkLineSite (3 : Fin 4))
        (check_original_aux 3 (by decide))

private theorem check_output_bits (x : LatticeSite 1 2 → Fin 2) :
    globalCleanBits doubledSite (latticeFin2BoolEquiv _ x)=placementCheckOutputBits x := by
  funext w
  obtain ⟨n,rfl⟩ := checkLineSite_surjective w
  fin_cases n
  · simpa [doubledSite,checkLineSite,placementCheckOutputBits,latticeFin2BoolEquiv] using!
      globalCleanBits_data doubledSite (doubledSite_injective 1 2)
        (latticeFin2BoolEquiv _ x) (checkLineSite 0)
  · simpa [checkLineSite,placementCheckOutputBits] using!
      globalCleanBits_aux doubledSite (latticeFin2BoolEquiv _ x) (checkLineSite (1 : Fin 4))
        (check_doubled_aux 1 (by decide))
  · simpa [doubledSite,checkLineSite,placementCheckOutputBits,latticeFin2BoolEquiv] using!
      globalCleanBits_data doubledSite (doubledSite_injective 1 2)
        (latticeFin2BoolEquiv _ x) (checkLineSite 1)
  · simpa [checkLineSite,placementCheckOutputBits] using!
      globalCleanBits_aux doubledSite (latticeFin2BoolEquiv _ x) (checkLineSite (3 : Fin 4))
        (check_doubled_aux 3 (by decide))

theorem placementCheckInput_eq : placementCheckInput=originalCleanInput 1 2 := by
  ext p x
  simp only [placementCheckInput,originalCleanInput,cleanFin2Input,globalCleanInput,
    check_input_bits]

theorem placementCheckOutput_eq : placementCheckOutput=doubledCleanInput 1 2 := by
  ext p x
  simp only [placementCheckOutput,doubledCleanInput,doubledCleanConfig,check_output_bits]

/-- Actual CNOT encoder on all 16 physical rows and all four logical columns. -/
theorem placementCheck_literal_encoder :
    placementCXMatrix 1 2*placementCheckInput=placementCheckOutput := by
  rw [placementCheckInput_eq,placementCXMatrix_encodes,placementCheckOutput_eq]

/-- The nontrivial circuit is exactly CX(1,2), CX(2,1), CX(1,2). -/
theorem placementCheck_three_CX :
    (placementCXWord 1 2).map (fun e => ((e.1 0).val,(e.2 0).val))=
      [(1,2),(2,1),(1,2)] := by
  decide

theorem placementCheck_empty (d : ℕ) : placementCXWord (d+1) 0=[] := by
  simp [placementCXWord,placementEdges,placementEdgesFrom,cubeSeq,routeCXWord]

theorem placementCheck_dimension_zero (L : ℕ) : placementCXWord 0 L=[] := by
  simp [placementCXWord,placementEdges,placementEdgesFrom,cubeSeq,placementPathEdges,
    placementPath,manhattanPath,routeCXWord]

theorem placementCheck_one_site (d : ℕ) : placementCXWord d 1=[] := by
  have hpath (x : LatticeSite d 1) : placementPathEdges x=[] := by
    have he : originalSite x=doubledSite x := by
      funext i
      have hx : x i=0 := Subsingleton.elim _ _
      simp [originalSite,doubledSite,hx]
    simp [placementPathEdges,placementPath,he,manhattanPath_self]
  simp [placementCXWord,placementEdges,placementEdgesFrom,hpath,routeCXWord]

#print axioms placementCheckInputBits
#print axioms placementCheckOutputBits
#print axioms placementCheckInput
#print axioms placementCheckOutput
#print axioms placementCheckInput_eq
#print axioms placementCheckOutput_eq
#print axioms placementCheck_literal_encoder
#print axioms placementCheck_three_CX
#print axioms placementCheck_empty
#print axioms placementCheck_dimension_zero
#print axioms placementCheck_one_site

/- Actual Lean words, exported for the independent finite Python comparison.
Each record carries its own dimension and side rather than relying on order. -/
#eval "PLACEMENT_WORDS_BEGIN"
#eval IO.println <| reprStr [
  (1,0,(placementCXWord 1 0).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (1,1,(placementCXWord 1 1).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (1,2,(placementCXWord 1 2).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (1,3,(placementCXWord 1 3).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (2,1,(placementCXWord 2 1).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (2,2,(placementCXWord 2 2).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (2,3,(placementCXWord 2 3).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (3,1,(placementCXWord 3 1).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)])),
  (3,2,(placementCXWord 3 2).map (fun e => [List.ofFn (fun i => (e.1 i).val),List.ofFn (fun i => (e.2 i).val)]))]
#eval "PLACEMENT_WORDS_END"
end TrotterLongRangeResearch
