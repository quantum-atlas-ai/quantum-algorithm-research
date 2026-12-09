import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePositiveNativeSource
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeSelectedNativeChecks

/-! Independent literal consumers for source-axis choice, full-phase native
canonical words and chronological noncommuting matrix multiplication. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Both inequalities are tested: a later positive axis cannot replace the
first differing coordinate, even when later coordinates decrease. -/
theorem nativeCheck_firstPositiveAxis_eq {d L : ℕ} (x y : LatticeSite d L)
    (h : FirstPositive (latticeDisplacement x y)) (j : Fin d)
    (hj : (x j).val < (y j).val) (hbefore : ∀ i : Fin d, i<j → x i=y i) :
    firstPositiveAxis x y h=j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq := congrArg Fin.val (hbefore (firstPositiveAxis x y h) hlt)
    have hpos := firstPositiveAxis_lt x y h
    omega
  · have heq := congrArg Fin.val (firstPositiveAxis_before x y h j hgt)
    omega

def nativeCheckLateX : LatticeSite 2 3 := ![0,1]
def nativeCheckLateY : LatticeSite 2 3 := ![0,2]
def nativeCheckDownX : LatticeSite 2 3 := ![0,2]
def nativeCheckDownY : LatticeSite 2 3 := ![1,0]

theorem nativeCheckLate_positive :
    FirstPositive (latticeDisplacement nativeCheckLateX nativeCheckLateY) := by
  refine ⟨1,by decide,?_⟩
  intro i hi
  fin_cases i <;> norm_num [latticeDisplacement,nativeCheckLateX,nativeCheckLateY] at *

theorem nativeCheckDown_positive :
    FirstPositive (latticeDisplacement nativeCheckDownX nativeCheckDownY) := by
  refine ⟨0,by decide,?_⟩
  intro i hi
  exact False.elim (Fin.not_lt_zero i hi)

theorem nativeCheckLate_axis :
    firstPositiveAxis nativeCheckLateX nativeCheckLateY nativeCheckLate_positive=1 := by
  apply nativeCheck_firstPositiveAxis_eq _ _ _ 1 (by decide)
  intro i hi
  fin_cases i <;> norm_num [nativeCheckLateX,nativeCheckLateY] at *

theorem nativeCheckDown_axis :
    firstPositiveAxis nativeCheckDownX nativeCheckDownY nativeCheckDown_positive=0 := by
  apply nativeCheck_firstPositiveAxis_eq _ _ _ 0 (by decide)
  intro i hi
  exact False.elim (Fin.not_lt_zero i hi)

theorem nativeCheckDown_later_decreases :
    (nativeCheckDownY 1).val < (nativeCheckDownX 1).val := by decide

def nativeCheckPositiveFour (_q _ε : ℚ) : List (SelectedNativeInstruction (Fin 2)) :=
  selectedCheckOnsiteWord

theorem nativeCheck_canonical_positive_literal :
    canonicalSelectedNativeWord nativeCheckPositiveFour 2 (1/7)=
      [.inl (0,0),.inr (0,1),.inl (1,1),.inr (0,1)] := by decide

theorem nativeCheck_canonical_negative_literal :
    canonicalSelectedNativeWord nativeCheckPositiveFour (-2) (1/7)=
      [.inr (0,1),.inl (3,1),.inr (0,1),.inl (2,0)] := by decide

theorem nativeCheck_canonical_zero_literal :
    canonicalSelectedNativeWord nativeCheckPositiveFour 0 (1/7)=[] := by decide

theorem nativeCheck_canonical_negative_exact :
    selectedNativeWordMatrix (canonicalSelectedNativeWord nativeCheckPositiveFour (-2) (1/7))=
      helperFirstLift selectedCheckOnsiteBitsᴴ := by
  have he : canonicalSelectedNativeWord nativeCheckPositiveFour (-2) (1/7)=
      selectedNativeAdjointWord selectedCheckOnsiteWord := by decide
  rw [he,selectedNativeAdjointWord_matrix,selectedCheckOnsiteWord_exact,helperFirstLift_adjoint]

theorem nativeCheck_canonical_negative_phase :
    selectedNativeWordMatrix (canonicalSelectedNativeWord nativeCheckPositiveFour (-2) (1/7))
        (Fin.cons (0 : Fin 2) (fun _ : Fin 1 => 0))
        (Fin.cons (0 : Fin 2) (fun _ : Fin 1 => 0))=(9-12*Complex.I)/25 := by
  rw [nativeCheck_canonical_negative_exact,helperFirstLift_zero_column]
  norm_num [selectedCheckOnsiteBits,Matrix.conjTranspose_apply,selectedCheckOnsiteTarget,
    selectedCheckPhase,Fin.tail]
  ring

theorem nativeCheck_canonical_negative_double :
    selectedNativeAdjointWord
      (canonicalSelectedNativeWord nativeCheckPositiveFour (-2) (1/7))=
      [.inl (0,0),.inr (0,1),.inl (1,1),.inr (0,1)] := by decide

private theorem nativeCheck_sum_two (f : (Fin 2 → Fin 2) → ℂ) :
    (∑ x, f x)=∑ a : Fin 2, ∑ b : Fin 2, f ![a,b] := by
  simpa only [pairConfigEquiv,Fintype.sum_prod_type] using!
    (pairConfigEquiv.sum_comp f).symm

def nativeCheckChunks : List (List (SelectedNativeInstruction (Fin 2))) :=
  [[.inl (0,1)],[.inr (0,1)]]

theorem nativeCheck_flatten_literal :
    nativeCheckChunks.flatten=[.inl (0,1),.inr (0,1)] := by decide

theorem nativeCheck_flatten_chronological :
    selectedNativeWordMatrix nativeCheckChunks.flatten=
      physicalCX (0 : Fin 2) 1*embedOneQubit 1 gaussianUZ := by
  simp only [nativeCheckChunks,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.cons_append,List.nil_append,selectedNativeWordMatrix,operation,
    selectedNativeGate,gaussianGateMatrix,Matrix.cons_val_zero,one_mul]

theorem nativeCheck_noncommuting_forward_entry :
    selectedNativeWordMatrix nativeCheckChunks.flatten ![1,1] ![1,0]=(3+4*Complex.I)/5 := by
  rw [nativeCheck_flatten_chronological]
  norm_num [Matrix.mul_apply,nativeCheck_sum_two,Fin.sum_univ_two,physicalCX,embedTwoQubit,
    embedOneQubit,pairCnot,relabelGate,CNOT,permMatrix,cnotFlip,boolEquivFin2,
    gaussianUZ,Fin.forall_fin_succ]

theorem nativeCheck_noncommuting_reverse_entry :
    (embedOneQubit (1 : Fin 2) gaussianUZ*physicalCX (0 : Fin 2) 1) ![1,1] ![1,0]=
      (3-4*Complex.I)/5 := by
  norm_num [Matrix.mul_apply,nativeCheck_sum_two,Fin.sum_univ_two,physicalCX,embedTwoQubit,
    embedOneQubit,pairCnot,relabelGate,CNOT,permMatrix,cnotFlip,boolEquivFin2,
    gaussianUZ,Fin.forall_fin_succ]

theorem nativeCheck_noncommuting_order :
    selectedNativeWordMatrix nativeCheckChunks.flatten ≠
      embedOneQubit (1 : Fin 2) gaussianUZ*physicalCX (0 : Fin 2) 1 := by
  intro he
  have hh := congrFun (congrFun he ![1,1]) ![1,0]
  rw [nativeCheck_noncommuting_forward_entry,nativeCheck_noncommuting_reverse_entry] at hh
  have him := congrArg Complex.im hh
  norm_num at him

#print axioms nativeCheck_firstPositiveAxis_eq
#print axioms nativeCheckLate_positive
#print axioms nativeCheckDown_positive
#print axioms nativeCheckLate_axis
#print axioms nativeCheckDown_axis
#print axioms nativeCheckDown_later_decreases
#print axioms nativeCheck_canonical_positive_literal
#print axioms nativeCheck_canonical_negative_literal
#print axioms nativeCheck_canonical_zero_literal
#print axioms nativeCheck_canonical_negative_exact
#print axioms nativeCheck_canonical_negative_phase
#print axioms nativeCheck_canonical_negative_double
#print axioms nativeCheck_flatten_literal
#print axioms nativeCheck_flatten_chronological
#print axioms nativeCheck_noncommuting_forward_entry
#print axioms nativeCheck_noncommuting_reverse_entry
#print axioms nativeCheck_noncommuting_order
end TrotterLongRangeResearch
