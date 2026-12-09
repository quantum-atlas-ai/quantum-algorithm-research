import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeVisit

/-! Independent exact local words with a genuine full phase, followed by real
doubled-grid clean consumers. All auxiliary output rows are retained. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def selectedCheckPhase : ℂ := (3+4*Complex.I)/5

def selectedCheckOnsiteTarget : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3*selectedCheckPhase/5,-4*selectedCheckPhase/5;
     4*selectedCheckPhase/5,3*selectedCheckPhase/5]

def selectedCheckZTarget : Matrix (Fin 2) (Fin 2) ℂ :=
  !![selectedCheckPhase,0;0,(3-4*Complex.I)/5]

def selectedCheckOnsiteBits : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun p q => selectedCheckOnsiteTarget (p 0) (q 0)

def selectedCheckZBits : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun p q => selectedCheckZTarget (p 0) (q 0)

def selectedCheckOnsiteWord : List (SelectedNativeInstruction (Fin 2)) :=
  [.inl (0,0),.inr (0,1),.inl (1,1),.inr (0,1)]

def selectedCheckZWord : List (SelectedNativeInstruction (Fin 2)) :=
  [.inr (0,1),.inl (0,1),.inr (0,1)]

private theorem check_sum_tuple_succ {n : ℕ} (f : (Fin (n+1) → Fin 2) → ℂ) :
    (∑ x, f x)=∑ a : Fin 2, ∑ b : Fin n → Fin 2, f (Fin.cons a b) := by
  simpa only [Fin.consEquiv_apply,Fintype.sum_prod_type] using!
    ((Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp f).symm

private theorem check_tuple_two (x : Fin 2 → Fin 2) :
    ∃ a b : Fin 2, x=Fin.cons a (Fin.cons b Fin.elim0) := by
  refine ⟨x 0,x 1,?_⟩
  funext i
  fin_cases i <;> rfl

private theorem check_tuple_three (x : Fin 3 → Fin 2) :
    ∃ a b c : Fin 2, x=Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) := by
  refine ⟨x 0,x 1,x 2,?_⟩
  funext i
  fin_cases i <;> rfl

private theorem check_cons_three_last (a b c : Fin 2) (z : Fin 0 → Fin 2) :
    (Fin.cons a (Fin.cons b (Fin.cons c z)) : Fin 3 → Fin 2) 2=c := rfl

theorem selectedCheckOnsiteWord_exact :
    selectedNativeWordMatrix selectedCheckOnsiteWord=helperFirstLift selectedCheckOnsiteBits := by
  ext p q
  obtain ⟨a,b,rfl⟩ := check_tuple_two p
  obtain ⟨c,d,rfl⟩ := check_tuple_two q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [selectedNativeWordMatrix,selectedCheckOnsiteWord,operation,selectedNativeGate,
      physicalCX,embedOneQubit,embedTwoQubit,pairCnot,relabelGate,CNOT,permMatrix,cnotFlip,
      boolEquivFin2,gaussianGateMatrix,gaussianUZ,gaussianUY,Matrix.mul_apply,
      check_sum_tuple_succ,Fin.sum_univ_two,Fintype.sum_unique,Fin.forall_fin_succ,
      helperFirstLift,helperFirstEquiv,cleanAncillaLift,selectedCheckOnsiteBits,
      selectedCheckOnsiteTarget,selectedCheckPhase,Matrix.conjTranspose_apply,Fin.tail,
      Matrix.reindex_apply,Matrix.submatrix_apply]
  all_goals ring

theorem selectedCheckZWord_exact :
    selectedNativeWordMatrix selectedCheckZWord=helperFirstLift selectedCheckZBits := by
  ext p q
  obtain ⟨a,b,rfl⟩ := check_tuple_two p
  obtain ⟨c,d,rfl⟩ := check_tuple_two q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [selectedNativeWordMatrix,selectedCheckZWord,operation,selectedNativeGate,
      physicalCX,embedOneQubit,embedTwoQubit,pairCnot,relabelGate,CNOT,permMatrix,cnotFlip,
      boolEquivFin2,gaussianGateMatrix,gaussianUZ,Matrix.mul_apply,
      check_sum_tuple_succ,Fin.sum_univ_two,Fintype.sum_unique,Fin.forall_fin_succ,
      helperFirstLift,helperFirstEquiv,cleanAncillaLift,selectedCheckZBits,
      selectedCheckZTarget,selectedCheckPhase,Matrix.conjTranspose_apply,Fin.tail,
      Matrix.reindex_apply,Matrix.submatrix_apply]
  all_goals ring

def selectedCheckW01 : Fin 2 ↪ Fin 3 where
  toFun := ![0,1]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

def selectedCheckW02 : Fin 2 ↪ Fin 3 where
  toFun := ![0,2]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

def selectedCheckCX02 : List (SelectedNativeInstruction (Fin 3)) :=
  [.inr (2,1),.inr (1,2),.inr (2,1),.inr (0,1),
   .inr (2,1),.inr (1,2),.inr (2,1)]

theorem selectedCheckCX02_is_actual_route :
    selectedCheckCX02=selectedRoutedProgram [(2,1)] selectedCheckW02 [.inr (0,1)] := by
  decide

theorem selectedCheckCX02_exact :
    selectedNativeWordMatrix selectedCheckCX02=physicalCX (0 : Fin 3) 2 := by
  rw [selectedCheckCX02_is_actual_route,selectedRoutedProgram_matrix _ (by simp)]
  change embedSelected selectedCheckW02 (1*physicalCX (0 : Fin 2) 1)=_
  rw [one_mul]
  exact embedSelected_two_wires selectedCheckW02 0 1 pairCnot

def selectedCheckPairWord : List (SelectedNativeInstruction (Fin 3)) :=
  selectedCheckOnsiteWord.map (selectedNativeMap selectedCheckW01) ++
    selectedCheckCX02 ++ [.inl (0,2)] ++ selectedCheckCX02

def selectedCheckPairTarget : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  TensorGate selectedCheckOnsiteTarget selectedCheckZTarget

def selectedCheckPairBits : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  fun p q => selectedCheckPairTarget (p 0,p 1) (q 0,q 1)

theorem selectedCheckPairWord_length : selectedCheckPairWord.length=19 := by decide

theorem selectedCheckPairWord_line :
    ∀ g ∈ selectedCheckPairWord, selectedNativeLineNearest g := by
  simp [selectedCheckPairWord,selectedCheckOnsiteWord,selectedCheckCX02,
    selectedNativeMap,selectedCheckW01,selectedNativeLineNearest,Nat.dist]

private theorem check_helper_entry {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (p q : Fin (n+1) → Fin 2) :
    helperFirstLift U p q=
      if p 0=q 0 then (if p 0=0 then U (Fin.tail p) (Fin.tail q)
        else Uᴴ (Fin.tail p) (Fin.tail q)) else 0 := by
  change cleanAncillaLift U
    (if p 0=0 then Sum.inl (Fin.tail p) else Sum.inr (Fin.tail p))
    (if q 0=0 then Sum.inl (Fin.tail q) else Sum.inr (Fin.tail q))=_
  by_cases hp : p 0=0
  · by_cases hq : q 0=0
    · simp [hp,hq,cleanAncillaLift]
    · have hq1 : q 0=1 := by have hb := (q 0).isLt; omega
      simp [hp,hq1,cleanAncillaLift]
  · have hp1 : p 0=1 := by have hb := (p 0).isLt; omega
    by_cases hq : q 0=0
    · simp [hp1,hq,cleanAncillaLift]
    · have hq1 : q 0=1 := by have hb := (q 0).isLt; omega
      simp [hp1,hq1,cleanAncillaLift]

private def check_single_bits (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := fun p q => A (p 0) (q 0)

private def check_pair_bits (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun p q => A (p 0) (q 0)*B (p 1) (q 1)

private theorem check_embed01_entry (A : Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin 3 → Fin 2) :
    embedSelected selectedCheckW01 (helperFirstLift (check_single_bits A)) p q=
      if p 2=q 2 then (if p 0=q 0 then (if p 0=0 then A (p 1) (q 1)
        else Aᴴ (p 1) (q 1)) else 0) else 0 := by
  have ho : (∀ v : Fin 3, v ∉ Set.range selectedCheckW01 → p v=q v) ↔ p 2=q 2 := by
    simp [selectedCheckW01,Fin.forall_fin_succ]
  refine (embedSelected_apply selectedCheckW01 (helperFirstLift (check_single_bits A)) p q).trans ?_
  by_cases ht : p 2=q 2
  · have hout := ho.mpr ht
    rw [ite_eq_left hout,ite_eq_left ht]
    exact check_helper_entry _ _ _
  · have hout : ¬∀ v : Fin 3, v ∉ Set.range selectedCheckW01 → p v=q v := fun h => ht (ho.mp h)
    rw [ite_eq_right hout,ite_eq_right ht]

private theorem check_embed02_entry (B : Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin 3 → Fin 2) :
    embedSelected selectedCheckW02 (helperFirstLift (check_single_bits B)) p q=
      if p 1=q 1 then (if p 0=q 0 then (if p 0=0 then B (p 2) (q 2)
        else Bᴴ (p 2) (q 2)) else 0) else 0 := by
  have ho : (∀ v : Fin 3, v ∉ Set.range selectedCheckW02 → p v=q v) ↔ p 1=q 1 := by
    simp [selectedCheckW02,Fin.forall_fin_succ]
  refine (embedSelected_apply selectedCheckW02 (helperFirstLift (check_single_bits B)) p q).trans ?_
  by_cases ht : p 1=q 1
  · have hout := ho.mpr ht
    rw [ite_eq_left hout,ite_eq_left ht]
    exact check_helper_entry _ _ _
  · have hout : ¬∀ v : Fin 3, v ∉ Set.range selectedCheckW02 → p v=q v := fun h => ht (ho.mp h)
    rw [ite_eq_right hout,ite_eq_right ht]

private theorem check_helper_tensor_product (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSelected selectedCheckW02 (helperFirstLift (check_single_bits B))*
      embedSelected selectedCheckW01 (helperFirstLift (check_single_bits A))=
      helperFirstLift (check_pair_bits A B) := by
  ext p q
  obtain ⟨a,b,c,rfl⟩ := check_tuple_three p
  obtain ⟨d,e,f,rfl⟩ := check_tuple_three q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp only [Matrix.mul_apply,check_embed02_entry,check_embed01_entry,check_sum_tuple_succ,
      Fin.sum_univ_two,Fintype.sum_unique,check_helper_entry,check_pair_bits,
      Matrix.conjTranspose_apply,Fin.tail,Fin.cons_zero,Fin.cons_one,check_cons_three_last] <;>
    norm_num
  all_goals exact mul_comm _ _

private theorem check_pair_z_matrix :
    selectedNativeWordMatrix (selectedCheckCX02 ++ [.inl (0,2)] ++ selectedCheckCX02)=
      embedSelected selectedCheckW02 (helperFirstLift selectedCheckZBits) := by
  have hmap := selectedNativeWordMatrix_mapped selectedCheckW02 selectedCheckZWord
  have hex : selectedNativeWordMatrix (selectedCheckCX02 ++ [.inl (0,2)] ++ selectedCheckCX02)=
      selectedNativeWordMatrix (selectedCheckZWord.map (selectedNativeMap selectedCheckW02)) := by
    rw [selectedNativeWordMatrix_append,selectedNativeWordMatrix_append]
    simp only [selectedCheckCX02_exact]
    simp only [selectedCheckZWord,
      List.map_cons,List.map_nil,selectedNativeWordMatrix,operation,selectedNativeGate,
      selectedNativeMap,selectedCheckW02,Function.Embedding.coeFn_mk,one_mul,Matrix.mul_assoc]
    rfl
  exact hex.trans (hmap.trans (congrArg (embedSelected selectedCheckW02) selectedCheckZWord_exact))

theorem selectedCheckPairWord_exact :
    selectedNativeWordMatrix selectedCheckPairWord=helperFirstLift selectedCheckPairBits := by
  have hY := selectedNativeWordMatrix_mapped selectedCheckW01 selectedCheckOnsiteWord
  rw [selectedCheckOnsiteWord_exact] at hY
  change selectedNativeWordMatrix
    ((selectedCheckOnsiteWord.map (selectedNativeMap selectedCheckW01)) ++
      (selectedCheckCX02 ++ [.inl (0,2)] ++ selectedCheckCX02))=_
  rw [selectedNativeWordMatrix_append,check_pair_z_matrix,hY]
  change embedSelected selectedCheckW02 (helperFirstLift (check_single_bits selectedCheckZTarget))*
      embedSelected selectedCheckW01 (helperFirstLift (check_single_bits selectedCheckOnsiteTarget))=_
  rw [check_helper_tensor_product]
  rfl

def selectedCheckSite0 : LatticeSite 1 3 := fun _ => 0
def selectedCheckSite2 : LatticeSite 1 3 := fun _ => 2

theorem selectedCheckPair_global :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
        (doubledNativePairProgram selectedCheckSite0 selectedCheckSite2 0 (by decide)
          selectedCheckPairWord))*doubledCleanInput 1 3=
      doubledCleanInput 1 3*embedTwoQubit selectedCheckSite0 selectedCheckSite2 selectedCheckPairTarget := by
  have hlocal : ‖selectedNativeWordMatrix selectedCheckPairWord-
      helperFirstLift selectedCheckPairBits‖ ≤ (0 : ℝ) := by
    rw [selectedCheckPairWord_exact,sub_self,norm_zero]
  have hh := doubledNativePair_clean_error selectedCheckSite0 selectedCheckSite2 0 (by decide)
    selectedCheckPairWord selectedCheckPairBits 0 hlocal
  have hbits : selectedCheckPairBits=relabelGate pairConfigEquiv selectedCheckPairTarget := rfl
  rw [hbits,doubledPairDataWires_embed] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem selectedCheckOnsite_global :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
        (doubledNativeOnsiteProgram selectedCheckSite0 0 selectedCheckOnsiteWord))*doubledCleanInput 1 3=
      doubledCleanInput 1 3*embedOneQubit selectedCheckSite0 selectedCheckOnsiteTarget := by
  have hlocal : ‖selectedNativeWordMatrix selectedCheckOnsiteWord-
      helperFirstLift selectedCheckOnsiteBits‖ ≤ (0 : ℝ) := by
    rw [selectedCheckOnsiteWord_exact,sub_self,norm_zero]
  have hh := doubledNativeOnsite_clean_error selectedCheckSite0 0
    selectedCheckOnsiteWord selectedCheckOnsiteBits 0 hlocal
  have hbits : selectedCheckOnsiteBits=relabelGate onsiteConfigEquiv selectedCheckOnsiteTarget := rfl
  rw [hbits,onsiteConfigMatrix_eq,embedSelected_one_wire] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem selectedCheckPair_global_nearest :
    ∀ g ∈ doubledNativePairProgram selectedCheckSite0 selectedCheckSite2 0 (by decide)
        selectedCheckPairWord,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g :=
  doubledNativePair_nearest _ _ _ _ _ (by
    intro g hg
    exact selectedCheckPairWord_line g hg)

theorem selectedCheckPair_global_length :
    (doubledNativePairProgram selectedCheckSite0 selectedCheckSite2 0 (by decide)
      selectedCheckPairWord).length=37 := by
  rw [doubledNativePairProgram,selectedRoutedProgram_length]
  decide

/-- A nonreal entry fixes the complete phase, and a nonzero x-flip entry fixes
the ordered Y-on-x/Z-on-y assignment rather than its swapped target. -/
theorem selectedCheckPair_phase_entry :
    selectedCheckPairTarget (0,0) (0,0)=(-21+72*Complex.I)/125 := by
  norm_num [selectedCheckPairTarget,TensorGate,Matrix.kronecker_apply,
    selectedCheckOnsiteTarget,selectedCheckZTarget,selectedCheckPhase]
  ring_nf
  norm_num
  ring

theorem selectedCheckPair_ordered_entry :
    selectedCheckPairTarget (1,0) (0,0)=(-28+96*Complex.I)/125 := by
  norm_num [selectedCheckPairTarget,TensorGate,Matrix.kronecker_apply,
    selectedCheckOnsiteTarget,selectedCheckZTarget,selectedCheckPhase]
  ring_nf
  norm_num
  ring

#print axioms selectedCheckPhase
#print axioms selectedCheckOnsiteTarget
#print axioms selectedCheckZTarget
#print axioms selectedCheckOnsiteBits
#print axioms selectedCheckZBits
#print axioms selectedCheckOnsiteWord
#print axioms selectedCheckZWord
#print axioms selectedCheckOnsiteWord_exact
#print axioms selectedCheckZWord_exact
#print axioms selectedCheckW01
#print axioms selectedCheckW02
#print axioms selectedCheckCX02
#print axioms selectedCheckCX02_is_actual_route
#print axioms selectedCheckCX02_exact
#print axioms selectedCheckPairWord
#print axioms selectedCheckPairTarget
#print axioms selectedCheckPairBits
#print axioms selectedCheckPairWord_length
#print axioms selectedCheckPairWord_line
#print axioms selectedCheckPairWord_exact
#print axioms selectedCheckSite0
#print axioms selectedCheckSite2
#print axioms selectedCheckPair_global
#print axioms selectedCheckOnsite_global
#print axioms selectedCheckPair_global_nearest
#print axioms selectedCheckPair_global_length
#print axioms selectedCheckPair_phase_entry
#print axioms selectedCheckPair_ordered_entry

private def check_native_code {V : Type} (coordinate : V → ℕ) :
    SelectedNativeInstruction V → ℕ × List ℕ
  | .inl (g,v) => (g.val,[coordinate v])
  | .inr (c,t) => (4,[coordinate c,coordinate t])

/- Finite literal traces: case 0 is the onsite word, case 1 the pair word,
case 2 its d=1,L=3,x=0,y=2,j=0 doubled-grid program. Labels 0..3 are
native single-qubit labels; label 4 records ordered control/target wires. -/
#eval "SELECTED_NATIVE_WORDS_BEGIN"
#eval IO.println <| reprStr ([(0,selectedCheckOnsiteWord.map (check_native_code Fin.val)),
  (1,selectedCheckPairWord.map (check_native_code Fin.val)),
  (2,(doubledNativePairProgram selectedCheckSite0 selectedCheckSite2 0 (by decide)
    selectedCheckPairWord).map (check_native_code (fun p => (p 0).val)))] :
    List (ℕ × List (ℕ × List ℕ)))
#eval "SELECTED_NATIVE_WORDS_END"
end TrotterLongRangeResearch
