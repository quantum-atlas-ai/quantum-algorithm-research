import QuantumAlgorithmResearch.DenseHistory.FinitePauliCentral
import Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual known constant controls on local wires 0,1,2. Controlled X and H use
outer control 0 and old target 1; wire 2 is an arbitrary spectator. The
31-tag T/T-adjoint words instead use wire 2 as newly clean AND work and
restore it exactly. Their controlled-action theorem is restricted to that
clean new work, with both old bits arbitrary and coherently superposed.

The controlled CNOT is the actual fifteen-tag Toffoli on all three arbitrary
old bits. No knownQubitAnglesOfUnitary or semantic matrix gate is a producer.
The CH word is the specified seven-tag V conjugation of the actual CZ word,
with exact V Z V-adjoint = H and no discarded global phase.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlConstants

open Matrix Qatlib TaylorFiniteInstructions
open FinitePauliCentral hiding ordinary controlled
open scoped Classical BigOperators

def controlledX : List (Instruction 3) := [.cnot 0 1]

/-- Here wire 2 is an old target, not clean work. -/
def controlledCNOT : List (Instruction 3) := toffoliInstructions 0 1 2

def phaseWord (adjoint : Bool) : List (Instruction 3) :=
  if adjoint then [.tadj 2] else [.t 2]

/-- Only this word's correct control action requires new wire 2 initially zero. -/
def controlledT (adjoint : Bool) : List (Instruction 3) :=
  (controlledCNOT ++ phaseWord adjoint) ++ wordAdjoint controlledCNOT

def vWord : List (Instruction 3) := [.tadj 1,.tadj 1,.h 1,.t 1,.h 1,.t 1,.t 1]

def controlledH : List (Instruction 3) :=
  (wordAdjoint vWord ++ FinitePauliCentral.czInstructions) ++ vWord

noncomputable def matrix (w : List (Instruction 3)) : Matrix (Reg 3) (Reg 3) ℂ :=
  reflectionProgramMatrix (w.map interpret)

private theorem legal_single (g : Instruction 3) (hg : reflectionGateLegal (interpret g)) :
    reflectionLegal (([g] : List (Instruction 3)).map interpret) := by
  intro z hz
  have he : z=interpret g := by simpa using hz
  subst z
  exact hg

private theorem legal_append (u v : List (Instruction 3))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

private theorem legal_adjoint (w : List (Instruction 3)) (hw : reflectionLegal (w.map interpret)) :
    reflectionLegal ((wordAdjoint w).map interpret) := by
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ hw

theorem controlledX_legal : reflectionLegal (controlledX.map interpret) :=
  legal_single _ (by decide : (0 : Fin 3)≠1)

theorem controlledCNOT_legal : reflectionLegal (controlledCNOT.map interpret) := by
  rw [controlledCNOT,interpret_toffoliInstructions]
  exact (local_toffoli_fifteen_exact 3 0 1 2 (by decide) (by decide) (by decide)).2.1

theorem phaseWord_legal (adjoint : Bool) : reflectionLegal ((phaseWord adjoint).map interpret) := by
  cases adjoint
  · exact legal_single _ tGate_mem_unitary
  · exact legal_single _ tGateAdj_mem_unitary

theorem controlledT_legal (adjoint : Bool) : reflectionLegal ((controlledT adjoint).map interpret) :=
  legal_append _ _ (legal_append _ _ controlledCNOT_legal (phaseWord_legal adjoint))
    (legal_adjoint _ controlledCNOT_legal)

theorem vWord_legal : reflectionLegal (vWord.map interpret) := by
  intro g hg
  simp only [vWord,List.map_cons,List.map_nil,interpret,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact tGate_mem_unitary | exact tGateAdj_mem_unitary | exact hadamard_unitary

theorem controlledH_legal : reflectionLegal (controlledH.map interpret) :=
  legal_append _ _
    (legal_append _ _ (legal_adjoint _ vWord_legal) FinitePauliCentral.czInstructions_legal) vWord_legal

theorem controlledX_length : controlledX.length=1 := rfl
theorem controlledCNOT_length : controlledCNOT.length=15 := rfl
theorem vWord_length : vWord.length=7 := rfl

theorem controlledT_length (adjoint : Bool) : (controlledT adjoint).length=31 := by
  cases adjoint <;> simp [controlledT,phaseWord,List.length_append,wordAdjoint_length,controlledCNOT_length]

theorem controlledH_length : controlledH.length=17 := by
  simp [controlledH,List.length_append,wordAdjoint_length,vWord_length,FinitePauliCentral.czInstructions]

theorem controlledX_basis (x : Reg 3) :
    Run 1 (reflectionCompile (controlledX.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x 1 (x 1 ^^ x 0)) := by
  simpa [controlledX,run_reflectionCompile,reflectionProgramMatrix,interpret,reflectionGateMatrix] using
    applyGate_cnotGate_ket 3 0 1 (by decide) x

theorem controlledCNOT_basis (x : Reg 3) :
    Run 1 (reflectionCompile (controlledCNOT.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  simpa only [controlledCNOT,interpret_toffoliInstructions] using
    (local_toffoli_fifteen_exact 3 0 1 2 (by decide) (by decide) (by decide)).2.2 x

private theorem update_work (c t s v : Bool) : Function.update (bits c t s) 2 v=bits c t v := by
  funext i
  fin_cases i <;> simp [bits,Function.update]

noncomputable def phaseScalar (adjoint : Bool) : ℂ :=
  if adjoint then Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I)
  else Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I)

noncomputable def phaseOn (adjoint b : Bool) : ℂ := if b then phaseScalar adjoint else 1

private theorem wire_diagonal_basis (w : Fin 3) (d : Bool → ℂ) (x : Reg 3) :
    ApplyGate (wireGate 3 w (Matrix.diagonal d)) (Qatlib.Foundations.PureStateMath.Ket x)=d (x w) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_wireGate_ket]
  have hup : Function.update x w (x w)=x := Function.update_eq_self w x
  cases hx : x w <;> simp only [Matrix.diagonal_apply,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false,zero_smul,add_zero,zero_add]
  all_goals rw [hx] at hup; rw [hup]

private theorem phaseWord_basis (adjoint : Bool) (x : Reg 3) :
    Run 1 (reflectionCompile ((phaseWord adjoint).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=
      phaseOn adjoint (x 2) • Qatlib.Foundations.PureStateMath.Ket x := by
  cases adjoint
  · change ApplyGate (wireGate 3 2 (Rz (Real.pi/4))) (Qatlib.Foundations.PureStateMath.Ket x)=_
    rw [Rz,wire_diagonal_basis]
    simp [phaseOn,phaseScalar]
  · change ApplyGate (wireGate 3 2 (Rz (-(Real.pi/4)))) (Qatlib.Foundations.PureStateMath.Ket x)=_
    rw [Rz,wire_diagonal_basis]
    simp [phaseOn,phaseScalar]

private theorem inverse_basis (w : List (Instruction 3)) (hw : reflectionLegal (w.map interpret))
    (x y : Reg 3)
    (hxy : Run 1 (reflectionCompile (w.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket y) :
    Run 1 (reflectionCompile ((wordAdjoint w).map interpret)) (Qatlib.Foundations.PureStateMath.Ket y)=Qatlib.Foundations.PureStateMath.Ket x := by
  rw [interpret_wordAdjoint,← hxy,run_reflectionCompile,run_reflectionCompile,
    reflectionAdjoint_matrix _ hw,← applyGate_mul]
  have hu := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hw)
  simp only [Matrix.star_eq_conjTranspose] at hu
  rw [hu,applyGate_one]

/-- Full old-control/target basis action, with exact phase and restored new work. -/
theorem controlledT_clean_basis (adjoint c t : Bool) :
    Run 1 (reflectionCompile ((controlledT adjoint).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (bits c t false))=
      phaseOn adjoint (c && t) • Qatlib.Foundations.PureStateMath.Ket (bits c t false) := by
  have hc : Run 1 (reflectionCompile (controlledCNOT.map interpret)) (Qatlib.Foundations.PureStateMath.Ket (bits c t false))=
      Qatlib.Foundations.PureStateMath.Ket (bits c t (c && t)) := by
    have h := controlledCNOT_basis (bits c t false)
    rw [update_work] at h
    simpa [bits] using h
  have hi := inverse_basis controlledCNOT controlledCNOT_legal (bits c t false) (bits c t (c && t)) hc
  simp only [controlledT,List.map_append,reflectionCompile_append,run_append]
  rw [hc,phaseWord_basis,run_reflectionCompile_smul,hi]
  simp [bits]

/-- Concrete zero-new-work embedding. It is not an assumption that an actual
output was reset; the basis law proves the new work is restored. -/
noncomputable def cleanEmbed (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) : Qatlib.Foundations.PureStateMath.QState (Reg 3) :=
  ∑ ct,ψ ct • Qatlib.Foundations.PureStateMath.Ket (bits ct.1 ct.2 false)

private theorem control_phase_action (adjoint : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) (c t : Bool) :
    ApplyGate (controlOracle (if adjoint then tGateAdj else tGate)) ψ (c,t)=
      phaseOn adjoint (c && t)*ψ (c,t) := by
  cases adjoint <;> cases c <;> cases t <;>
    simp [ApplyGate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,
      tGate,tGateAdj,Rz,Matrix.diagonal_apply,Matrix.one_apply,phaseOn,phaseScalar]

/-- Strong coherent old-space action on clean new AND work, with no condition
on the old control/target amplitudes. No dirty-new-work law is asserted. -/
theorem controlledT_clean_coherent (adjoint : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Bool)) :
    Run 1 (reflectionCompile ((controlledT adjoint).map interpret)) (cleanEmbed ψ)=
      cleanEmbed (ApplyGate (controlOracle (if adjoint then tGateAdj else tGate)) ψ) := by
  simp only [cleanEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul,
    controlledT_clean_basis,smul_smul]
  apply Finset.sum_congr rfl
  rintro ⟨c,t⟩ _
  rw [control_phase_action,mul_comm]

/-! The seven actual target tags have the exact one-qubit matrix below. -/

noncomputable def vMatrix : Matrix Bool Bool ℂ :=
  tGate*tGate*Hadamard*tGate*Hadamard*tGateAdj*tGateAdj

private noncomputable def sPlus : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then Complex.I else 1)

private noncomputable def sMinus : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then -Complex.I else 1)

private theorem positive_exp_square :
    Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I)*Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I)=Complex.I := by
  rw [← Complex.exp_add,
    show (((Real.pi/4:ℝ):ℂ)*Complex.I)+(((Real.pi/4:ℝ):ℂ)*Complex.I)=
      (Real.pi:ℂ)/2*Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private theorem negative_exp_square :
    Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I)*
      Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I)=-Complex.I := by
  rw [← Complex.exp_add,
    show (((-(Real.pi/4):ℝ):ℂ)*Complex.I)+(((-(Real.pi/4):ℝ):ℂ)*Complex.I)=
      -((Real.pi:ℂ)/2*Complex.I) by push_cast; ring,
    Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]

private theorem positive_exp_square_cast :
    Complex.exp ((Real.pi:ℂ)/4*Complex.I)*Complex.exp ((Real.pi:ℂ)/4*Complex.I)=Complex.I := by
  simpa using positive_exp_square

private theorem negative_exp_square_cast :
    Complex.exp (-((Real.pi:ℂ)/4*Complex.I))*Complex.exp (-((Real.pi:ℂ)/4*Complex.I))=-Complex.I := by
  simpa using negative_exp_square

private theorem t_square : tGate*tGate=sPlus := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,tGate,Rz,sPlus,positive_exp_square_cast]

private theorem tadj_square : tGateAdj*tGateAdj=sMinus := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,tGateAdj,Rz,sMinus,negative_exp_square_cast]

private theorem positive_eighth :
    Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I)=((Real.sqrt 2:ℂ)/2)*(1+Complex.I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast
  ring

private theorem positive_eighth_cast :
    Complex.exp ((Real.pi:ℂ)/4*Complex.I)=((Real.sqrt 2:ℂ)/2)*(1+Complex.I) := by
  simpa using positive_eighth

private theorem t_value : tGate=Matrix.diagonal
    (fun b : Bool => if b then ((Real.sqrt 2:ℂ)/2)*(1+Complex.I) else 1) := by
  ext a b
  cases a <;> cases b <;> simp [tGate,Rz,positive_eighth_cast]

private theorem v_grouped : vMatrix=(tGate*tGate)*Hadamard*tGate*Hadamard*(tGateAdj*tGateAdj) := by
  simp only [vMatrix,Matrix.mul_assoc]

theorem vMatrix_unitary : vMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  unfold vMatrix
  have h2 := (Matrix.unitaryGroup Bool ℂ).mul_mem tGate_mem_unitary tGate_mem_unitary
  have h3 := (Matrix.unitaryGroup Bool ℂ).mul_mem h2 hadamard_unitary
  have h4 := (Matrix.unitaryGroup Bool ℂ).mul_mem h3 tGate_mem_unitary
  have h5 := (Matrix.unitaryGroup Bool ℂ).mul_mem h4 hadamard_unitary
  have h6 := (Matrix.unitaryGroup Bool ℂ).mul_mem h5 tGateAdj_mem_unitary
  exact (Matrix.unitaryGroup Bool ℂ).mul_mem h6 tGateAdj_mem_unitary

private theorem i_cube : Complex.I^3=-Complex.I := by
  calc
    Complex.I^3=(Complex.I*Complex.I)*Complex.I := by ring
    _=-Complex.I := by simp [Complex.I_mul_I]

set_option maxHeartbeats 1200000 in
private theorem v_intertwines_z : vMatrix*PauliZ=Hadamard*vMatrix := by
  simp only [v_grouped,t_square,tadj_square]
  simp only [t_value]
  have hroot : (Real.sqrt 2:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)))
  have hrootmul : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    simpa only [pow_two] using sqrt2_sq
  ext a b
  cases a <;> cases b
  all_goals simp [Matrix.mul_apply,sPlus,sMinus,Hadamard,PauliZ]
  all_goals field_simp [hroot]
  all_goals ring_nf
  all_goals norm_num [sqrt2_sq,Complex.I_sq,i_cube,pow_succ,hrootmul,Complex.I_mul_I,mul_assoc]
  all_goals ring

/-- Phase-accurate one-qubit identity of the actual seven-tag word. -/
theorem v_conjugates_z : vMatrix*PauliZ*vMatrixᴴ=Hadamard := by
  rw [v_intertwines_z,Matrix.mul_assoc]
  have hu : vMatrix*vMatrixᴴ=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp vMatrix_unitary
  rw [hu,Matrix.mul_one]

private theorem matrix_append (u v : List (Instruction 3)) : matrix (u++v)=matrix v*matrix u := by
  unfold matrix
  rw [List.map_append,reflectionProgramMatrix_append]

private theorem matrix_adjoint (w : List (Instruction 3)) (hw : reflectionLegal (w.map interpret)) :
    matrix (wordAdjoint w)=(matrix w)ᴴ := by
  unfold matrix
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ hw]

theorem vWord_matrix : matrix vWord=wireGate 3 1 vMatrix := by
  simp only [matrix,vWord,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    Matrix.one_mul,reflectionGateMatrix,wireGate_mul,vMatrix]

/-- A full reader keeping outer control, target and arbitrary scratch. -/
def readEquiv : Reg 3 ≃ Bool × (Bool × Bool) where
  toFun x := (x 0,(x 1,x 2))
  invFun y := bits y.1 y.2.1 y.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := by rcases y with ⟨c,t,s⟩; rfl

private theorem bits_eq (c t s c' t' s' : Bool) :
    bits c t s=bits c' t' s' ↔ c=c' ∧ t=t' ∧ s=s' := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

private theorem middle_coordinates (U : Matrix Bool Bool ℂ) :
    relabelGate readEquiv (wireGate 3 1 U)=
      parallelOracle (J := Bool) (TensorGate U (1 : Matrix Bool Bool ℂ)) := by
  ext ⟨c,t,s⟩ ⟨c',t',s'⟩
  change wireGate 3 1 U (bits c t s) (bits c' t' s')=_
  rw [wireGate_apply]
  have hs : (∀ k : Fin 3, k≠1 → bits c t s k=bits c' t' s' k) ↔ c=c' ∧ s=s' := by
    constructor
    · intro h; exact ⟨h 0 (by decide),h 2 (by decide)⟩
    · rintro ⟨rfl,rfl⟩ k hk
      fin_cases k
      · rfl
      · exact False.elim (hk rfl)
      · rfl
  have hi :
      (if ∀ k : Fin 3, k≠1 → bits c t s k=bits c' t' s' k
        then U (bits c t s 1) (bits c' t' s' 1) else (0:ℂ))=
      (if c=c' ∧ s=s' then U (bits c t s 1) (bits c' t' s' 1) else 0) :=
    ite_cond_congr (propext hs)
  erw [hi]
  by_cases hc : c=c' <;> by_cases ht : s=s' <;>
    simp [parallelOracle,Qatlib.Concepts.BlockEncoding.LCU.select,TensorGate,Matrix.one_apply,hc,ht,bits]

private theorem cz_coordinates :
    relabelGate readEquiv (matrix FinitePauliCentral.czInstructions)=
      controlOracle (TensorGate PauliZ (1 : Matrix Bool Bool ℂ)) := by
  ext ⟨c,t,s⟩ ⟨c',t',s'⟩
  have h := congrFun (FinitePauliCentral.cz_basis c' t' s') (bits c t s)
  have he : matrix FinitePauliCentral.czInstructions (bits c t s) (bits c' t' s')=
      (if c' && t' then (-1:ℂ) else 1)*(if bits c t s=bits c' t' s' then 1 else 0) := by
    simpa [matrix,FinitePauliCentral.act,FinitePauliCentral.wordMatrix,ApplyGate,
      Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,smul_eq_mul] using h
  change matrix FinitePauliCentral.czInstructions (bits c t s) (bits c' t' s')=_
  rw [he]
  cases c <;> cases t <;> cases s <;> cases c' <;> cases t' <;> cases s' <;>
    simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,TensorGate,PauliZ,bits_eq]

private theorem relabel_adjoint {I J : Type} (e : I ≃ J) (A : Matrix I I ℂ) :
    relabelGate e Aᴴ=(relabelGate e A)ᴴ := by ext i j; rfl

/-- Full-space CH matrix: false gives identity, true gives H, and wire 2
is an arbitrary retained spectator. No clean scratch premise is used. -/
theorem controlledH_matrix :
    relabelGate readEquiv (matrix controlledH)=
      controlOracle (TensorGate Hadamard (1 : Matrix Bool Bool ℂ)) := by
  simp only [controlledH,matrix_append,matrix_adjoint _ vWord_legal,
    Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,relabel_adjoint,vWord_matrix,middle_coordinates,cz_coordinates]
  let U := TensorGate vMatrix (1 : Matrix Bool Bool ℂ)
  let R := TensorGate PauliZ (1 : Matrix Bool Bool ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    tensorGate_unitary vMatrix_unitary (Submonoid.one_mem _)
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.controlled_sandwich Uᴴ R (adjoint_unitary hU)
  have hc : parallelOracle (J := Bool) U*controlOracle R*(parallelOracle (J := Bool) U)ᴴ=
      controlOracle (U*R*Uᴴ) := by
    simpa only [parallelOracle_adjoint,Matrix.conjTranspose_conjTranspose] using h
  have htarget : U*R*Uᴴ=TensorGate Hadamard (1 : Matrix Bool Bool ℂ) := by
    dsimp only [U,R]
    simp only [tensorGate_conjTranspose,Matrix.conjTranspose_one,tensorGate_mul,Matrix.one_mul]
    rw [v_conjugates_z]
  rw [htarget] at hc
  simpa only [U,R,Matrix.mul_assoc] using hc

/-- Every elementary word and its literal inverse keep exactly the charged
length. The inverse proof uses actual known-gate legality. -/
theorem inverse_resources (w : List (Instruction 3)) (hw : reflectionLegal (w.map interpret)) :
    reflectionLegal ((wordAdjoint w).map interpret) ∧
      (wordAdjoint w).length=w.length ∧
      QueryCount (reflectionCompile ((wordAdjoint w).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=w.length := by
  exact ⟨legal_adjoint w hw,wordAdjoint_length w,queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length]⟩

theorem controlledX_resources :
    reflectionLegal (controlledX.map interpret) ∧
      QueryCount (reflectionCompile (controlledX.map interpret))=0 ∧
      GateCount (reflectionCompile (controlledX.map interpret))=1 := by
  exact ⟨controlledX_legal,queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,controlledX_length]⟩

theorem controlledCNOT_resources :
    reflectionLegal (controlledCNOT.map interpret) ∧
      QueryCount (reflectionCompile (controlledCNOT.map interpret))=0 ∧
      GateCount (reflectionCompile (controlledCNOT.map interpret))=15 := by
  exact ⟨controlledCNOT_legal,queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,controlledCNOT_length]⟩

theorem controlledT_resources (adjoint : Bool) :
    reflectionLegal ((controlledT adjoint).map interpret) ∧
      QueryCount (reflectionCompile ((controlledT adjoint).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlledT adjoint).map interpret))=31 := by
  exact ⟨controlledT_legal adjoint,queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,controlledT_length]⟩

theorem controlledH_resources :
    reflectionLegal (controlledH.map interpret) ∧
      QueryCount (reflectionCompile (controlledH.map interpret))=0 ∧
      GateCount (reflectionCompile (controlledH.map interpret))=17 := by
  exact ⟨controlledH_legal,queryCount_reflectionCompile _,by
    rw [gateCount_reflectionCompile,List.length_map,controlledH_length]⟩

theorem controlledT_inverse_matrix (adjoint : Bool) :
    matrix (wordAdjoint (controlledT adjoint))=(matrix (controlledT adjoint))ᴴ :=
  matrix_adjoint _ (controlledT_legal adjoint)

theorem controlledH_inverse_matrix : matrix (wordAdjoint controlledH)=(matrix controlledH)ᴴ :=
  matrix_adjoint _ controlledH_legal

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlConstants
