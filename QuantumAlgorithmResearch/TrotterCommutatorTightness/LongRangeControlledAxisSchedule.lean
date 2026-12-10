import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeDoubleControlledRotation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeVisit

/-! The actual one/two-control Python Gray schedules, including every control
pattern. Exactness requires an ideal axis satisfying X A X = A-adjoint;
an arbitrary synthesized root is handled by a separate perturbation bound. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def axisScheduleX : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

theorem axisScheduleX_sq : axisScheduleX*axisScheduleX=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axisScheduleX,Matrix.mul_apply,Fin.sum_univ_two]

private def axisControlFamily {C : Type} [DecidableEq C]
    (F : C → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (C × Fin 2) (C × Fin 2) ℂ :=
  fun p q => if p.1=q.1 then F p.1 p.2 q.2 else 0

private theorem axisControlFamily_mul {C : Type} [Fintype C] [DecidableEq C]
    (F G : C → Matrix (Fin 2) (Fin 2) ℂ) :
    axisControlFamily F*axisControlFamily G=axisControlFamily (fun c => F c*G c) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d
  · subst d
    simp [axisControlFamily,Matrix.mul_apply,Fintype.sum_prod_type]
  · simp [axisControlFamily,Matrix.mul_apply,Fintype.sum_prod_type,h]

private theorem axisPairTarget_family (A : Matrix (Fin 2) (Fin 2) ℂ) :
    targetRotationLift A=axisControlFamily (fun _ : Fin 2 => A) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d <;> simp [targetRotationLift,axisControlFamily,TensorGate,h]

private theorem axisPairCX_family :
    pairCnot=axisControlFamily (fun c : Fin 2 => if c=0 then 1 else axisScheduleX) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases i <;> fin_cases d <;> fin_cases j <;>
    norm_num [axisControlFamily,axisScheduleX,pairCnot,relabelGate,CNOT,permMatrix,
      cnotFlip,boolEquivFin2]

private theorem axisTripleTarget_family (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTargetLift A=axisControlFamily (fun _ : Fin 2 × Fin 2 => A) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c=d <;> simp [tripleTargetLift,axisControlFamily,TensorGate,h]

private theorem axisTripleCX0_family :
    tripleCnot0=axisControlFamily (fun c : Fin 2 × Fin 2 => if c.1=0 then 1 else axisScheduleX) := by
  ext ⟨⟨c,d⟩,i⟩ ⟨⟨e,f⟩,j⟩
  change (if (c,d)=(e,f) then
    (if c=0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else relabelGate boolEquivFin2 PauliX) i j else 0)=_
  fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [axisControlFamily,axisScheduleX,relabelGate,PauliX,permMatrix,boolEquivFin2]

private theorem axisTripleCX1_family :
    tripleCnot1=axisControlFamily (fun c : Fin 2 × Fin 2 => if c.2=0 then 1 else axisScheduleX) := by
  ext ⟨⟨c,d⟩,i⟩ ⟨⟨e,f⟩,j⟩
  change (if (c,d)=(e,f) then
    (if d=0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else relabelGate boolEquivFin2 PauliX) i j else 0)=_
  fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [axisControlFamily,axisScheduleX,relabelGate,PauliX,permMatrix,boolEquivFin2]

def controlledAxisOneProduct (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pairCnot*targetRotationLift (if s=0 then A else Aᴴ)*pairCnot*targetRotationLift A

def controlledAxisTwoProduct (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2) :
    Matrix TripleWire TripleWire ℂ :=
  tripleCnot0*tripleTargetLift (if s.1=0 then A else Aᴴ)*
    tripleCnot1*tripleTargetLift (if s.1=s.2 then A else Aᴴ)*
    tripleCnot0*tripleTargetLift (if s.2=0 then A else Aᴴ)*tripleCnot1*tripleTargetLift A

private theorem axisSchedule_algebra (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*A*axisScheduleX=Aᴴ) :
    Aᴴ*A=1 ∧ A*Aᴴ=1 ∧ axisScheduleX*A=Aᴴ*axisScheduleX ∧
      axisScheduleX*Aᴴ=A*axisScheduleX := by
  have hl : Aᴴ*A=1 := by simpa only [Matrix.star_eq_conjTranspose] using hA.1
  have hr : A*Aᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using hA.2
  have hx : axisScheduleX*A=Aᴴ*axisScheduleX := by
    rw [← haxis,Matrix.mul_assoc _ _ axisScheduleX,axisScheduleX_sq,Matrix.mul_one]
  have hy : axisScheduleX*Aᴴ=A*axisScheduleX := by
    rw [← haxis]
    simp only [← Matrix.mul_assoc,axisScheduleX_sq,Matrix.one_mul]
  exact ⟨hl,hr,hx,hy⟩

theorem controlledAxisOneProduct_exact (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*A*axisScheduleX=Aᴴ) :
    controlledAxisOneProduct A s=
      axisControlFamily (fun c : Fin 2 => if c=s then A^2 else 1) := by
  obtain ⟨hl,hr,hx,hy⟩ := axisSchedule_algebra A hA haxis
  have hxa (B) : axisScheduleX*(A*B)=Aᴴ*(axisScheduleX*B) := by rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc]
  have hxb (B) : axisScheduleX*(Aᴴ*B)=A*(axisScheduleX*B) := by rw [← Matrix.mul_assoc,hy,Matrix.mul_assoc]
  have hxx (B) : axisScheduleX*(axisScheduleX*B)=B := by rw [← Matrix.mul_assoc,axisScheduleX_sq,Matrix.one_mul]
  rw [controlledAxisOneProduct,axisPairCX_family,axisPairTarget_family,axisPairTarget_family]
  simp only [axisControlFamily_mul]
  congr 1
  funext c
  fin_cases s <;> fin_cases c <;>
    simp [Matrix.mul_assoc,hxa,hxb,hxx,hl,pow_two]

theorem controlledAxisTwoProduct_exact (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*A*axisScheduleX=Aᴴ) :
    controlledAxisTwoProduct A s=
      axisControlFamily (fun c : Fin 2 × Fin 2 => if c=s then A^4 else 1) := by
  obtain ⟨hl,hr,hx,hy⟩ := axisSchedule_algebra A hA haxis
  have hxa (B) : axisScheduleX*(A*B)=Aᴴ*(axisScheduleX*B) := by rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc]
  have hxb (B) : axisScheduleX*(Aᴴ*B)=A*(axisScheduleX*B) := by rw [← Matrix.mul_assoc,hy,Matrix.mul_assoc]
  have hxx (B) : axisScheduleX*(axisScheduleX*B)=B := by rw [← Matrix.mul_assoc,axisScheduleX_sq,Matrix.one_mul]
  have hab (B) : A*(Aᴴ*B)=B := by rw [← Matrix.mul_assoc,hr,Matrix.one_mul]
  have hba (B) : Aᴴ*(A*B)=B := by rw [← Matrix.mul_assoc,hl,Matrix.one_mul]
  simp only [controlledAxisTwoProduct,axisTripleCX0_family,axisTripleCX1_family,
    axisTripleTarget_family,axisControlFamily_mul]
  congr 1
  funext ⟨c,d⟩
  rcases s with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_assoc,hxa,hxb,hxx,hab,hba,hl,hr,pow_succ]

def axisScheduleTripleConfigEquiv : TripleWire ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1.1,p.1.2,p.2]
  invFun x := ((x 0,x 1),x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem axisScheduleX_relabel : axisScheduleX=relabelGate boolEquivFin2 PauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axisScheduleX,relabelGate,PauliX,permMatrix,boolEquivFin2]

private theorem axisPairTarget_relabel (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelGate pairConfigEquiv (targetRotationLift A)=embedOneQubit (1 : Fin 2) A := by
  ext x y
  have he : (∀ w : Fin 2, w ≠ 1 → x w=y w) ↔ x 0=y 0 := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h w hw; fin_cases w
      · exact h
      · contradiction
  change (TensorGate 1 A) (x 0,x 1) (y 0,y 1)=_
  simp only [embedOneQubit,he,tensorGate_apply,Matrix.one_apply]
  split_ifs <;> simp_all

private theorem axisPairCX_relabel :
    relabelGate pairConfigEquiv pairCnot=physicalCX (0 : Fin 2) 1 :=
  pairConfigMatrix_eq pairCnot

private theorem axisTripleTarget_relabel (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelGate axisScheduleTripleConfigEquiv (tripleTargetLift A)=embedOneQubit (2 : Fin 3) A := by
  ext x y
  have he : (∀ w : Fin 3, w ≠ 2 → x w=y w) ↔ x 0=y 0 ∧ x 1=y 1 := by
    constructor
    · intro h; exact ⟨h 0 (by decide),h 1 (by decide)⟩
    · rintro ⟨h0,h1⟩ w hw
      fin_cases w
      · exact h0
      · exact h1
      · contradiction
  change (TensorGate 1 A) ((x 0,x 1),x 2) ((y 0,y 1),y 2)=_
  simp only [embedOneQubit,he,tensorGate_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem axisTripleCX0_relabel :
    relabelGate axisScheduleTripleConfigEquiv tripleCnot0=physicalCX (0 : Fin 3) 2 := by
  ext x y
  have he : (∀ w : Fin 3, w ≠ 0 → w ≠ 2 → x w=y w) ↔ x 1=y 1 := by
    constructor
    · intro h; exact h 1 (by decide) (by decide)
    · intro h w hw0 hw2
      fin_cases w
      · contradiction
      · exact h
      · contradiction
  rw [axisTripleCX0_family]
  change (if (x 0,x 1)=(y 0,y 1) then
      (if x 0=0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else axisScheduleX) (x 2) (y 2) else 0)=_
  simp only [physicalCX,embedTwoQubit]
  simp only [he,axisPairCX_family]
  by_cases h0 : x 0=y 0 <;> by_cases h1 : x 1=y 1 <;>
    simp [axisControlFamily,Prod.mk.injEq,h0,h1]

private theorem axisTripleCX1_relabel :
    relabelGate axisScheduleTripleConfigEquiv tripleCnot1=physicalCX (1 : Fin 3) 2 := by
  ext x y
  have he : (∀ w : Fin 3, w ≠ 1 → w ≠ 2 → x w=y w) ↔ x 0=y 0 := by
    constructor
    · intro h; exact h 0 (by decide) (by decide)
    · intro h w hw1 hw2
      fin_cases w
      · exact h
      · contradiction
      · contradiction
  rw [axisTripleCX1_family]
  change (if (x 0,x 1)=(y 0,y 1) then
      (if x 1=0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else axisScheduleX) (x 2) (y 2) else 0)=_
  simp only [physicalCX,embedTwoQubit]
  simp only [he,axisPairCX_family]
  by_cases h0 : x 0=y 0 <;> by_cases h1 : x 1=y 1 <;>
    simp [axisControlFamily,Prod.mk.injEq,h0,h1]

def controlledAxisOneFactors (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    List (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  [embedOneQubit 1 A,physicalCX 0 1,
    embedOneQubit 1 (if s=0 then A else Aᴴ),physicalCX 0 1]

def controlledAxisTwoFactors (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2) :
    List (Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :=
  [embedOneQubit 2 A,physicalCX 1 2,
    embedOneQubit 2 (if s.2=0 then A else Aᴴ),physicalCX 0 2,
    embedOneQubit 2 (if s.1=s.2 then A else Aᴴ),physicalCX 1 2,
    embedOneQubit 2 (if s.1=0 then A else Aᴴ),physicalCX 0 2]

def controlledAxisOneSchedule (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := operation id (controlledAxisOneFactors A s)

def controlledAxisTwoSchedule (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := operation id (controlledAxisTwoFactors A s)

def controlledAxisOneTarget (s : Fin 2) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  fun x y => if x 0=y 0 then (if x 0=s then U else 1) (x 1) (y 1) else 0

def controlledAxisTwoTarget (s : Fin 2 × Fin 2) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  fun x y => if (x 0,x 1)=(y 0,y 1) then
    (if (x 0,x 1)=s then U else 1) (x 2) (y 2) else 0

theorem controlledAxisOneSchedule_product (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    controlledAxisOneSchedule A s=relabelGate pairConfigEquiv (controlledAxisOneProduct A s) := by
  simp only [controlledAxisOneSchedule,controlledAxisOneFactors,operation,id_eq,
    Matrix.one_mul,controlledAxisOneProduct,CircuitRelabel.relabelGate_mul,
    axisPairTarget_relabel,axisPairCX_relabel]

theorem controlledAxisTwoSchedule_product (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2) :
    controlledAxisTwoSchedule A s=relabelGate axisScheduleTripleConfigEquiv (controlledAxisTwoProduct A s) := by
  simp only [controlledAxisTwoSchedule,controlledAxisTwoFactors,operation,id_eq,
    Matrix.one_mul,controlledAxisTwoProduct,CircuitRelabel.relabelGate_mul,
    axisTripleTarget_relabel,axisTripleCX0_relabel,axisTripleCX1_relabel]

theorem controlledAxisOneSchedule_exact (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*A*axisScheduleX=Aᴴ) :
    controlledAxisOneSchedule A s=controlledAxisOneTarget s (A^2) := by
  rw [controlledAxisOneSchedule_product,controlledAxisOneProduct_exact A s hA haxis]
  rfl

theorem controlledAxisTwoSchedule_exact (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*A*axisScheduleX=Aᴴ) :
    controlledAxisTwoSchedule A s=controlledAxisTwoTarget s (A^4) := by
  rw [controlledAxisTwoSchedule_product,controlledAxisTwoProduct_exact A s hA haxis]
  rfl

#print axioms axisScheduleX
#print axioms axisScheduleX_sq
#print axioms controlledAxisOneProduct
#print axioms controlledAxisTwoProduct
#print axioms controlledAxisOneProduct_exact
#print axioms controlledAxisTwoProduct_exact
#print axioms axisScheduleTripleConfigEquiv
#print axioms controlledAxisOneFactors
#print axioms controlledAxisTwoFactors
#print axioms controlledAxisOneSchedule
#print axioms controlledAxisTwoSchedule
#print axioms controlledAxisOneTarget
#print axioms controlledAxisTwoTarget
#print axioms controlledAxisOneSchedule_product
#print axioms controlledAxisTwoSchedule_product
#print axioms controlledAxisOneSchedule_exact
#print axioms controlledAxisTwoSchedule_exact
end TrotterLongRangeResearch
