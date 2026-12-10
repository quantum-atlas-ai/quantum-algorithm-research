import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import QuantumAlgorithmResearch.DenseHistory.FinitePauliControlPrefix
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Canonical proof-side controlled references in the actual outer-zero / old-
successor reader. These matrices are comparison objects only: no finite word
constructor calls controlLift, gateReference, a matrix entry, or an Euler
extractor. The entry formulas retain every old physical spectator.

The actual Word phase reference and Rotation controlled matrix are identified
with the same canonical reference from their genuine complete entry laws.
No caller action law or dirty-new-scratch correctness premise is introduced.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlReference

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

def oldRead (N : ℕ) (x : Reg (N+1)) : Reg N := fun i => x i.succ

def join (N : ℕ) (b : Bool) (x : Reg N) : Reg (N+1) :=
  (FinitePauliControlPrefix.readEquiv N).symm (b,x)

@[simp] theorem join_zero (N : ℕ) (b : Bool) (x : Reg N) : join N b x 0=b := rfl
@[simp] theorem join_succ (N : ℕ) (b : Bool) (x : Reg N) (i : Fin N) :
    join N b x i.succ=x i := rfl
@[simp] theorem oldRead_join (N : ℕ) (b : Bool) (x : Reg N) : oldRead N (join N b x)=x := rfl

theorem reader (N : ℕ) (x : Reg (N+1)) :
    FinitePauliControlPrefix.readEquiv N x=(x 0,oldRead N x) := rfl

theorem physical_eq_iff (N : ℕ) (x y : Reg (N+1)) :
    x=y ↔ x 0=y 0 ∧ oldRead N x=oldRead N y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h0,ho⟩
    apply (FinitePauliControlPrefix.readEquiv N).injective
    exact Prod.ext h0 ho

theorem eq_join_iff (N : ℕ) (x : Reg (N+1)) (b : Bool) (d : Reg N) :
    x=join N b d ↔ oldRead N x=d ∧ x 0=b := by
  rw [physical_eq_iff,join_zero,oldRead_join,and_comm]

/-- Semantic control on the actual prefix reader, never an emitted gate. -/
noncomputable def controlLift (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ :=
  relabelGate (FinitePauliControlPrefix.readEquiv N).symm (controlOracle U)

noncomputable def gateReference {N : ℕ} (g : Instruction N) :
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ :=
  controlLift N (reflectionGateMatrix (interpret g))

theorem controlLift_read (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    relabelGate (FinitePauliControlPrefix.readEquiv N) (controlLift N U)=controlOracle U := by
  exact relabelGate_relabelGate (FinitePauliControlPrefix.readEquiv N).symm _

/-- Complete physical entry, including the outer-label delta and every old
off-diagonal entry. No unitary premise is needed for this coordinate fact. -/
theorem controlLift_entry (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (x y : Reg (N+1)) :
    controlLift N U x y=
      if x 0=y 0 then (if y 0 then U (oldRead N x) (oldRead N y)
        else (1 : Matrix (Reg N) (Reg N) ℂ) (oldRead N x) (oldRead N y)) else 0 := by
  change controlOracle U (x 0,oldRead N x) (y 0,oldRead N y)=_
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select]

theorem controlLift_entry_false (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (x y : Reg (N+1)) (hy : y 0=false) :
    controlLift N U x y=(1 : Matrix (Reg (N+1)) (Reg (N+1)) ℂ) x y := by
  rw [controlLift_entry]
  by_cases ho : x 0=y 0
  · rw [if_pos ho,hy]
    simp only [Bool.false_eq_true,if_false]
    have he : oldRead N x=oldRead N y ↔ x=y := by
      constructor
      · intro h
        exact (physical_eq_iff N x y).mpr ⟨ho,h⟩
      · rintro rfl
        rfl
    simp only [Matrix.one_apply,he]
  · rw [if_neg ho]
    have hxy : x≠y := fun h => ho (congrFun h 0)
    exact (Matrix.one_apply_ne hxy).symm

theorem controlLift_entry_true (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (x y : Reg (N+1)) (hy : y 0=true) :
    controlLift N U x y=if x 0=y 0 then U (oldRead N x) (oldRead N y) else 0 := by
  rw [controlLift_entry,hy]
  simp only [if_true]

theorem gateReference_entry {N : ℕ} (g : Instruction N) (x y : Reg (N+1)) :
    gateReference g x y=
      if x 0=y 0 then (if y 0 then
        reflectionGateMatrix (interpret g) (oldRead N x) (oldRead N y)
        else (1 : Matrix (Reg N) (Reg N) ℂ) (oldRead N x) (oldRead N y)) else 0 :=
  controlLift_entry N _ x y

theorem controlLift_unitary (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ) :
    controlLift N U ∈ Matrix.unitaryGroup (Reg (N+1)) ℂ :=
  (relabelGate_mem_unitaryGroup (FinitePauliControlPrefix.readEquiv N).symm _).2
    (controlOracle_unitary hU)

theorem gateReference_unitary {N : ℕ} (g : Instruction N)
    (hg : reflectionGateLegal (interpret g)) :
    gateReference g ∈ Matrix.unitaryGroup (Reg (N+1)) ℂ :=
  controlLift_unitary N _ (reflectionGateMatrix_mem_unitary hg)

theorem controlLift_mul (N : ℕ) (U V : Matrix (Reg N) (Reg N) ℂ) :
    controlLift N (U*V)=controlLift N U*controlLift N V := by
  unfold controlLift
  rw [← controlOracle_mul,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]

theorem controlLift_one (N : ℕ) : controlLift N (1 : Matrix (Reg N) (Reg N) ℂ)=1 := by
  simp only [controlLift,controlOracle_one,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

private theorem relabel_adjoint {I J : Type*} (e : I ≃ J) (U : Matrix I I ℂ) :
    (relabelGate e U)ᴴ=relabelGate e Uᴴ := by
  ext x y
  rfl

theorem controlLift_adjoint (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    (controlLift N U)ᴴ=controlLift N Uᴴ := by
  simp only [controlLift,relabel_adjoint,controlOracle_adjoint]

theorem gateReference_adjoint {N : ℕ} (g : Instruction N)
    (hg : reflectionGateLegal (interpret g)) :
    gateReference (instructionAdjoint g)=(gateReference g)ᴴ := by
  change controlLift N (reflectionGateMatrix (interpret (instructionAdjoint g)))=
    (controlLift N (reflectionGateMatrix (interpret g)))ᴴ
  rw [interpret_adjoint,reflectionGateAdjoint_matrix _ hg,controlLift_adjoint]

private theorem ket_column {H : Type*} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (x y : H) : ApplyGate U (Qatlib.Foundations.PureStateMath.Ket y) x=U x y := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem controlLift_ket_false (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (y : Reg (N+1)) (hy : y 0=false) : ApplyGate (controlLift N U) (Qatlib.Foundations.PureStateMath.Ket y)=Qatlib.Foundations.PureStateMath.Ket y := by
  funext x
  rw [ket_column,controlLift_entry_false N U x y hy]
  simp [Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply]

theorem controlLift_ket_true (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (y : Reg (N+1)) (hy : y 0=true) :
    ApplyGate (controlLift N U) (Qatlib.Foundations.PureStateMath.Ket y)=
      ∑ d : Reg N,U d (oldRead N y) • Qatlib.Foundations.PureStateMath.Ket (join N true d) := by
  funext x
  rw [ket_column,controlLift_entry_true N U x y hy]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [eq_join_iff]
  by_cases hx : x 0=true
  · simp [hy,hx,mul_ite]
  · simp [hy,hx]

/-- Joint coherent outer/old action in the exact physical reader. -/
theorem controlLift_run_joint (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg N)) :
    ApplyGate (controlLift N U)
        (relabelState (FinitePauliControlPrefix.readEquiv N).symm ψ)=
      relabelState (FinitePauliControlPrefix.readEquiv N).symm (ApplyGate (controlOracle U) ψ) := by
  rw [controlLift,applyGate_relabelGate]

/-- Actual single-wire transport through successor addresses, with all
spectators retained. This coordinate lemma does not require U unitary. -/
theorem wireGate_succ_entry {N : ℕ} (t : Fin N) (U : Matrix Bool Bool ℂ)
    (x y : Reg (N+1)) :
    wireGate (N+1) t.succ U x y=
      if x 0=y 0 then wireGate N t U (oldRead N x) (oldRead N y) else 0 := by
  have hs : (∀ k : Fin (N+1),k≠t.succ → x k=y k) ↔
      x 0=y 0 ∧ ∀ i : Fin N,i≠t → x i.succ=y i.succ := by
    constructor
    · intro h
      refine ⟨h 0 (Ne.symm (Fin.succ_ne_zero t)),?_⟩
      intro i hi
      exact h i.succ (fun he => hi (Fin.succ_injective N he))
    · rintro ⟨h0,ho⟩ k
      refine Fin.cases ?_ (fun i => ?_) k
      · intro _
        exact h0
      · intro hi
        exact ho i (fun he => hi (congrArg Fin.succ he))
  rw [wireGate_apply,wireGate_apply,ite_cond_congr (propext hs)]
  by_cases h0 : x 0=y 0 <;>
    by_cases ho : ∀ i : Fin N,i≠t → x i.succ=y i.succ <;>
      simp [oldRead,h0,ho]

/-- Same actual physical controlled matrix as Rotation, now in the canonical
outer/old reader. The proof consumes its full entry law, not a caller action. -/
theorem rotation_controlledMatrix_eq_controlLift {N : ℕ} (t : Fin N)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    FiniteKnownControlRotation.controlledMatrix (0 : Fin (N+1)) t.succ U=
      controlLift N (wireGate N t U) := by
  ext x y
  rw [FiniteKnownControlRotation.controlledMatrix_entry 0 t.succ
    (Ne.symm (Fin.succ_ne_zero t)) U hU]
  cases hy : y 0
  · simp only [Bool.false_eq_true,if_false]
    exact (controlLift_entry_false N _ x y hy).symm
  · simp only [if_true]
    rw [controlLift_entry_true N _ x y hy]
    exact wireGate_succ_entry t U x y

theorem pair_target_eq {N : ℕ} (t : Fin N) (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    FiniteKnownControlRotation.controlledMatrix (0 : Fin (N+1)) t.succ U=
      controlLift N (wireGate N t U) :=
  rotation_controlledMatrix_eq_controlLift t U hU

private theorem wireGate_diagonal {N : ℕ} (t : Fin N) (d : Bool → ℂ) :
    wireGate N t (Matrix.diagonal d)=Matrix.diagonal (fun x : Reg N => d (x t)) := by
  ext x y
  rw [wireGate_apply]
  by_cases hxy : x=y
  · subst y
    simp
  · by_cases hs : ∀ k : Fin N,k≠t → x k=y k
    · have ht : x t≠y t := by
        intro he
        apply hxy
        funext i
        by_cases hi : i=t
        · subst i
          exact he
        · exact hs i hi
      simp [hxy,ht]
    · simp [hxy,hs]

theorem controlLift_diagonal (N : ℕ) (d : Reg N → ℂ) :
    controlLift N (Matrix.diagonal d)=
      Matrix.diagonal (fun x : Reg (N+1) => if x 0 then d (oldRead N x) else 1) := by
  ext x y
  rw [controlLift_entry]
  by_cases hxy : x=y
  · subst y
    cases hx : x 0 <;> simp [hx]
  · by_cases h0 : x 0=y 0
    · have ho : oldRead N x≠oldRead N y := fun h => hxy ((physical_eq_iff N x y).mpr ⟨h0,h⟩)
      simp [hxy,h0,ho]
    · simp [hxy,h0]

/-- The exact phase reference from the actual clean-AND word is the same
canonical controlled old-wire T/T-adjoint; no extra phase is suppressed. -/
theorem phaseReference_eq_controlLift {N : ℕ} (t : Fin N) (adjoint : Bool) :
    FiniteKnownControlWord.phaseReference t adjoint=
      controlLift N (wireGate N t (if adjoint then tGateAdj else tGate)) := by
  have hp : (if adjoint then tGateAdj else tGate)=
      Matrix.diagonal (fun b => FiniteKnownControlConstants.phaseOn adjoint b) := by
    cases adjoint <;> rfl
  rw [hp,wireGate_diagonal,controlLift_diagonal,FiniteKnownControlWord.phaseReference]
  congr 1
  funext x
  cases hx : x 0 <;> simp [oldRead,FiniteKnownControlConstants.phaseOn]

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlReference
