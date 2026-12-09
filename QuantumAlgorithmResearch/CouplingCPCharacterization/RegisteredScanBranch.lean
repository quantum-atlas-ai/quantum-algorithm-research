import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrefix
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanAmplitude
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTransfer
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A genuine preparation step of the scan's ideal product. The input target
and the destination prefix bit are zero; every leaf bank is otherwise allowed.
The zero-parent case is included, without deleting its zero-amplitude branch.
This local identity is not yet the complete normalized preparation column. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanBranch
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

def childBank (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) (q : Bool) : Reg (bankWidth c p) :=
  Function.update x (prefixSlot c p i) q

noncomputable def stepIdeal (c p : ℕ) (i : Fin p) :
    Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ :=
  RegisteredScanTransfer.actionMatrix c p i*RegisteredScanIdeal.rotation c p i.castSucc

theorem action_clean (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (hx : x (prefixSlot c p i)=false) (q : Bool) :
    RegisteredScanTransfer.action c p i (q,x)=(false,childBank c p i x q) := by
  simp [RegisteredScanTransfer.action,childBank,hx]

/-- The next saved prefix receives a complete positive square-root split.
T is a positive comparison total, not a supplied output correctness oracle. -/
theorem step_branch (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (hx : x (prefixSlot c p i)=false) (T : ℕ) (hT : 0<T) :
    stepIdeal c p i *ᵥ
      ((Real.sqrt ((parentMass c p i.castSucc x : ℝ)/(T : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,x))=
      (Real.sqrt ((parentMass c p i.succ (childBank c p i x false) : ℝ)/(T : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i x false)+
      (Real.sqrt ((parentMass c p i.succ (childBank c p i x true) : ℝ)/(T : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i x true) := by
  simp only [stepIdeal,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,RegisteredScanIdeal.rotation_ket,
    smul_add,Matrix.mulVec_add,smul_smul,RegisteredScanTransfer.actionMatrix_ket,
    action_clean c p i x hx false,action_clean c p i x hx true]
  rw [RegisteredScanAmplitude.rotation_mass_split c p i.castSucc x T false hT,
    RegisteredScanAmplitude.rotation_mass_split c p i.castSucc x T true hT]
  simp only [childBank,RegisteredScanPrefix.parent_next,Bool.false_eq_true,if_false,if_true]

/-- At the root the incoming mass factor is exactly one. Thus this is an
actual normalized first preparation split, rather than a conditional ratio. -/
theorem root_step (c p : ℕ) (i : Fin p) (hi : i.val=0)
    (x : Reg (bankWidth c p)) (hx : x (prefixSlot c p i)=false)
    (hT : 0<leafTotal c p x) :
    stepIdeal c p i *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=
      (Real.sqrt ((parentMass c p i.succ (childBank c p i x false) : ℝ)/(leafTotal c p x : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i x false)+
      (Real.sqrt ((parentMass c p i.succ (childBank c p i x true) : ℝ)/(leafTotal c p x : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i x true) := by
  have his : i.castSucc=(0 : Fin (p+1)) := Fin.ext hi
  have hp : parentMass c p i.castSucc x=leafTotal c p x := by
    rw [his]
    simp [parentMass,parentTerm,prefixHit,leafTotal]
  have ht : (leafTotal c p x : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hT)
  simpa only [hp,div_self ht,Real.sqrt_one,Complex.ofReal_one,one_smul] using
    step_branch c p i x hx (leafTotal c p x) hT

/-- Coherent finite families preserve their coefficients. No normalization or
orthogonality hypothesis is needed for this linear step identity. -/
theorem step_family {U : Type} [Fintype U] (c p : ℕ) (i : Fin p)
    (x : U → Reg (bankWidth c p)) (hx : ∀ u, x u (prefixSlot c p i)=false)
    (a : U → ℂ) (T : ℕ) (hT : 0<T) :
    stepIdeal c p i *ᵥ
      (∑ u, a u • ((Real.sqrt ((parentMass c p i.castSucc (x u) : ℝ)/(T : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,x u)))=
      ∑ u, a u •
        ((Real.sqrt ((parentMass c p i.succ (childBank c p i (x u) false) : ℝ)/(T : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i (x u) false)+
        (Real.sqrt ((parentMass c p i.succ (childBank c p i (x u) true) : ℝ)/(T : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (false,childBank c p i (x u) true)) := by
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mulVec_smul,step_branch c p i (x u) (hx u) T hT]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanBranch
