import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordDenotationModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWord
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Exact interpretation of the elementary native source vocabulary. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix

@[simp] theorem denote_append (n : ℕ) (xs ys : List Opcode) :
    denote n (xs ++ ys) = denote n xs ++ denote n ys := List.map_append

@[simp] theorem denote_reverse (n : ℕ) (xs : List Opcode) :
    denote n xs.reverse = (denote n xs).reverse := List.map_reverse

private theorem wire_bound {n : ℕ} (w : Fin ((2+n)+((2+n)-1))) :
    w.val < 2*n+3 := by have := w.isLt; omega

@[simp] theorem denote_h (n : ℕ) (w : Fin ((2+n)+((2+n)-1))) :
    denoteOpcode n (.h w.val) = .gate (reflectionGateMatrix (.inl (w,Hadamard))) := by
  change (if h : w.val<2*n+3 then _ else _) = _
  rw [dif_pos (wire_bound w)]
  rfl

@[simp] theorem denote_x (n : ℕ) (w : Fin ((2+n)+((2+n)-1))) :
    denoteOpcode n (.x w.val) = .gate (reflectionGateMatrix (.inl (w,PauliX))) := by
  change (if h : w.val<2*n+3 then _ else _) = _
  rw [dif_pos (wire_bound w)]
  rfl

@[simp] theorem denote_t (n : ℕ) (w : Fin ((2+n)+((2+n)-1))) :
    denoteOpcode n (.t w.val) = .gate (reflectionGateMatrix (.inl (w,tGate))) := by
  change (if h : w.val<2*n+3 then _ else _) = _
  rw [dif_pos (wire_bound w)]
  rfl

@[simp] theorem denote_tdg (n : ℕ) (w : Fin ((2+n)+((2+n)-1))) :
    denoteOpcode n (.tdg w.val) = .gate (reflectionGateMatrix (.inl (w,tGateAdj))) := by
  change (if h : w.val<2*n+3 then _ else _) = _
  rw [dif_pos (wire_bound w)]
  rfl

@[simp] theorem denote_rzPi (n : ℕ) (w : Fin ((2+n)+((2+n)-1))) :
    denoteOpcode n (.rzPi w.val) = .gate (reflectionGateMatrix (.inl (w,Rz Real.pi))) := by
  change (if h : w.val<2*n+3 then _ else _) = _
  rw [dif_pos (wire_bound w)]
  rfl

@[simp] theorem denote_cx (n : ℕ) (c target : Fin ((2+n)+((2+n)-1)))
    (hct : c ≠ target) :
    denoteOpcode n (.cx c.val target.val) =
      .gate (reflectionGateMatrix (.inr (c,target))) := by
  have h : c.val<2*n+3 ∧ target.val<2*n+3 ∧ c.val≠target.val :=
    ⟨wire_bound c,wire_bound target,fun he => hct (Fin.ext he)⟩
  change (if h : c.val<2*n+3 ∧ target.val<2*n+3 ∧ c.val≠target.val then _ else _) = _
  rw [dif_pos h]
  rfl

@[simp] theorem denote_pauli (n : ℕ) (j : Fin 2) (w : Fin n) (axis : Fin 4) :
    denoteOpcode n (.pauli j (2+w.val) axis) =
      .gate (localPhysicalLift n (localSelectMatrix (.pauli j w axis))) := by
  have h : 2≤2+w.val ∧ 2+w.val<2+n := by have := w.isLt; omega
  simp only [denoteOpcode,dif_pos h]
  congr 3
  congr 1
  apply Fin.ext
  simp

theorem toffoli_denote (n : ℕ) (a b target : Fin ((2+n)+((2+n)-1)))
    (hab : a≠b) (hat : a≠target) (hbt : b≠target) :
    denote n (toffoli a.val b.val target.val) =
      (toffoliLocalSteps a b target).map (fun g => .gate (reflectionGateMatrix g)) := by
  simp only [toffoli,toffoliLocalSteps,denote,List.map_cons,List.map_nil,
    denote_h,denote_t,denote_tdg,denote_cx n b target hbt,
    denote_cx n a target hat,denote_cx n a b hab]

private theorem rz_adjoint (θ : ℝ) : (Rz θ)ᴴ = Rz (-θ) := by
  rw [Rz,Matrix.diagonal_conjTranspose,Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp ((θ:ℂ)*Complex.I)) =
      Complex.exp ((-θ:ℝ)*Complex.I)
    rw [RCLike.star_def,← Complex.exp_conj]
    simp

private theorem rz_pi_self : (Rz Real.pi)ᴴ = Rz Real.pi := by
  have h : Rz Real.pi = PauliZ := by
    ext a b
    simp only [Rz,PauliZ,Matrix.diagonal_apply,Complex.exp_pi_mul_I]
  rw [h]
  ext a b
  cases a <;> cases b <;> simp [PauliZ,Matrix.conjTranspose_apply]

private theorem pauli_table_star (p : Fin 4) (a b : Bool) :
    star (gaussianRatComplex (rationalPauliTable p b a)) =
      gaussianRatComplex (rationalPauliTable p a b) := by
  fin_cases p <;> cases a <;> cases b <;>
    norm_num [rationalPauliTable,gaussianRatComplex,Fin.ext_iff]

private theorem select_pauli_self (n : ℕ) (j : Fin 2) (w : Fin n) (p : Fin 4) :
    (localSelectMatrix (.pauli j w p))ᴴ = localSelectMatrix (.pauli j w p) := by
  ext ⟨l,x⟩ ⟨k,y⟩
  have hs : (∀i : Fin n,i≠w→y i=x i) ↔ (∀i : Fin n,i≠w→x i=y i) :=
    ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  simp only [Matrix.conjTranspose_apply,localSelectMatrix]
  by_cases hxy : ∀i : Fin n,i≠w→x i=y i
  · simp only [if_pos hxy,if_pos (hs.mpr hxy)]
    by_cases hl : l=k
    · subst k
      simp only [rationalControlledPauliTable,↓reduceIte]
      by_cases hc : l=explicitThreeLabelCode (some j)
      · simp only [if_pos hc]
        exact pauli_table_star p (x w) (y w)
      · simp only [if_neg hc]
        by_cases hbit : x w=y w
        · simp [hbit,gaussianRatComplex]
        · simp [hbit,Ne.symm hbit,gaussianRatComplex]
    · simp [rationalControlledPauliTable,hl,Ne.symm hl,gaussianRatComplex]
  · simp [hxy,not_congr hs]

private theorem mark_self (n : ℕ) :
    (localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0))
      (1 : Matrix (Reg n) (Reg n) ℂ)))ᴴ =
    localPhysicalLift n (TensorGate
      (gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0)) 1) := by
  rw [← localPhysicalLift_adjoint]
  congr 1
  simp only [TensorGate,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply,gaussianSmallMatrix]
  by_cases h : x=y
  · subst y
    by_cases hx : x=explicitThreeLabelCode none <;>
      simp [rationalSelectPhaseTable,rationalRealSignPhase,rationalImagSignPhase,
        gaussianRatComplex,hx]
  · simp [rationalSelectPhaseTable,h,Ne.symm h,gaussianRatComplex]

/-- The native adjoint flag and list reversal are actual matrix adjoints. -/
theorem denote_adjoint (n : ℕ) (ops : List Opcode) :
    denote n (adjoint ops) = adjointCircuit (denote n ops) := by
  have hstep : ∀op,denoteOpcode n op.adjoint =
      match denoteOpcode n op with
      | .gate U => .gate Uᴴ
      | .forward => .backward
      | .backward => .forward := by
    intro op
    cases op with
    | h w =>
      simp only [Opcode.adjoint,denoteOpcode]
      change (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix (.inl (physicalWire n w h,Hadamard))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) =
        (match (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (.inl (physicalWire n w h,Hadamard))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) with
          | .gate U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate Uᴴ
          | .forward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward
          | .backward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.forward)
      by_cases hw : w<2*n+3
      · simp only [dif_pos hw,reflectionGateMatrix,wireGate_conjTranspose,
          hadamard_conjTranspose]
      · simp only [dif_neg hw,Matrix.conjTranspose_one]
    | x w =>
      have hx : PauliXᴴ=PauliX :=
        permMatrix_conjTranspose (fun b : Bool => by cases b <;> rfl)
      simp only [Opcode.adjoint,denoteOpcode]
      change (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix (.inl (physicalWire n w h,PauliX))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) =
        (match (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (.inl (physicalWire n w h,PauliX))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) with
          | .gate U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate Uᴴ
          | .forward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward
          | .backward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.forward)
      by_cases hw : w<2*n+3
      · simp only [dif_pos hw,reflectionGateMatrix,wireGate_conjTranspose,hx]
      · simp only [dif_neg hw,Matrix.conjTranspose_one]
    | t w =>
      simp only [Opcode.adjoint,denoteOpcode]
      change (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix (.inl (physicalWire n w h,tGateAdj))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) =
        (match (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (.inl (physicalWire n w h,tGate))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) with
          | .gate U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate Uᴴ
          | .forward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward
          | .backward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.forward)
      by_cases hw : w<2*n+3
      · simp only [dif_pos hw,reflectionGateMatrix,wireGate_conjTranspose,
          tGate,tGateAdj,rz_adjoint]
      · simp only [dif_neg hw,Matrix.conjTranspose_one]
    | tdg w =>
      simp only [Opcode.adjoint,denoteOpcode]
      change (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix (.inl (physicalWire n w h,tGate))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) =
        (match (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (.inl (physicalWire n w h,tGateAdj))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) with
          | .gate U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate Uᴴ
          | .forward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward
          | .backward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.forward)
      by_cases hw : w<2*n+3
      · simp only [dif_pos hw,reflectionGateMatrix,wireGate_conjTranspose,
          tGate,tGateAdj,rz_adjoint,neg_neg]
      · simp only [dif_neg hw,Matrix.conjTranspose_one]
    | rzPi w =>
      simp only [Opcode.adjoint,denoteOpcode]
      change (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix (.inl (physicalWire n w h,Rz Real.pi))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) =
        (match (if h:w<2*n+3 then Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (.inl (physicalWire n w h,Rz Real.pi))) else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1) with
          | .gate U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate Uᴴ
          | .forward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward
          | .backward => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.forward)
      by_cases hw : w<2*n+3
      · simp only [dif_pos hw,reflectionGateMatrix,wireGate_conjTranspose,rz_pi_self]
      · simp only [dif_neg hw,Matrix.conjTranspose_one]
    | cx c target =>
      simp only [Opcode.adjoint,denoteOpcode]
      split
      · rename_i h
        have hct : physicalWire n c h.1 ≠ physicalWire n target h.2.1 :=
          fun he => h.2.2 (congrArg Fin.val he)
        exact congrArg Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateAdjoint_matrix (.inr
            (physicalWire n c h.1,physicalWire n target h.2.1)) hct)
      · simp
    | rotation j c s d inv => cases inv <;> simp [Opcode.adjoint,denoteOpcode]
    | pauli j w axis =>
      simp only [Opcode.adjoint,denoteOpcode]
      split
      · change Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate _ = Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate _
        rw [← localPhysicalLift_adjoint,select_pauli_self]
      · simp
    | phase a b c inv => cases inv <;> simp [Opcode.adjoint,denoteOpcode]
    | mark => simp [Opcode.adjoint,denoteOpcode,mark_self]
    | forward => rfl
    | backward => rfl
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change denote n (ops.reverse.map Opcode.adjoint)=adjointCircuit (denote n ops) at ih
    simp only [adjoint,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    change denote n ((ops.reverse.map Opcode.adjoint) ++ [op.adjoint]) =
      adjointCircuit (denote n ops) ++ [adjointInstruction (denoteOpcode n op)]
    rw [denote_append,ih]
    congr 1
    change [denoteOpcode n op.adjoint] = [adjointInstruction (denoteOpcode n op)]
    rw [hstep]
    cases denoteOpcode n op <;> rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
