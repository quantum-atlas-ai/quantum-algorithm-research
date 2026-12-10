import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeMatrixFrameCertificate
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCanonicalNative

/-! Actual signed two-level Gray steps carry the moving basis vector with
positive phase. Their complete unitary product conjugates the middle block;
other computational basis vectors need not remain fixed during transport. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def signedFrameJ : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]

theorem signedFrameJ_unitary : signedFrameJ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedFrameJ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]

def signedFrameStep {D : ℕ} (p r : Fin D) : MatrixFrame D := ⟨p,r,signedFrameJ⟩

theorem signedFrameStep_legal {D : ℕ} (p r : Fin D) (hpr : p ≠ r) :
    MatrixFrameLegal (signedFrameStep p r) := ⟨hpr,signedFrameJ_unitary⟩

private theorem signedFrame_ket_entry {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (p u : Fin D) :
    (A *ᵥ Qatlib.Foundations.PureStateMath.Ket p) u=A u p := by
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- The sine sign in the physical low/high basis is chosen precisely so
the ordered current/after block is J, hence the transported phase is +1. -/
theorem signedFrameStep_moves {D : ℕ} (p r : Fin D) (hpr : p ≠ r) :
    matrixFrameMatrix (signedFrameStep p r) *ᵥ Qatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket r := by
  funext u
  rw [signedFrame_ket_entry,matrixFrameMatrix_entry]
  by_cases hup : u=p
  · subst u
    simp [signedFrameStep,signedFrameJ,Qatlib.Foundations.PureStateMath.Ket,hpr]
  · by_cases hur : u=r
    · subst u
      simp [signedFrameStep,signedFrameJ,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hpr]
    · simp [signedFrameStep,signedFrameJ,Qatlib.Foundations.PureStateMath.Ket,hup,hur]

theorem signedFrameStep_fixes {D : ℕ} (p r q : Fin D)
    (hqp : q ≠ p) (hqr : q ≠ r) :
    matrixFrameMatrix (signedFrameStep p r) *ᵥ Qatlib.Foundations.PureStateMath.Ket q=Qatlib.Foundations.PureStateMath.Ket q := by
  funext u
  rw [signedFrame_ket_entry,matrixFrameMatrix_entry]
  by_cases hup : u=p
  · subst u
    simp [signedFrameStep,signedFrameJ,Qatlib.Foundations.PureStateMath.Ket,hqp,hqr,Ne.symm hqp]
  · by_cases hur : u=r
    · subst u
      simp [signedFrameStep,signedFrameJ,Qatlib.Foundations.PureStateMath.Ket,hqp,hqr,Ne.symm hqr]
    · simp [signedFrameStep,Qatlib.Foundations.PureStateMath.Ket,hup,hur]

def signedTransportEnd {D : ℕ} (p : Fin D) : List (Fin D) → Fin D
  | [] => p
  | r::rs => signedTransportEnd r rs

def signedTransportFrames {D : ℕ} (p : Fin D) : List (Fin D) → List (MatrixFrame D)
  | [] => []
  | r::rs => signedFrameStep p r::signedTransportFrames r rs

def signedTransportLegal {D : ℕ} (p : Fin D) : List (Fin D) → Prop
  | [] => True
  | r::rs => p ≠ r ∧ signedTransportLegal r rs

theorem signedTransportEnd_mem {D : ℕ} (p : Fin D) (rs : List (Fin D)) :
    signedTransportEnd p rs ∈ p::rs := by
  induction rs generalizing p with
  | nil => exact List.mem_cons_self
  | cons r rs ih => exact List.mem_cons_of_mem p (ih r)

theorem signedTransportFrames_legal {D : ℕ} (p : Fin D) (rs : List (Fin D))
    (h : signedTransportLegal p rs) :
    ∀ f ∈ signedTransportFrames p rs, MatrixFrameLegal f := by
  induction rs generalizing p with
  | nil => simp only [signedTransportFrames,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons r rs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst f
      exact signedFrameStep_legal p r h.1
    · exact ih r h.2 f hf

theorem signedTransport_unitary {D : ℕ} (p : Fin D) (rs : List (Fin D))
    (h : signedTransportLegal p rs) :
    matrixFrameProduct (signedTransportFrames p rs) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  matrixFrameProduct_unitary _ (signedTransportFrames_legal p rs h)

theorem signedTransport_moves {D : ℕ} (p : Fin D) (rs : List (Fin D))
    (h : signedTransportLegal p rs) :
    matrixFrameProduct (signedTransportFrames p rs) *ᵥ Qatlib.Foundations.PureStateMath.Ket p=
      Qatlib.Foundations.PureStateMath.Ket (signedTransportEnd p rs) := by
  induction rs generalizing p with
  | nil => simp [signedTransportFrames,signedTransportEnd,matrixFrameProduct,twoLevelProgram]
  | cons r rs ih =>
    rw [signedTransportFrames,matrixFrameProduct_cons,← Matrix.mulVec_mulVec,
      signedFrameStep_moves p r h.1]
    exact ih r h.2

theorem signedTransport_fixes {D : ℕ} (p q : Fin D) (rs : List (Fin D))
    (hq : q ∉ p::rs) :
    matrixFrameProduct (signedTransportFrames p rs) *ᵥ Qatlib.Foundations.PureStateMath.Ket q=Qatlib.Foundations.PureStateMath.Ket q := by
  induction rs generalizing p with
  | nil => simp [signedTransportFrames,matrixFrameProduct,twoLevelProgram]
  | cons r rs ih =>
    have hqp : q ≠ p := fun he => hq (List.mem_cons.mpr (Or.inl he))
    have hqr : q ≠ r := fun he => hq (List.mem_cons_of_mem p (List.mem_cons.mpr (Or.inl he)))
    rw [signedTransportFrames,matrixFrameProduct_cons,← Matrix.mulVec_mulVec,
      signedFrameStep_fixes p r q hqp hqr]
    exact ih r (fun hh => hq (List.mem_cons_of_mem p hh))

/-- The identity on the entire orthogonal complement is restored by the
actual full conjugation; it is never assumed fixed along intermediate steps. -/
theorem signedTransport_frame_conjugation {D : ℕ} (p q : Fin D) (rs : List (Fin D))
    (h : signedTransportLegal p rs) (hq : q ∉ p::rs)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (matrixFrameProduct (signedTransportFrames p rs))ᴴ*
      matrixFrameMatrix ⟨signedTransportEnd p rs,q,A⟩*
      matrixFrameProduct (signedTransportFrames p rs)=matrixFrameMatrix ⟨p,q,A⟩ := by
  have hpq : p ≠ q := fun he => hq (List.mem_cons.mpr (Or.inl he.symm))
  have heq : signedTransportEnd p rs ≠ q := by
    intro he
    apply hq
    rw [← he]
    exact signedTransportEnd_mem p rs
  ext u v
  have hh := known_two_level_unitary_conjugate
    (matrixFrameProduct (signedTransportFrames p rs)) (signedTransport_unitary p rs h)
    p q (signedTransportEnd p rs) q hpq heq (signedTransport_moves p rs h)
    (signedTransport_fixes p q rs hq) (relabelGate boolEquivFin2.symm A) (Qatlib.Foundations.PureStateMath.Ket v)
  simpa only [Matrix.mulVec_mulVec,signedFrame_ket_entry,matrixFrameMatrix,
    matrixFrameInstruction,Matrix.mul_assoc] using congrFun hh u

#print axioms signedFrameJ
#print axioms signedFrameJ_unitary
#print axioms signedFrameStep
#print axioms signedFrameStep_legal
#print axioms signedFrameStep_moves
#print axioms signedFrameStep_fixes
#print axioms signedTransportEnd
#print axioms signedTransportFrames
#print axioms signedTransportLegal
#print axioms signedTransportEnd_mem
#print axioms signedTransportFrames_legal
#print axioms signedTransport_unitary
#print axioms signedTransport_moves
#print axioms signedTransport_fixes
#print axioms signedTransport_frame_conjugation
end TrotterLongRangeResearch
