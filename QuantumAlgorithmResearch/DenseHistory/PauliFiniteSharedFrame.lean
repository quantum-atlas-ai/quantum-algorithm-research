import QuantumAlgorithmResearch.DenseHistory.PauliFiniteZeroFrame
import QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite relocation from m old auxiliary bits, n original data bits and
w appended OAA bits to P shared work bits followed by the same n data bits.
P is at least m+w. Old auxiliaries keep their indices, data move to P+j,
and appended OAA bits move to m+k. This is a computable injection used to
rename every actual tag, not an executed free permutation operation.

The complete context point/frame transport is proved. The renamed actual
word has a strong rectangular context law and the same charged length. Its
full-output approximation can be transported without resetting a workspace.
The two actual rational-input words below may have different packets,
precisions and layouts. Their common work width is the actual finite max.
Their errors compose by the later physical unitary propagating all earlier
leakage, while only the ideal comparison trajectory stays in the clean frame.

No variable-time clock, q-bit signal or primitive double-clock word is built.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteSharedFrame

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding PauliFiniteZeroFrame
open scoped Classical BigOperators Matrix.Norms.L2Operator

def address (m n P i : ℕ) : ℕ :=
  if i < m then i else if i < m+n then P+(i-m) else i-n

theorem address_bound (m n w P : ℕ) (hP : m+w ≤ P) (i : Fin (m+n+w)) :
    address m n P i.val < P+n := by
  have hi:=i.isLt
  unfold address
  split_ifs <;> omega

/-- Explicit finite addresses, preserving the entire original data register. -/
def placement (m n w P : ℕ) (hP : m+w ≤ P) : Fin (m+n+w) ↪ Fin (P+n) where
  toFun i := ⟨address m n P i.val,address_bound m n w P hP i⟩
  inj' := by
    intro i j h
    have hi:=i.isLt
    have hj:=j.isLt
    have hv:=congrArg Fin.val h
    change address m n P i.val=address m n P j.val at hv
    by_cases hi0 : i.val < m <;> by_cases hi1 : i.val < m+n <;>
      by_cases hj0 : j.val < m <;> by_cases hj1 : j.val < m+n <;>
      simp [address,hi0,hi1,hj0,hj1] at hv <;>
      apply Fin.ext <;> omega

@[simp] theorem placement_val (m n w P : ℕ) (hP : m+w ≤ P) (i : Fin (m+n+w)) :
    (placement m n w P hP i).val=address m n P i.val := rfl

theorem placement_aux (m n w P : ℕ) (hP : m+w ≤ P) (i : Fin m) :
    (placement m n w P hP (Fin.castAdd w (Fin.castAdd n i))).val=i.val := by
  change address m n P i.val=i.val
  exact if_pos i.isLt

theorem placement_data (m n w P : ℕ) (hP : m+w ≤ P) (i : Fin n) :
    placement m n w P hP (dataEmbedding m n w i)=dataEmbedding P n 0 i := by
  apply Fin.ext
  change address m n P (m+i.val)=P+i.val
  have hi:=i.isLt
  unfold address
  split_ifs <;> omega

theorem placement_oaa (m n w P : ℕ) (hP : m+w ≤ P) (i : Fin w) :
    (placement m n w P hP (Fin.natAdd (m+n) i)).val=m+i.val := by
  change address m n P (m+n+i.val)=m+i.val
  have hi:=i.isLt
  unfold address
  split_ifs <;> omega

theorem point_read (m n w P : ℕ) (hP : m+w ≤ P) (d : Reg n) (i : Fin (m+n+w)) :
    zeroPoint P n 0 d (placement m n w P hP i)=zeroPoint m n w d i := by
  by_cases hi0 : i.val < m
  · have hg : (placement m n w P hP i).val < P := by
      rw [placement_val]
      simp only [address,if_pos hi0]
      omega
    rw [zeroPoint_before_range P n 0 d _ hg,zeroPoint_before_range m n w d i hi0]
  · by_cases hi1 : i.val < m+n
    · let j : Fin n := ⟨i.val-m,by omega⟩
      have he : dataEmbedding m n w j=i := by
        apply Fin.ext
        change m+(i.val-m)=i.val
        omega
      rw [← he,placement_data,zeroPoint_data,zeroPoint_data]
    · have hg : (placement m n w P hP i).val < P := by
        have hb:=i.isLt
        rw [placement_val]
        simp only [address,if_neg hi0,if_neg hi1]
        omega
      rw [zeroPoint_before_range P n 0 d _ hg,
        zeroPoint_scratch_range m n w d i (by omega)]

/-- Every shared-data wire lies in the actual injection's image. -/
theorem outside_before (m n w P : ℕ) (hP : m+w ≤ P) (r : Fin (P+n))
    (hr : ¬∃ i : Fin (m+n+w),placement m n w P hP i=r) : r.val < P := by
  by_contra hn
  have hb:=r.isLt
  let j : Fin n := ⟨r.val-P,by omega⟩
  apply hr
  refine ⟨dataEmbedding m n w j,?_⟩
  rw [placement_data]
  apply Fin.ext
  change P+(r.val-P)=r.val
  omega

/-- Complete actual context point, including unused shared work bits. -/
theorem point_transport (m n w P : ℕ) (hP : m+w ≤ P) (d : Reg n) :
    wireContextExtend (placement m n w P hP) (ZeroStr (P+n)) (zeroPoint m n w d)=
      zeroPoint P n 0 d := by
  funext r
  by_cases hr : ∃ i : Fin (m+n+w),placement m n w P hP i=r
  · obtain ⟨i,rfl⟩:=hr
    rw [(wire_context_extend (m+n+w) (P+n) (placement m n w P hP) (ZeroStr (P+n))).1]
    exact (point_read m n w P hP d i).symm
  · rw [(wire_context_extend (m+n+w) (P+n) (placement m n w P hP) (ZeroStr (P+n))).2.1 _ r hr,
      zeroPoint_before_range P n 0 d r (outside_before m n w P hP r hr)]
    rfl

noncomputable def contextFrame (m n w P : ℕ) (hP : m+w ≤ P) :
    Matrix (Reg (P+n)) (Reg (m+n+w)) ℂ :=
  Matrix.of (fun y x => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (placement m n w P hP) (ZeroStr (P+n)) x) y)

theorem contextFrame_mulVec (m n w P : ℕ) (hP : m+w ≤ P) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+n+w))) :
    contextFrame m n w P hP *ᵥ ψ=wireContextEmbed (placement m n w P hP) (ZeroStr (P+n)) ψ := by
  funext y
  simp [contextFrame,Matrix.mulVec,dotProduct,wireContextEmbed,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem contextFrame_norm (m n w P : ℕ) (hP : m+w ≤ P) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+n+w))) :
    ‖toEuclidean_fromVec (contextFrame m n w P hP *ᵥ ψ)‖=‖toEuclidean_fromVec ψ‖ := by
  rw [contextFrame_mulVec]
  exact TaylorPreparationPlacement.context_norm _ _ _

/-- Exact complete rectangular frame transport, not equality of two layouts. -/
theorem frame_transport (m n w P : ℕ) (hP : m+w ≤ P) :
    contextFrame m n w P hP*zeroFrame m n w=zeroFrame P n 0 := by
  ext y d
  simp only [Matrix.mul_apply,zeroFrame,Matrix.of_apply]
  change (∑ x,contextFrame m n w P hP y x*
    (if x=zeroPoint m n w d then (1:ℂ) else 0))=Qatlib.Foundations.PureStateMath.Ket (zeroPoint P n 0 d) y
  rw [sum_fiber_mul_right]
  change Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (placement m n w P hP) (ZeroStr (P+n)) (zeroPoint m n w d)) y=_
  rw [point_transport]

def relocate (m n w P : ℕ) (hP : m+w ≤ P) (word : List (Instruction (m+n+w))) :
    List (Instruction (P+n)) := renameWord (placement m n w P hP) word

noncomputable def matrix {N : ℕ} (word : List (Instruction N)) : Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (word.map interpret)

theorem relocate_resources (m n w P : ℕ) (hP : m+w ≤ P) (word : List (Instruction (m+n+w)))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionLegal ((relocate m n w P hP word).map interpret) ∧
      (relocate m n w P hP word).length=word.length ∧
      QueryCount (reflectionCompile ((relocate m n w P hP word).map interpret))=0 ∧
      GateCount (reflectionCompile ((relocate m n w P hP word).map interpret))=word.length := by
  refine ⟨renameWord_legal _ word hw,renameWord_length _ word,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact renameWord_length _ word

/-- Actual renamed finite word on the entire context subspace. No action
law is supplied: context_program consumes the same word and its legality. -/
theorem relocate_intertwining (m n w P : ℕ) (hP : m+w ≤ P) (word : List (Instruction (m+n+w)))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (relocate m n w P hP word)*contextFrame m n w P hP=
      contextFrame m n w P hP*matrix word := by
  ext y x
  have h:=context_program (placement m n w P hP) (ZeroStr (P+n)) word hw (Qatlib.Foundations.PureStateMath.Ket x)
  rw [run_reflectionCompile,run_reflectionCompile,← contextFrame_mulVec,← contextFrame_mulVec] at h
  simpa [matrix,relocate,ApplyGate,Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun h y

theorem relocated_frame (m n w P : ℕ) (hP : m+w ≤ P) (word : List (Instruction (m+n+w)))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (relocate m n w P hP word)*zeroFrame P n 0=
      contextFrame m n w P hP*(matrix word*zeroFrame m n w) := by
  rw [← frame_transport m n w P hP,← Matrix.mul_assoc,
    relocate_intertwining m n w P hP word hw,
    Matrix.mul_assoc]

/-- Full-output error transport for a proved old word. The actual Pauli
consumer below discharges the local error from its actual producer theorem. -/
theorem relocated_output_error (m n w P : ℕ) (hP : m+w ≤ P)
    (word : List (Instruction (m+n+w))) (hw : reflectionLegal (word.map interpret))
    (U : Matrix (Reg n) (Reg n) ℂ) (ε : ℝ)
    (hlocal : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      ‖toEuclidean_fromVec (matrix word*ᵥ(zeroFrame m n w*ᵥψ)-
        zeroFrame m n w*ᵥ(U*ᵥψ))‖ ≤ ε*‖toEuclidean_fromVec ψ‖)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (matrix (relocate m n w P hP word)*ᵥ(zeroFrame P n 0*ᵥψ)-
      zeroFrame P n 0*ᵥ(U*ᵥψ))‖ ≤ ε*‖toEuclidean_fromVec ψ‖ := by
  have hr : matrix (relocate m n w P hP word)*zeroFrame P n 0-zeroFrame P n 0*U=
      contextFrame m n w P hP*(matrix word*zeroFrame m n w-zeroFrame m n w*U) := by
    rw [relocated_frame m n w P hP word hw,← frame_transport m n w P hP]
    simp only [Matrix.mul_sub,Matrix.mul_assoc]
  have hv:=congrArg (fun M => M*ᵥψ) hr
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hv
  rw [hv,contextFrame_norm]
  exact hlocal ψ

def pauliAux (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) : ℕ :=
  oldAux (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1)

def pauliWork (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) : ℕ :=
  oaaWork (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1)

def pauliLocalWord (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (pauliAux n R hRn T s h J+n+pauliWork n R hRn T s h J)) :=
  TaylorKnownExtraction.pauliInstructions n R hRn T s h J

theorem pauliLocalWord_legal (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((pauliLocalWord n R hRn T s h J).map interpret) :=
  TaylorKnownExtraction.pauli_legal n R hRn T s h J

noncomputable def target (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) : Matrix (Reg n) (Reg n) ℂ :=
  hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T:ℝ)

theorem target_unitary (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) :
    target n R T h J ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  Qatlib.Foundations.PureStateMath.hamiltonianEvolution_unitary
    (PauliFiniteInputEvolution.originalCut_hermitian n R h J) (T:ℝ)

/-- Actual original-cut error in the just-proved local zero coordinates. -/
theorem pauliLocalWord_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (matrix (pauliLocalWord n R hRn T s h J)*ᵥ
        (zeroFrame (pauliAux n R hRn T s h J) n (pauliWork n R hRn T s h J)*ᵥψ)-
      zeroFrame (pauliAux n R hRn T s h J) n (pauliWork n R hRn T s h J)*ᵥ
        (target n R T h J*ᵥψ))‖ ≤ (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ := by
  have hh:=TaylorKnownExtraction.pauli_original_hamiltonian_consumer n R hRn T s h J ψ
  simpa only [pauliLocalWord,pauliAux,pauliWork,matrix,target,
    PauliFiniteInputEvolution.embedState,← PauliFiniteInputEvolution.embeddingFrame_mulVec,
    embeddingFrame_eq_zeroFrame] using hh

/-- The actual finite word is renamed to the chosen common work/data layout. -/
def pauliInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : pauliAux n R hRn T s h J+pauliWork n R hRn T s h J ≤ P) :
    List (Instruction (P+n)) :=
  relocate _ n _ P hP (pauliLocalWord n R hRn T s h J)

theorem pauli_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : pauliAux n R hRn T s h J+pauliWork n R hRn T s h J ≤ P) :
    reflectionLegal ((pauliInstructions n R hRn T s h J P hP).map interpret) ∧
      QueryCount (reflectionCompile ((pauliInstructions n R hRn T s h J P hP).map interpret))=0 ∧
      GateCount (reflectionCompile ((pauliInstructions n R hRn T s h J P hP).map interpret))=
        adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hr:=relocate_resources _ n _ P hP (pauliLocalWord n R hRn T s h J)
    (pauliLocalWord_legal n R hRn T s h J)
  exact ⟨hr.1,hr.2.2.1,hr.2.2.2.trans (TaylorKnownExtraction.pauli_length n R hRn T s h J)⟩

theorem pauli_unitary (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : pauliAux n R hRn T s h J+pauliWork n R hRn T s h J ≤ P) :
    matrix (pauliInstructions n R hRn T s h J P hP) ∈ Matrix.unitaryGroup (Reg (P+n)) ℂ :=
  reflectionProgramMatrix_unitary _ (pauli_resources n R hRn T s h J P hP).1

/-- No caller source-success law: the local Pauli producer discharges the
full-output premise of finite relocation. -/
theorem pauli_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : pauliAux n R hRn T s h J+pauliWork n R hRn T s h J ≤ P)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (matrix (pauliInstructions n R hRn T s h J P hP)*ᵥ(zeroFrame P n 0*ᵥψ)-
      zeroFrame P n 0*ᵥ(target n R T h J*ᵥψ))‖ ≤ (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ :=
  relocated_output_error _ n _ P hP _ (pauliLocalWord_legal n R hRn T s h J)
    (target n R T h J) (1/(2:ℝ)^s) (pauliLocalWord_error n R hRn T s h J) ψ

private theorem two_step_error {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (A0 A1 : Matrix O O ℂ) (F : Matrix O I ℂ)
    (U0 U1 : Matrix I I ℂ) (hA1 : A1 ∈ Matrix.unitaryGroup O ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ) (ε0 ε1 : ℝ)
    (h0 : ∀ ψ,‖toEuclidean_fromVec (A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))‖ ≤ ε0*‖toEuclidean_fromVec ψ‖)
    (h1 : ∀ ψ,‖toEuclidean_fromVec (A1*ᵥ(F*ᵥψ)-F*ᵥ(U1*ᵥψ))‖ ≤ ε1*‖toEuclidean_fromVec ψ‖)
    (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec ((A1*A0)*ᵥ(F*ᵥψ)-F*ᵥ((U1*U0)*ᵥψ))‖ ≤ (ε0+ε1)*‖toEuclidean_fromVec ψ‖ := by
  have he : (A1*A0)*ᵥ(F*ᵥψ)-F*ᵥ((U1*U0)*ᵥψ)=
      A1*ᵥ(A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))+
        (A1*ᵥ(F*ᵥ(U0*ᵥψ))-F*ᵥ(U1*ᵥ(U0*ᵥψ))) := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_sub]
    abel
  have hp := norm_applyGate_of_mem_unitaryGroup hA1 (A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))
  have hu := norm_applyGate_of_mem_unitaryGroup hU0 ψ
  simp only [ApplyGate] at hp hu
  rw [he]
  calc
    _ ≤ ‖toEuclidean_fromVec (A1*ᵥ(A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ)))‖+
        ‖toEuclidean_fromVec (A1*ᵥ(F*ᵥ(U0*ᵥψ))-F*ᵥ(U1*ᵥ(U0*ᵥψ)))‖ := norm_add_le _ _
    _=‖toEuclidean_fromVec (A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))‖+
        ‖toEuclidean_fromVec (A1*ᵥ(F*ᵥ(U0*ᵥψ))-F*ᵥ(U1*ᵥ(U0*ᵥψ)))‖ := by rw [hp]
    _ ≤ ε0*‖toEuclidean_fromVec ψ‖+ε1*‖toEuclidean_fromVec (U0*ᵥψ)‖ := add_le_add (h0 ψ) (h1 (U0*ᵥψ))
    _=(ε0+ε1)*‖toEuclidean_fromVec ψ‖ := by rw [hu]; ring

def commonWork (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ) (h J : ℕ → ℚ) : ℕ :=
  max (pauliAux n R hRn T0 s0 h J+pauliWork n R hRn T0 s0 h J)
    (pauliAux n R hRn T1 s1 h J+pauliWork n R hRn T1 s1 h J)

/-- Each real producer keeps its own T,s,kappa and packet before relocation. -/
def twoInstructions (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (commonWork n R hRn T0 T1 s0 s1 h J+n)) :=
  pauliInstructions n R hRn T0 s0 h J _ (Nat.le_max_left _ _) ++
    pauliInstructions n R hRn T1 s1 h J _ (Nat.le_max_right _ _)

theorem two_length (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ) (h J : ℕ → ℚ) :
    (twoInstructions n R hRn T0 T1 s0 s1 h J).length=
      (pauliLocalWord n R hRn T0 s0 h J).length+(pauliLocalWord n R hRn T1 s1 h J).length := by
  unfold twoInstructions
  erw [List.length_append]
  simp only [pauliInstructions,relocate]
  exact congrArg₂ Nat.add (renameWord_length _ _) (renameWord_length _ _)

theorem two_resources (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((twoInstructions n R hRn T0 T1 s0 s1 h J).map interpret) ∧
      QueryCount (reflectionCompile ((twoInstructions n R hRn T0 T1 s0 s1 h J).map interpret))=0 ∧
      GateCount (reflectionCompile ((twoInstructions n R hRn T0 T1 s0 s1 h J).map interpret))=
        adjointGateCount (TaylorQueryInstructions.compile (PauliFiniteInputEvolution.instructions n R hRn T0 s0 h J))+
        adjointGateCount (TaylorQueryInstructions.compile (PauliFiniteInputEvolution.instructions n R hRn T1 s1 h J)) := by
  refine ⟨?_,queryCount_reflectionCompile _,?_⟩
  · unfold twoInstructions
    erw [List.map_append,reflectionLegal_append]
    exact ⟨(pauli_resources n R hRn T0 s0 h J _ (Nat.le_max_left _ _)).1,
      (pauli_resources n R hRn T1 s1 h J _ (Nat.le_max_right _ _)).1⟩
  · rw [gateCount_reflectionCompile,List.length_map,two_length]
    change (TaylorKnownExtraction.pauliInstructions n R hRn T0 s0 h J).length+
      (TaylorKnownExtraction.pauliInstructions n R hRn T1 s1 h J).length=_
    rw [TaylorKnownExtraction.pauli_length,TaylorKnownExtraction.pauli_length]

/-- Two actual words really share the same data/work physical layout.
The first residual is propagated by the later actual unitary. The proof
does not feed an approximately reset state to the second clean consumer. -/
theorem two_output_error (n R : ℕ) (hRn : R ≤ n) (T0 T1 : ℚ) (s0 s1 : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (matrix (twoInstructions n R hRn T0 T1 s0 s1 h J)*ᵥ
          (zeroFrame (commonWork n R hRn T0 T1 s0 s1 h J) n 0*ᵥψ)-
        zeroFrame (commonWork n R hRn T0 T1 s0 s1 h J) n 0*ᵥ
          ((target n R T1 h J*target n R T0 h J)*ᵥψ))‖ ≤ (1/(2:ℝ)^s0+1/(2:ℝ)^s1)*‖toEuclidean_fromVec ψ‖ := by
  let P:=commonWork n R hRn T0 T1 s0 s1 h J
  let w0:=pauliInstructions n R hRn T0 s0 h J P (Nat.le_max_left _ _)
  let w1:=pauliInstructions n R hRn T1 s1 h J P (Nat.le_max_right _ _)
  have hA1 := pauli_unitary n R hRn T1 s1 h J P (Nat.le_max_right _ _)
  have h0 := pauli_output_error n R hRn T0 s0 h J P (Nat.le_max_left _ _)
  have h1 := pauli_output_error n R hRn T1 s1 h J P (Nat.le_max_right _ _)
  change ‖toEuclidean_fromVec (matrix (w0++w1)*ᵥ(zeroFrame P n 0*ᵥψ)-
    zeroFrame P n 0*ᵥ((target n R T1 h J*target n R T0 h J)*ᵥψ))‖ ≤ _
  rw [matrix,List.map_append,reflectionProgramMatrix_append]
  exact two_step_error _ _ _ _ _ hA1 (target_unitary n R T0 h J)
    (1/(2:ℝ)^s0) (1/(2:ℝ)^s1) h0 h1 ψ

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteSharedFrame
