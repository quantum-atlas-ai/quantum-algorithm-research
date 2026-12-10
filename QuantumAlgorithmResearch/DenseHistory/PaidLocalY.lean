import QuantumAlgorithmResearch.DenseHistory.PredicatePauliSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-!
Five actual T-adjoint/T/X tags implementing the original center Y observable
in the common source/OAA frame. Chronology is Tadj,Tadj,X,T,T, so the complete
one-wire matrix is S X S-adjoint: |0> maps to +i|1>, |1> to -i|0>.
This is precisely the P1.Y convention of the original open-chain single.

The physical target is data wire P, with every pool, passive clock, predicate
flag and AND bit retained. The rectangular identity is proved on all data/
clock columns and therefore all coherent joint inputs. For n=0 the original
single Pauli word is the empty tensor identity and the emitted list is empty;
no Fin 0 element is constructed. No evolution sandwich, coefficient corner,
state preparation or readout is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidLocalY

open Matrix hiding single
open TaylorFiniteInstructions
open FiniteKnownControlWord TaylorFlagPhases

open FilteredEvolution.PauliChain
open PredicatePauliSharedFrame
open scoped Classical BigOperators Matrix.Norms.L2Operator

def wordAt {N : ℕ} (t : Fin N) : List (Instruction N) :=
  [.tadj t,.tadj t,.x t,.t t,.t t]

private theorem wordAt_tau {N : ℕ} (t : Fin N) :
    wordAt t=(tauInstructions t false++[.x t])++tauInstructions t true := rfl

private theorem x_legal {N : ℕ} (t : Fin N) :
    reflectionLegal (([.x t] : List (Instruction N)).map interpret) := by
  intro g hg
  have he : g=Sum.inl (t,PauliX) := by simpa [interpret] using hg
  subst g
  exact pauliX_unitary

theorem wordAt_legal {N : ℕ} (t : Fin N) :
    reflectionLegal ((wordAt t).map interpret) := by
  simp only [wordAt_tau,List.map_append,reflectionLegal_append]
  exact ⟨⟨tauInstructions_legal t false,x_legal t⟩,tauInstructions_legal t true⟩

theorem wordAt_length {N : ℕ} (t : Fin N) : (wordAt t).length=5 := rfl

private theorem tau_matrix_basis {N : ℕ} (t : Fin N) (neg : Bool) (x : Reg N) :
    matrix (tauInstructions t neg)*ᵥ Qatlib.Foundations.PureStateMath.Ket x=(if x t then zeta neg else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  simpa only [matrix,run_reflectionCompile,ApplyGate] using tau_basis t neg x

private theorem x_matrix_basis {N : ℕ} (t : Fin N) (x : Reg N) :
    matrix ([.x t] : List (Instruction N))*ᵥ Qatlib.Foundations.PureStateMath.Ket x=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  simp only [matrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    reflectionGateMatrix,Matrix.one_mul]
  change ApplyGate (wireGate N t PauliX) (Qatlib.Foundations.PureStateMath.Ket x)=_
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX,permMatrix]

theorem wordAt_basis {N : ℕ} (t : Fin N) (x : Reg N) :
    matrix (wordAt t)*ᵥ Qatlib.Foundations.PureStateMath.Ket x=
      FinitePauliCentral.pauliPhase .Y (x t) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  simp only [wordAt_tau,matrix_append,← Matrix.mulVec_mulVec]
  rw [tau_matrix_basis,Matrix.mulVec_smul,x_matrix_basis,
    Matrix.mulVec_smul,tau_matrix_basis,smul_smul]
  cases ht : x t <;>
    simp [Function.update_self,zeta,FinitePauliCentral.pauliPhase]

/-- The exact entire physical matrix, with every other wire arbitrary. -/
theorem wordAt_matrix {N : ℕ} (t : Fin N) :
    matrix (wordAt t)=wireGate N t (P1 .Y) := by
  ext y x
  have hp := PauliSparseSemantics.single_basis N .Y t x
  rw [PauliSparseSemantics.single_wire] at hp
  change wireGate N t (P1 .Y)*ᵥ Qatlib.Foundations.PureStateMath.Ket x=
    FinitePauliCentral.pauliPhase .Y (x t) •
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) at hp
  have he := (wordAt_basis t x).trans hp.symm
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun he y

def dataWire (P n k : ℕ) (i : Fin n) : Fin (P+n+k+2) :=
  Fin.castAdd 2 (Fin.castAdd k (Fin.natAdd P i))

@[simp] theorem dataWire_val (P n k : ℕ) (i : Fin n) :
    (dataWire P n k i).val=P+i.val := rfl

theorem point_data (P n k : ℕ) (d : Reg n) (c : Reg k) (i : Fin n) :
    globalPoint P n k d c (dataWire P n k i)=d i :=
  globalPoint_data P n k d c i

/-- Updating a real data wire leaves all workspace and passive labels intact. -/
theorem globalPoint_update (P n k : ℕ) (d : Reg n) (c : Reg k)
    (i : Fin n) (v : Bool) :
    Function.update (globalPoint P n k d c) (dataWire P n k i) v=
      globalPoint P n k (Function.update d i v) c := by
  funext r
  refine Fin.addCases (fun a : Fin (P+n+k) => ?_) (fun t : Fin 2 => ?_) r
  · refine Fin.addCases (fun a : Fin (P+n) => ?_) (fun j : Fin k => ?_) a
    · refine Fin.addCases (fun a : Fin P => ?_) (fun j : Fin n => ?_) a
      · have hn : Fin.castAdd 2 (Fin.castAdd k (Fin.castAdd n a))≠dataWire P n k i := by
          intro he
          have hv := congrArg Fin.val he
          change a.val=P+i.val at hv
          have ha := a.isLt
          omega
        simp only [Function.update_of_ne hn,globalPoint_work]
      · change Function.update (globalPoint P n k d c) (dataWire P n k i) v
          (dataWire P n k j)=
            globalPoint P n k (Function.update d i v) c (dataWire P n k j)
        by_cases hj : j=i
        · subst j
          simp only [Function.update_self,point_data]
        · have hn : dataWire P n k j≠dataWire P n k i := by
            intro he
            apply hj
            apply Fin.ext
            have hv := congrArg Fin.val he
            change P+j.val=P+i.val at hv
            omega
          simp only [Function.update_of_ne hn,point_data,Function.update_of_ne hj]
    · have hn : Fin.castAdd 2 (Fin.natAdd (P+n) j)≠dataWire P n k i := by
        intro he
        have hv := congrArg Fin.val he
        change P+n+j.val=P+i.val at hv
        have hi := i.isLt
        omega
      simp only [Function.update_of_ne hn,globalPoint_clock]
  · have hn : Fin.natAdd (P+n+k) t≠dataWire P n k i := by
      intro he
      have hv := congrArg Fin.val he
      change P+n+k+t.val=P+i.val at hv
      have hi := i.isLt
      omega
    simp only [Function.update_of_ne hn,globalPoint_tail]

/-- The original Pauli-chain observable; n=0 has its actual empty-word meaning. -/
noncomputable def localTarget (n : ℕ) : Matrix (Reg n) (Reg n) ℂ := single n .Y 0

theorem localTarget_hermitian (n : ℕ) : (localTarget n).IsHermitian :=
  single_hermitian n .Y 0

theorem localTarget_unitary (n : ℕ) : localTarget n ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  pauliWordOp_unitary n (singleWord n .Y 0)

theorem localTarget_zero : localTarget 0=1 := by
  ext x y
  have he : x=y := Subsingleton.elim _ _
  subst y
  simp [localTarget,single,pauliWordOp_eq,productMatrix]

noncomputable def target (n k : ℕ) : Matrix (Reg n × Reg k) (Reg n × Reg k) ℂ :=
  TensorGate (localTarget n) (1 : Matrix (Reg k) (Reg k) ℂ)

theorem target_unitary (n k : ℕ) : target n k ∈ Matrix.unitaryGroup (Reg n × Reg k) ℂ :=
  tensorGate_unitary (localTarget_unitary n) ((Matrix.unitaryGroup (Reg k) ℂ).one_mem)

def instructions (P n k : ℕ) : List (Instruction (P+n+k+2)) :=
  if hn : 0<n then wordAt (dataWire P n k ⟨0,hn⟩) else []

theorem instructions_matrix_of_pos (P n k : ℕ) (hn : 0<n) :
    matrix (instructions P n k)=wireGate (P+n+k+2) (dataWire P n k ⟨0,hn⟩) (P1 .Y) := by
  simp only [instructions,dif_pos hn]
  exact wordAt_matrix _

theorem instructions_zero (P k : ℕ) : instructions P 0 k=[] := by simp [instructions]

theorem instructions_legal (P n k : ℕ) :
    reflectionLegal ((instructions P n k).map interpret) := by
  unfold instructions
  split
  · exact wordAt_legal _
  · intro g hg
    cases hg

theorem instructions_length (P n k : ℕ) :
    (instructions P n k).length=if 0<n then 5 else 0 := by
  by_cases hn : 0<n <;> simp [instructions,hn,wordAt_length]

theorem instructions_unitary (P n k : ℕ) :
    matrix (instructions P n k) ∈ Matrix.unitaryGroup (Reg (P+n+k+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal P n k)

private theorem tensor_smul_ket {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (a : ℂ) (x : A) (y : B) :
    TensorState (a • Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket y)=a • Qatlib.Foundations.PureStateMath.Ket (x,y) := by
  funext z
  change (a * Qatlib.Foundations.PureStateMath.Ket x z.1) * Qatlib.Foundations.PureStateMath.Ket y z.2 = a * Qatlib.Foundations.PureStateMath.Ket (x,y) z
  rw [mul_assoc]
  congr 1
  exact congrFun (tensorState_ket_ket x y) z

theorem target_basis (n k : ℕ) (hn : 0<n) (d : Reg n) (c : Reg k) :
    target n k*ᵥ Qatlib.Foundations.PureStateMath.Ket (d,c)=
      FinitePauliCentral.pauliPhase .Y (d ⟨0,hn⟩) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update d ⟨0,hn⟩ (!(d ⟨0,hn⟩)),c) := by
  have hd := PauliSparseSemantics.single_basis n .Y ⟨0,hn⟩ d
  have ht := applyGate_tensorGate (localTarget n) (1 : Matrix (Reg k) (Reg k) ℂ) (Qatlib.Foundations.PureStateMath.Ket d) (Qatlib.Foundations.PureStateMath.Ket c)
  rw [tensorState_ket_ket,applyGate_one] at ht
  change ApplyGate (localTarget n) (Qatlib.Foundations.PureStateMath.Ket d)=_ at hd
  rw [hd,tensor_smul_ket] at ht
  exact ht

/-- Strong complete rectangular identity on the actual common frame. -/
theorem intertwining (P n k : ℕ) :
    matrix (instructions P n k)*globalFrame P n k=globalFrame P n k*target n k := by
  by_cases hn : 0<n
  · ext z p
    rcases p with ⟨d,c⟩
    have hv : (matrix (instructions P n k)*globalFrame P n k)*ᵥ Qatlib.Foundations.PureStateMath.Ket (d,c)=
        (globalFrame P n k*target n k)*ᵥ Qatlib.Foundations.PureStateMath.Ket (d,c) := by
      simp only [← Matrix.mulVec_mulVec]
      rw [globalFrame_ket]
      simp only [instructions,dif_pos hn]
      rw [wordAt_basis,point_data,globalPoint_update,target_basis n k hn,
        Matrix.mulVec_smul,globalFrame_ket]
    simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hv z
  · have hn0 : n=0 := by omega
    subst n
    simp [instructions,FiniteKnownControlWord.matrix,reflectionProgramMatrix,
      target,localTarget_zero,tensorGate_one]

theorem coherent (P n k : ℕ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    matrix (instructions P n k)*ᵥ(globalFrame P n k*ᵥΨ)=
      globalFrame P n k*ᵥ(target n k*ᵥΨ) := by
  have hh := congrArg (fun A => A*ᵥΨ) (intertwining P n k)
  simpa only [← Matrix.mulVec_mulVec] using hh

theorem resources (P n k : ℕ) :
    reflectionLegal ((instructions P n k).map interpret) ∧
      QueryCount (reflectionCompile ((instructions P n k).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions P n k).map interpret))=(if 0<n then 5 else 0) := by
  refine ⟨instructions_legal P n k,queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map] using instructions_length P n k

theorem inverse_matrix (P n k : ℕ) :
    matrix (wordAdjoint (instructions P n k))=(matrix (instructions P n k))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal P n k)

theorem inverse_resources (P n k : ℕ) :
    reflectionLegal ((wordAdjoint (instructions P n k)).map interpret) ∧
      (wordAdjoint (instructions P n k)).length=(instructions P n k).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions P n k)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions P n k)).map interpret))=(if 0<n then 5 else 0) := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal P n k)
  · simp only [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,instructions_length]

end QuantumAlgorithmResearch.DenseHistory.PaidLocalY
