import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Paid, phase-exact Clifford basis words after the actual elimination word.
C0=[H,Tadj,Tadj,H] has matrix H S-adjoint H; QY=[Tadj,Tadj,H]
has matrix H S-adjoint. Their complete pullbacks are C0-adjoint Y C0=Z
and QY-adjoint Z QY=Y. No projective equality or global phase is dropped.

The wrappers use the same TailWord.instructions and an actual site zero
only under 0<n. Their pullbacks are E-adjoint gamma_(0,false) E on the
whole original physical register. No global elimination/error, C0 success,
input preparation, probability, or AE law is a premise or conclusion.
The upstream zero-spin original T*I branch is not replaced by a fake Fin 0.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReadoutBasis

open Matrix hiding single
open TaylorFiniteInstructions FiniteKnownControlWord TaylorFlagPhases

open FilteredEvolution.PauliChain BoundaryMajoranaAlgebra
open scoped Classical BigOperators Matrix.Norms.L2Operator

def c0Word {n : ℕ} (t : Fin n) : List (Instruction n) :=
  [.h t,.tadj t,.tadj t,.h t]

def qYWord {n : ℕ} (t : Fin n) : List (Instruction n) :=
  [.tadj t,.tadj t,.h t]

noncomputable def c0Matrix : Matrix Bool Bool ℂ := Hadamard*sGateᴴ*Hadamard
noncomputable def qYMatrix : Matrix Bool Bool ℂ := Hadamard*sGateᴴ

private theorem h_word_matrix {n : ℕ} (t : Fin n) :
    matrix ([.h t] : List (Instruction n))=wireGate n t Hadamard := by
  simp only [matrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    reflectionGateMatrix,Matrix.one_mul]

private theorem phase_wire_basis {n : ℕ} (t : Fin n) (x : Reg n) :
    wireGate n t sGateᴴ*ᵥKet x=(if x t then zeta false else 1) • Ket x := by
  rw [sGate_conjTranspose]
  change ApplyGate (wireGate n t (Matrix.diagonal fun q : Bool =>
    if q then -Complex.I else 1)) (Ket x)=_
  rw [applyGate_wireGate_ket]
  have hx : Function.update x t (x t)=x := Function.update_eq_self t x
  cases ht : x t
  · rw [ht] at hx
    simp [hx]
  · rw [ht] at hx
    simp [hx,zeta]

private theorem tau_matrix {n : ℕ} (t : Fin n) :
    matrix (tauInstructions t false)=wireGate n t sGateᴴ := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  have hh := tau_basis t false x
  rw [run_reflectionCompile] at hh
  exact hh.trans (phase_wire_basis t x).symm

private theorem c0_split {n : ℕ} (t : Fin n) :
    c0Word t=([.h t]++tauInstructions t false)++[.h t] := rfl

private theorem qY_split {n : ℕ} (t : Fin n) :
    qYWord t=tauInstructions t false++[.h t] := rfl

/-- Complete phase-accurate wire matrix, with every spectator retained. -/
theorem c0Word_matrix {n : ℕ} (t : Fin n) :
    matrix (c0Word t)=wireGate n t c0Matrix := by
  simp only [c0_split,matrix_append,h_word_matrix,tau_matrix,wireGate_mul,c0Matrix,
    Matrix.mul_assoc]

theorem qYWord_matrix {n : ℕ} (t : Fin n) :
    matrix (qYWord t)=wireGate n t qYMatrix := by
  simp only [qY_split,matrix_append,h_word_matrix,tau_matrix,wireGate_mul,qYMatrix]

private theorem h_y : Hadamard*P1 .Y*Hadamard= -P1 .Y := by
  simpa [hadamard_conjTranspose,conjHWord,conjHPhase,zmod4_val_two] using
    hadamard_conj_P1 Pauli1.Y

private theorem h_x : Hadamard*P1 .X*Hadamard=P1 .Z := by
  simpa [hadamard_conjTranspose,conjHWord,conjHPhase] using hadamard_conj_P1 Pauli1.X

private theorem h_z : Hadamard*P1 .Z*Hadamard=P1 .X := by
  simpa [hadamard_conjTranspose,conjHWord,conjHPhase] using hadamard_conj_P1 Pauli1.Z

private theorem s_x : sGate*P1 .X*sGateᴴ=P1 .Y := by
  simpa [conjSWord,conjSPhase] using sGate_conj_P1 Pauli1.X

private theorem s_y : sGate*P1 .Y*sGateᴴ= -P1 .X := by
  simpa [conjSWord,conjSPhase,zmod4_val_two] using sGate_conj_P1 Pauli1.Y

theorem c0Matrix_pullback : c0Matrixᴴ*P1 .Y*c0Matrix=P1 .Z := by
  unfold c0Matrix
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    hadamard_conjTranspose,Matrix.conjTranspose_conjTranspose]
  calc
    _ = Hadamard*(sGate*(Hadamard*P1 .Y*Hadamard)*sGateᴴ)*Hadamard := by
      simp only [Matrix.mul_assoc]
    _ = P1 .Z := by
      rw [h_y,Matrix.mul_neg,Matrix.neg_mul,s_y,neg_neg,h_x]

theorem qYMatrix_pullback : qYMatrixᴴ*P1 .Z*qYMatrix=P1 .Y := by
  unfold qYMatrix
  rw [Matrix.conjTranspose_mul,hadamard_conjTranspose,Matrix.conjTranspose_conjTranspose]
  calc
    _ = sGate*(Hadamard*P1 .Z*Hadamard)*sGateᴴ := by simp only [Matrix.mul_assoc]
    _ = P1 .Y := by rw [h_z,s_x]

theorem c0Word_pullback {n : ℕ} (t : Fin n) :
    (matrix (c0Word t))ᴴ*single n .Y t.val*matrix (c0Word t)=single n .Z t.val := by
  rw [c0Word_matrix,PauliSparseSemantics.single_wire n .Y t,
    PauliSparseSemantics.single_wire n .Z t,wireGate_conjTranspose,
    wireGate_mul,wireGate_mul,c0Matrix_pullback]

theorem qYWord_pullback {n : ℕ} (t : Fin n) :
    (matrix (qYWord t))ᴴ*single n .Z t.val*matrix (qYWord t)=single n .Y t.val := by
  rw [qYWord_matrix,PauliSparseSemantics.single_wire n .Z t,
    PauliSparseSemantics.single_wire n .Y t,wireGate_conjTranspose,
    wireGate_mul,wireGate_mul,qYMatrix_pullback]

theorem c0Word_legal {n : ℕ} (t : Fin n) : reflectionLegal ((c0Word t).map interpret) := by
  intro g hg
  simp only [c0Word,List.map_cons,List.map_nil,interpret,List.mem_cons,
    List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  all_goals first | exact hadamard_unitary | exact tGateAdj_mem_unitary

theorem qYWord_legal {n : ℕ} (t : Fin n) : reflectionLegal ((qYWord t).map interpret) := by
  intro g hg
  simp only [qYWord,List.map_cons,List.map_nil,interpret,List.mem_cons,
    List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  all_goals first | exact hadamard_unitary | exact tGateAdj_mem_unitary

theorem c0Word_length {n : ℕ} (t : Fin n) : (c0Word t).length=4 := rfl
theorem qYWord_length {n : ℕ} (t : Fin n) : (qYWord t).length=3 := rfl

theorem c0Word_unitary {n : ℕ} (t : Fin n) :
    matrix (c0Word t)∈Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (c0Word_legal t)

theorem qYWord_unitary {n : ℕ} (t : Fin n) :
    matrix (qYWord t)∈Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (qYWord_legal t)

theorem c0Word_inverse_matrix {n : ℕ} (t : Fin n) :
    matrix (wordAdjoint (c0Word t))=(matrix (c0Word t))ᴴ :=
  matrix_wordAdjoint _ (c0Word_legal t)

theorem qYWord_inverse_matrix {n : ℕ} (t : Fin n) :
    matrix (wordAdjoint (qYWord t))=(matrix (qYWord t))ᴴ :=
  matrix_wordAdjoint _ (qYWord_legal t)

/-- The original a_0 Majorana is the same literal single-Z Pauli word. -/
theorem boundary_z {n : ℕ} (hn : 0<n) :
    gamma ((⟨0,hn⟩ : Fin n),false)=single n .Z 0 := by
  change pauliWordOp n (word (⟨0,hn⟩ : Fin n) false)=
    pauliWordOp n (singleWord n .Z 0)
  apply congrArg (pauliWordOp n)
  funext i
  have hlt : ¬i<(⟨0,hn⟩ : Fin n) := by change ¬i.val<0; omega
  by_cases hi : i.val=0
  · have he : i=(⟨0,hn⟩ : Fin n) := Fin.ext hi
    subst i
    simp [word,singleWord]
  · have he : i≠(⟨0,hn⟩ : Fin n) := fun h => hi (congrArg Fin.val h)
    simp [word,hlt,he,hi,singleWord]

def Uword {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    List (Instruction n) :=
  BoundaryMajoranaTailWord.instructions x b++c0Word (⟨0,hn⟩ : Fin n)

def measurementWord {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    List (Instruction n) := Uword x b hn++qYWord (⟨0,hn⟩ : Fin n)

theorem Uword_legal {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    reflectionLegal ((Uword x b hn).map interpret) := by
  rw [Uword,List.map_append,reflectionLegal_append]
  exact ⟨BoundaryMajoranaTailWord.instructions_legal x b,c0Word_legal _⟩

theorem measurementWord_legal {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) : reflectionLegal ((measurementWord x b hn).map interpret) := by
  rw [measurementWord,List.map_append,reflectionLegal_append]
  exact ⟨Uword_legal x b hn,qYWord_legal _⟩

theorem Uword_unitary {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    matrix (Uword x b hn)∈Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (Uword_legal x b hn)

theorem measurementWord_unitary {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) : matrix (measurementWord x b hn)∈Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (measurementWord_legal x b hn)

theorem Uword_pullback {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    (matrix (Uword x b hn))ᴴ*single n .Y 0*matrix (Uword x b hn)=
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
        gamma ((⟨0,hn⟩ : Fin n),false)*matrix (BoundaryMajoranaTailWord.instructions x b) := by
  rw [Uword,matrix_append,Matrix.conjTranspose_mul]
  calc
    _ = (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
        ((matrix (c0Word (⟨0,hn⟩ : Fin n)))ᴴ*single n .Y 0*
          matrix (c0Word (⟨0,hn⟩ : Fin n)))*
        matrix (BoundaryMajoranaTailWord.instructions x b) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [c0Word_pullback,boundary_z hn]

theorem measurementWord_pullback {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) :
    (matrix (measurementWord x b hn))ᴴ*single n .Z 0*matrix (measurementWord x b hn)=
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
        gamma ((⟨0,hn⟩ : Fin n),false)*matrix (BoundaryMajoranaTailWord.instructions x b) := by
  rw [measurementWord,matrix_append,Matrix.conjTranspose_mul]
  calc
    _ = (matrix (Uword x b hn))ᴴ*
        ((matrix (qYWord (⟨0,hn⟩ : Fin n)))ᴴ*single n .Z 0*
          matrix (qYWord (⟨0,hn⟩ : Fin n)))*matrix (Uword x b hn) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [qYWord_pullback,Uword_pullback]

theorem Uword_length {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    (Uword x b hn).length=BoundaryMajoranaTailWord.paidLength x b+4 := by
  simp only [Uword,List.length_append,BoundaryMajoranaTailWord.instructions_length,c0Word_length]

theorem measurementWord_length {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) :
    (measurementWord x b hn).length=BoundaryMajoranaTailWord.paidLength x b+7 := by
  simp only [measurementWord,List.length_append,Uword_length,qYWord_length]

theorem Uword_length_le {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    (Uword x b hn).length≤9*(2*n-1)+4 := by
  have hh := BoundaryMajoranaTailWord.instructions_length_le x b
  rw [BoundaryMajoranaTailWord.instructions_length] at hh
  rw [Uword_length]
  omega

theorem measurementWord_length_le {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) : (measurementWord x b hn).length≤9*(2*n-1)+7 := by
  have hh := BoundaryMajoranaTailWord.instructions_length_le x b
  rw [BoundaryMajoranaTailWord.instructions_length] at hh
  rw [measurementWord_length]
  omega

private theorem known_word_resources {n : ℕ} (w : List (Instruction n))
    (hw : reflectionLegal (w.map interpret)) (L : ℕ) (hL : w.length=L) :
    QueryCount (reflectionCompile (w.map interpret))=0 ∧
      GateCount (reflectionCompile (w.map interpret))=L ∧
      reflectionLegal ((wordAdjoint w).map interpret) ∧
      (wordAdjoint w).length=L ∧
      QueryCount (reflectionCompile ((wordAdjoint w).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=L := by
  refine ⟨queryCount_reflectionCompile _, ?_, ?_, (wordAdjoint_length _).trans hL,
    queryCount_reflectionCompile _, ?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,hL]
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hw
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,hL]

theorem c0Word_resources {n : ℕ} (t : Fin n) :
    QueryCount (reflectionCompile ((c0Word t).map interpret))=0 ∧
      GateCount (reflectionCompile ((c0Word t).map interpret))=4 ∧
      reflectionLegal ((wordAdjoint (c0Word t)).map interpret) ∧
      (wordAdjoint (c0Word t)).length=4 ∧
      QueryCount (reflectionCompile ((wordAdjoint (c0Word t)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (c0Word t)).map interpret))=4 :=
  known_word_resources _ (c0Word_legal t) 4 (c0Word_length t)

theorem qYWord_resources {n : ℕ} (t : Fin n) :
    QueryCount (reflectionCompile ((qYWord t).map interpret))=0 ∧
      GateCount (reflectionCompile ((qYWord t).map interpret))=3 ∧
      reflectionLegal ((wordAdjoint (qYWord t)).map interpret) ∧
      (wordAdjoint (qYWord t)).length=3 ∧
      QueryCount (reflectionCompile ((wordAdjoint (qYWord t)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (qYWord t)).map interpret))=3 :=
  known_word_resources _ (qYWord_legal t) 3 (qYWord_length t)

theorem Uword_resources {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0<n) :
    QueryCount (reflectionCompile ((Uword x b hn).map interpret))=0 ∧
      GateCount (reflectionCompile ((Uword x b hn).map interpret))=
        BoundaryMajoranaTailWord.paidLength x b+4 ∧
      reflectionLegal ((wordAdjoint (Uword x b hn)).map interpret) ∧
      (wordAdjoint (Uword x b hn)).length=BoundaryMajoranaTailWord.paidLength x b+4 ∧
      QueryCount (reflectionCompile ((wordAdjoint (Uword x b hn)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (Uword x b hn)).map interpret))=
        BoundaryMajoranaTailWord.paidLength x b+4 :=
  known_word_resources _ (Uword_legal x b hn) _ (Uword_length x b hn)

theorem measurementWord_resources {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) :
    QueryCount (reflectionCompile ((measurementWord x b hn).map interpret))=0 ∧
      GateCount (reflectionCompile ((measurementWord x b hn).map interpret))=
        BoundaryMajoranaTailWord.paidLength x b+7 ∧
      reflectionLegal ((wordAdjoint (measurementWord x b hn)).map interpret) ∧
      (wordAdjoint (measurementWord x b hn)).length=BoundaryMajoranaTailWord.paidLength x b+7 ∧
      QueryCount (reflectionCompile ((wordAdjoint (measurementWord x b hn)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (measurementWord x b hn)).map interpret))=
        BoundaryMajoranaTailWord.paidLength x b+7 :=
  known_word_resources _ (measurementWord_legal x b hn) _ (measurementWord_length x b hn)

theorem Uword_inverse_matrix {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) : matrix (wordAdjoint (Uword x b hn))=(matrix (Uword x b hn))ᴴ :=
  matrix_wordAdjoint _ (Uword_legal x b hn)

theorem measurementWord_inverse_matrix {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0<n) :
    matrix (wordAdjoint (measurementWord x b hn))=(matrix (measurementWord x b hn))ᴴ :=
  matrix_wordAdjoint _ (measurementWord_legal x b hn)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReadoutBasis
