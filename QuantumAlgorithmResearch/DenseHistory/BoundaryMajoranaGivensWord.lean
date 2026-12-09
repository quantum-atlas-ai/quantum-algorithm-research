import QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-!
Actual finite neighboring-Majorana rotation words. RX uses exactly
[T,T,rotate(z),Tadj,Tadj]. The adjacent ZZ word surrounds RX on its
right wire by Hadamard and a CNOT from left to right, for nine tags.

Their full matrices are c I - i s X and c I - i s ZZ in the existing
original PauliChain convention. These are complete physical-register
equalities: every spectator and off-diagonal coordinate is retained, with
no clean-space or basis-input restriction. Finite GaussianRat data is the
only rotation payload; no semantic matrix is an instruction constructor.

The circle equation is used for legality/unitarity, not as an assumed
matrix-action law. The literal inverse has the same tag count and the
actual adjoint matrix. Fin n and Fin(n-1) supply genuine sites; n=0/1
does not acquire a fictitious adjacent bond. No tail schedule, CAR proof,
coefficient ODE, state preparation, AE, or fixed-alphabet synthesis is
provided.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensWord

open Matrix hiding single
open Qatlib TaylorFiniteInstructions TaylorTreeRotation
open FiniteKnownControlWord TaylorFlagPhases FilteredEvolution.PauliChain

open scoped Classical BigOperators Matrix.Norms.L2Operator

def rxWord {n : ℕ} (t : Fin n) (z : GaussianRat) : List (Instruction n) :=
  [.t t,.t t,.rotate t z,.tadj t,.tadj t]

def rzzWord {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) : List (Instruction n) :=
  ([.cnot (PauliSparseSemantics.left j) (PauliSparseSemantics.right j),
    .h (PauliSparseSemantics.right j)] ++
    rxWord (PauliSparseSemantics.right j) z) ++
    [.h (PauliSparseSemantics.right j),
      .cnot (PauliSparseSemantics.left j) (PauliSparseSemantics.right j)]

theorem adjacent_distinct {n : ℕ} (j : Fin (n-1)) :
    PauliSparseSemantics.left j ≠ PauliSparseSemantics.right j := by
  intro he
  have hh := congrArg Fin.val he
  change j.val=j.val+1 at hh
  omega

private theorem rx_split {n : ℕ} (t : Fin n) (z : GaussianRat) :
    rxWord t z=(tauInstructions t true++[.rotate t z])++tauInstructions t false := rfl

private noncomputable def phaseMatrix (neg : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then zeta neg else 1)

private theorem phase_wire_basis {n : ℕ} (t : Fin n) (neg : Bool) (x : Reg n) :
    wireGate n t (phaseMatrix neg)*ᵥQatlib.Foundations.PureStateMath.Ket x=(if x t then zeta neg else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  change ApplyGate (wireGate n t (phaseMatrix neg)) (Qatlib.Foundations.PureStateMath.Ket x)=_
  rw [applyGate_wireGate_ket]
  have hx : Function.update x t (x t)=x := Function.update_eq_self t x
  cases ht : x t
  · rw [ht] at hx
    simp [phaseMatrix,hx]
  · rw [ht] at hx
    simp [phaseMatrix,hx]

private theorem tau_matrix {n : ℕ} (t : Fin n) (neg : Bool) :
    matrix (tauInstructions t neg)=wireGate n t (phaseMatrix neg) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  have hh := tau_basis t neg x
  rw [run_reflectionCompile] at hh
  exact hh.trans (phase_wire_basis t neg x).symm

private theorem wire_linear (n : ℕ) (t : Fin n) (a b : ℂ) (U V : Matrix Bool Bool ℂ) :
    wireGate n t (a • U+b • V)=a • wireGate n t U+b • wireGate n t V := by
  ext x y
  simp only [wireGate_apply,Matrix.add_apply,Matrix.smul_apply]
  split_ifs <;> simp

private theorem p1_x : P1 .X=PauliX := by
  ext a b
  cases a <;> cases b <;> simp [P1,PauliX,permMatrix]

private theorem p1_z : P1 .Z=PauliZ := by
  ext a b
  cases a <;> cases b <;> simp [P1,PauliZ]

private theorem single_x_wire {n : ℕ} (t : Fin n) :
    single n .X t.val=wireGate n t PauliX := by
  rw [PauliSparseSemantics.single_wire,p1_x]

private theorem single_z_wire {n : ℕ} (t : Fin n) :
    single n .Z t.val=wireGate n t PauliZ := by
  rw [PauliSparseSemantics.single_wire,p1_z]

private theorem rx_qubit (z : GaussianRat) :
    phaseMatrix false*(realRotation z*phaseMatrix true)=
      (z.1:ℂ) • (1 : Matrix Bool Bool ℂ)+(-Complex.I*(z.2:ℂ)) • PauliX := by
  ext a b
  cases a <;> cases b <;>
    simp [phaseMatrix,zeta,realRotation,Matrix.mul_apply,PauliX,permMatrix]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

private theorem rotation_matrix {n : ℕ} (t : Fin n) (z : GaussianRat) :
    matrix ([.rotate t z] : List (Instruction n))=wireGate n t (realRotation z) := by
  simp only [matrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    reflectionGateMatrix,Matrix.one_mul]

/-- Full wire matrix, useful when composing the actual Clifford shells. -/
theorem rxWord_wire_matrix {n : ℕ} (t : Fin n) (z : GaussianRat) :
    matrix (rxWord t z)=wireGate n t
      ((z.1:ℂ) • (1 : Matrix Bool Bool ℂ)+(-Complex.I*(z.2:ℂ)) • PauliX) := by
  simp only [rx_split,matrix_append,tau_matrix,rotation_matrix,wireGate_mul]
  rw [rx_qubit]

/-- Exact original Pauli-chain operator, without any spectator premise. -/
theorem rxWord_matrix {n : ℕ} (t : Fin n) (z : GaussianRat) :
    matrix (rxWord t z)=(z.1:ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ)+
      (-Complex.I*(z.2:ℂ)) • single n .X t.val := by
  rw [rxWord_wire_matrix,wire_linear,wireGate_one,← single_x_wire]

private theorem rotate_legal {n : ℕ} (t : Fin n) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) :
    reflectionLegal (([.rotate t z] : List (Instruction n)).map interpret) := by
  intro g hg
  have he : g=Sum.inl (t,realRotation z) := by simpa [interpret] using hg
  subst g
  exact realRotation_unitary z hz

theorem rxWord_legal {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((rxWord t z).map interpret) := by
  rw [rx_split,List.map_append,List.map_append,reflectionLegal_append,reflectionLegal_append]
  exact ⟨⟨tauInstructions_legal t true,rotate_legal t z hz⟩,tauInstructions_legal t false⟩

theorem rxWord_length {n : ℕ} (t : Fin n) (z : GaussianRat) : (rxWord t z).length=5 := rfl

theorem rxWord_resources {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((rxWord t z).map interpret) ∧ (rxWord t z).length=5 ∧
      QueryCount (reflectionCompile ((rxWord t z).map interpret))=0 ∧
      GateCount (reflectionCompile ((rxWord t z).map interpret))=5 := by
  refine ⟨rxWord_legal t z hz,rxWord_length t z,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,rxWord_length]

theorem rxWord_unitary {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (rxWord t z) ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (rxWord_legal t z hz)

private theorem z_basis {n : ℕ} (t : Fin n) (x : Reg n) :
    single n .Z t.val*ᵥQatlib.Foundations.PureStateMath.Ket x=(if x t then (-1:ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hh := PauliSparseSemantics.single_basis n .Z t x
  simpa only [ApplyGate,FinitePauliCentral.pauliPhase,FinitePauliCentral.pauliBit,
    Function.update_eq_self] using hh

private theorem cnot_basis {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Reg n) :
    cnotGate n c t*ᵥQatlib.Foundations.PureStateMath.Ket x=Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x c)) :=
  applyGate_cnotGate_ket n c t hct x

/-- True complete-register parity conjugation, derived from actual CNOT
and Pauli columns rather than an assumed Pauli-action certificate. -/
theorem cnot_z_product {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotGate n c t*single n .Z t.val*cnotGate n c t=
      single n .Z t.val*single n .Z c.val := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  simp only [← Matrix.mulVec_mulVec]
  rw [cnot_basis c t hct,z_basis,Matrix.mulVec_smul,cnot_basis c t hct,
    z_basis,Matrix.mulVec_smul,z_basis,smul_smul]
  have hundo : Function.update (Function.update x t (x t ^^ x c)) t
      (Function.update x t (x t ^^ x c) t ^^ Function.update x t (x t ^^ x c) c)=x :=
    cnotUpdate_involutive n c t hct x
  rw [hundo]
  cases hc : x c <;> cases ht : x t <;> simp [Function.update_self]

private theorem cnot_square {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotGate n c t*cnotGate n c t=1 := by
  have hh := Matrix.mem_unitaryGroup_iff'.mp (cnotGate_unitary n c t hct)
  have ha : (cnotGate n c t)ᴴ=cnotGate n c t :=
    permMatrix_conjTranspose (cnotUpdate_involutive n c t hct)
  simpa only [Matrix.star_eq_conjTranspose,ha] using hh

private theorem h_rx_h {n : ℕ} (t : Fin n) (z : GaussianRat) :
    wireGate n t Hadamard*matrix (rxWord t z)*wireGate n t Hadamard=
      (z.1:ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ)+
        (-Complex.I*(z.2:ℂ)) • single n .Z t.val := by
  have hq : Hadamard*((z.1:ℂ) • (1 : Matrix Bool Bool ℂ)+
      (-Complex.I*(z.2:ℂ)) • PauliX)*Hadamard=
      (z.1:ℂ) • (1 : Matrix Bool Bool ℂ)+(-Complex.I*(z.2:ℂ)) • PauliZ := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hadamard_mul_self,Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation]
  rw [rxWord_wire_matrix,wireGate_mul,wireGate_mul,hq,wire_linear,wireGate_one,← single_z_wire]

private theorem rzz_matrix_grouped {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) :
    matrix (rzzWord j z)=
      cnotGate n (PauliSparseSemantics.left j) (PauliSparseSemantics.right j)*
        (wireGate n (PauliSparseSemantics.right j) Hadamard*
          matrix (rxWord (PauliSparseSemantics.right j) z)*
            wireGate n (PauliSparseSemantics.right j) Hadamard)*
        cnotGate n (PauliSparseSemantics.left j) (PauliSparseSemantics.right j) := by
  simp only [rzzWord,matrix_append]
  simp only [matrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    reflectionGateMatrix,Matrix.one_mul]
  noncomm_ring

/-- Exactly the original same-n adjacent bond, with no register resizing. -/
theorem rzzWord_matrix {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) :
    matrix (rzzWord j z)=(z.1:ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ)+
      (-Complex.I*(z.2:ℂ)) • bond n j.val := by
  rw [rzz_matrix_grouped,h_rx_h]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one]
  rw [cnot_square _ _ (adjacent_distinct j),cnot_z_product _ _ (adjacent_distinct j),
    PauliSparseSemantics.bond_single_product]
  rfl

private theorem shell_legal {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    reflectionLegal (([.cnot c t,.h t] : List (Instruction n)).map interpret) ∧
      reflectionLegal (([.h t,.cnot c t] : List (Instruction n)).map interpret) := by
  constructor <;> intro g hg
  · simp only [List.map_cons,List.map_nil,interpret,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact hct
    · exact hadamard_unitary
  · simp only [List.map_cons,List.map_nil,interpret,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact hadamard_unitary
    · exact hct

theorem rzzWord_legal {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((rzzWord j z).map interpret) := by
  have hs := shell_legal (PauliSparseSemantics.left j) (PauliSparseSemantics.right j) (adjacent_distinct j)
  simp only [rzzWord,List.map_append,reflectionLegal_append]
  exact ⟨⟨hs.1,rxWord_legal _ z hz⟩,hs.2⟩

theorem rzzWord_length {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) : (rzzWord j z).length=9 := rfl

theorem rzzWord_resources {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((rzzWord j z).map interpret) ∧ (rzzWord j z).length=9 ∧
      QueryCount (reflectionCompile ((rzzWord j z).map interpret))=0 ∧
      GateCount (reflectionCompile ((rzzWord j z).map interpret))=9 := by
  refine ⟨rzzWord_legal j z hz,rzzWord_length j z,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,rzzWord_length]

theorem rzzWord_unitary {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (rzzWord j z) ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  reflectionProgramMatrix_unitary _ (rzzWord_legal j z hz)

theorem rxWord_inverse_matrix {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (rxWord t z))=(matrix (rxWord t z))ᴴ :=
  matrix_wordAdjoint _ (rxWord_legal t z hz)

theorem rzzWord_inverse_matrix {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (rzzWord j z))=(matrix (rzzWord j z))ᴴ :=
  matrix_wordAdjoint _ (rzzWord_legal j z hz)

private theorem inverse_cancel {n : ℕ} (w : List (Instruction n))
    (hw : reflectionLegal (w.map interpret)) :
    matrix (wordAdjoint w)*matrix w=1 ∧ matrix w*matrix (wordAdjoint w)=1 := by
  rw [matrix_wordAdjoint w hw]
  have hu : matrix w ∈ Matrix.unitaryGroup (Reg n) ℂ := reflectionProgramMatrix_unitary _ hw
  constructor
  · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu

theorem rxWord_inverse_cancel {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (rxWord t z))*matrix (rxWord t z)=1 ∧
      matrix (rxWord t z)*matrix (wordAdjoint (rxWord t z))=1 :=
  inverse_cancel _ (rxWord_legal t z hz)

theorem rzzWord_inverse_cancel {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (rzzWord j z))*matrix (rzzWord j z)=1 ∧
      matrix (rzzWord j z)*matrix (wordAdjoint (rzzWord j z))=1 :=
  inverse_cancel _ (rzzWord_legal j z hz)

private theorem inverse_resources {n cost : ℕ} (w : List (Instruction n))
    (hw : reflectionLegal (w.map interpret)) (hlen : w.length=cost) :
    reflectionLegal ((wordAdjoint w).map interpret) ∧ (wordAdjoint w).length=cost ∧
      QueryCount (reflectionCompile ((wordAdjoint w).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=cost := by
  refine ⟨?_,(wordAdjoint_length w).trans hlen,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hw
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,hlen]

theorem rxWord_inverse_resources {n : ℕ} (t : Fin n) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((wordAdjoint (rxWord t z)).map interpret) ∧
      (wordAdjoint (rxWord t z)).length=5 ∧
      QueryCount (reflectionCompile ((wordAdjoint (rxWord t z)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (rxWord t z)).map interpret))=5 :=
  inverse_resources _ (rxWord_legal t z hz) (rxWord_length t z)

theorem rzzWord_inverse_resources {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((wordAdjoint (rzzWord j z)).map interpret) ∧
      (wordAdjoint (rzzWord j z)).length=9 ∧
      QueryCount (reflectionCompile ((wordAdjoint (rzzWord j z)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (rzzWord j z)).map interpret))=9 :=
  inverse_resources _ (rzzWord_legal j z hz) (rzzWord_length j z)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensWord
