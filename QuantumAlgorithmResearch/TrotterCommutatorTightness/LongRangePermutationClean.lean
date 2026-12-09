import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeDoubledGlobalSimulation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel

/-! The actual wire-permutation matrix transports a zero-filled input to the
permuted site map. Fin2 gate matrices are relabelled once to Boolean physical
rows, while logical columns keep the original Fin2 convention. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I P : Type*}

def boolQubitPermutationMatrix (π : Equiv.Perm P) :
    Matrix (P → Bool) (P → Bool) ℂ :=
  fun p q => if p ∘ π = q then 1 else 0

/-- Transport of the actual zero-filled basis configuration. -/
theorem globalCleanBits_permutation (π : Equiv.Perm P) (ι : I → P)
    (hι : Function.Injective ι) (x : I → Bool) :
    globalCleanBits (π ∘ ι) x ∘ π = globalCleanBits ι x := by
  funext p
  by_cases hp : ∃ i, ι i=p
  · obtain ⟨i,rfl⟩ := hp
    exact (globalCleanBits_data (π ∘ ι) (π.injective.comp hι) x i).trans
      (globalCleanBits_data ι hι x i).symm
  · have hp' : ¬ ∃ i, (π ∘ ι) i=π p := by
      rintro ⟨i,hi⟩
      exact hp ⟨i,π.injective hi⟩
    exact (globalCleanBits_aux (π ∘ ι) x (π p) hp').trans
      (globalCleanBits_aux ι x p hp).symm

variable [Fintype P] [DecidableEq P]

theorem boolQubitPermutationMatrix_cleanInput (π : Equiv.Perm P)
    (ι : I → P) (hι : Function.Injective ι) :
    boolQubitPermutationMatrix π * globalCleanInput ι =
      globalCleanInput (π ∘ ι) := by
  ext p x
  have he : p ∘ π = globalCleanBits ι x ↔ p=globalCleanBits (π ∘ ι) x := by
    constructor
    · intro h
      funext z
      obtain ⟨w,rfl⟩ := π.surjective z
      exact (congrFun h w).trans
        (congrFun (globalCleanBits_permutation π ι hι x) w).symm
    · rintro rfl
      exact globalCleanBits_permutation π ι hι x
  simp only [Matrix.mul_apply,boolQubitPermutationMatrix,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,globalCleanInput,he]
  split_ifs <;> rfl

/-- This is one ordinary configuration relabelling, not a change of wires. -/
def physicalFin2BoolRelabel (M : Matrix (P → Fin 2) (P → Fin 2) ℂ) :
    Matrix (P → Bool) (P → Bool) ℂ :=
  relabelGate (latticeFin2BoolEquiv P) M

theorem physicalFin2BoolRelabel_qubitPermMatrix (π : Equiv.Perm P) :
    physicalFin2BoolRelabel (qubitPermMatrix π)=boolQubitPermutationMatrix π := by
  ext p q
  have he : (latticeFin2BoolEquiv P).symm p ∘ π =
      (latticeFin2BoolEquiv P).symm q ↔ p ∘ π=q := by
    constructor
    · intro h
      funext z
      exact boolEquivFin2.injective (congrFun h z)
    · intro h
      funext z
      exact congrArg boolEquivFin2 (congrFun h z)
  simp only [physicalFin2BoolRelabel,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,qubitPermMatrix,boolQubitPermutationMatrix,he]
  split_ifs <;> rfl

theorem physicalFin2BoolRelabel_mul
    (M N : Matrix (P → Fin 2) (P → Fin 2) ℂ) :
    physicalFin2BoolRelabel (M*N)=
      physicalFin2BoolRelabel M*physicalFin2BoolRelabel N :=
  by
  simpa only [physicalFin2BoolRelabel] using!
    (Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul (latticeFin2BoolEquiv P) M N)

omit [DecidableEq P] in
theorem physicalFin2BoolRelabel_one :
    physicalFin2BoolRelabel (1 : Matrix (P → Fin 2) (P → Fin 2) ℂ)=1 := by
  simp [physicalFin2BoolRelabel,relabelGate]

omit [Fintype P] [DecidableEq P] in
theorem physicalFin2BoolRelabel_conjTranspose
    (M : Matrix (P → Fin 2) (P → Fin 2) ℂ) :
    physicalFin2BoolRelabel Mᴴ=(physicalFin2BoolRelabel M)ᴴ := by
  rfl

theorem physicalFin2BoolRelabel_unitary
    (M : Matrix (P → Fin 2) (P → Fin 2) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (P → Fin 2) ℂ) :
    physicalFin2BoolRelabel M ∈ Matrix.unitaryGroup (P → Bool) ℂ :=
  (relabelGate_mem_unitaryGroup (latticeFin2BoolEquiv P) M).2 hM

/-- Original Fin2 logical columns, with the same Boolean zero-filled rows. -/
def cleanFin2Input (ι : I → P) : Matrix (P → Bool) (I → Fin 2) ℂ :=
  fun p x => globalCleanInput ι p (latticeFin2BoolEquiv I x)

theorem boolQubitPermutationMatrix_cleanFin2Input (π : Equiv.Perm P)
    (ι : I → P) (hι : Function.Injective ι) :
    boolQubitPermutationMatrix π * cleanFin2Input ι =
      cleanFin2Input (π ∘ ι) := by
  ext p x
  have h := congrFun (congrFun (boolQubitPermutationMatrix_cleanInput π ι hι) p)
    (latticeFin2BoolEquiv I x)
  simpa only [Matrix.mul_apply,cleanFin2Input] using h

theorem cleanFin2Input_doubledSite (d L : ℕ) :
    cleanFin2Input (doubledSite (d := d) (L := L))=doubledCleanInput d L := by
  ext p x
  simp only [cleanFin2Input,globalCleanInput,doubledCleanInput,doubledCleanConfig]
  split_ifs <;> rfl

theorem physicalFin2BoolRelabel_qubitPermMatrix_cleanFin2Input
    (π : Equiv.Perm P) (ι : I → P) (hι : Function.Injective ι) :
    physicalFin2BoolRelabel (qubitPermMatrix π) * cleanFin2Input ι =
      cleanFin2Input (π ∘ ι) := by
  rw [physicalFin2BoolRelabel_qubitPermMatrix]
  exact boolQubitPermutationMatrix_cleanFin2Input π ι hι

#print axioms boolQubitPermutationMatrix
#print axioms globalCleanBits_permutation
#print axioms boolQubitPermutationMatrix_cleanInput
#print axioms physicalFin2BoolRelabel
#print axioms physicalFin2BoolRelabel_qubitPermMatrix
#print axioms physicalFin2BoolRelabel_mul
#print axioms physicalFin2BoolRelabel_one
#print axioms physicalFin2BoolRelabel_conjTranspose
#print axioms physicalFin2BoolRelabel_unitary
#print axioms cleanFin2Input
#print axioms boolQubitPermutationMatrix_cleanFin2Input
#print axioms cleanFin2Input_doubledSite
#print axioms physicalFin2BoolRelabel_qubitPermMatrix_cleanFin2Input
end TrotterLongRangeResearch
