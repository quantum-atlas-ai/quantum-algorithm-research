import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPartialWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceRepeat
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The height-zero source uses its actual preimage-copy and image/scanner
word, followed by the paid old/output SWAP. There is no count array, TREE,
measurement, or inverse-permutation access oracle. Exactness holds on the
encoded source subspace with clean work; padding and dirty work are outside
that contract. The same word and all physical output rows occur in the raw
finite-reference channel identity. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonWord
set_option autoImplicit false
open Matrix GrandDAGScan FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker

variable {n m L : ℕ} {S : CouplingSource (Fin n)}
variable (image : GrandDAGBlock (m+0) (Fin m)) (pre : Preimage m 0 0)
variable (e : GrandDAGWord.Wires m 0 0 pre.nodes (block image pre).nodes ↪ Fin L)

/-- Both Boolean directions and the three-CX return are actual paid words. -/
def word : List FiniteGateCode :=
  GrandDAGWord.code image pre e ++ GrandReturned.swapWord e

/-- Fixed outside background, encoded old/source bank, and clean output/work. -/
noncomputable def inputBasis (bg : Reg L) (a : Fin n) : Reg L :=
  GrandDAGWord.state e bg (bits m a.val)
    (fun _ => false) (fun _ => false) (fun _ => false)

noncomputable def inputFrame (bg : Reg L) : Matrix (Fin (2^L)) (Fin n) ℂ :=
  GrandObserved.address (fun a => bitVecEquiv L (inputBasis image pre e bg a))

theorem inputBasis_injective (bg : Reg L) (hN : n ≤ 2^m) :
    Function.Injective (inputBasis (n:=n) image pre e bg) := by
  intro a b hab
  have hf := GrandDAGWord.before_injective (n:=n) (κ:=1) image pre e bg hN
    (by norm_num : 1 ≤ 2^0)
  have hz : bits 0 0 = (fun _ : Fin 0 => false) := by
    funext i
    exact Fin.elim0 i
  have hh : GrandDAGWord.beforeBasis image pre e bg a ((0 : Fin 1),(0 : Fin (2^0))) =
      GrandDAGWord.beforeBasis image pre e bg b ((0 : Fin 1),(0 : Fin (2^0))) := by
    simpa only [GrandDAGWord.beforeBasis,inputBasis,Fin.val_zero,hz] using hab
  exact congrArg Prod.fst (@hf (a,(0,0)) (b,(0,0)) hh)

theorem inputFrame_gram (bg : Reg L) (hN : n ≤ 2^m) :
    (inputFrame (n:=n) image pre e bg).conjTranspose * inputFrame (n:=n) image pre e bg = 1 := by
  have hf : Function.Injective (fun a : Fin n => bitVecEquiv L (inputBasis image pre e bg a)) :=
    (bitVecEquiv L).injective.comp (inputBasis_injective image pre e bg hN)
  ext a b
  simp [inputFrame,GrandObserved.address,Matrix.mul_apply,Matrix.conjTranspose_apply,
    hf.eq_iff,Matrix.one_apply,eq_comm]

theorem resources :
    finiteWordLegal L (word image pre e) = true ∧
      QueryCount (finiteCodeCircuit L (word image pre e)) = 0 ∧
      GateCount (finiteCodeCircuit L (word image pre e)) = (word image pre e).length ∧
      (word image pre e).length ≤ 30*(pre.nodes+(block image pre).nodes)+5*m := by
  have hc := GrandDAGWord.resources image pre e
  have hs := GrandReturned.swapWord_legal e
  refine ⟨?_,(finiteCodeCircuit_counts L _).1,(finiteCodeCircuit_counts L _).2,?_⟩
  · simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨hc.1,hs⟩
  · rw [word,List.length_append,GrandReturned.swapWord_length]
    have h := hc.2.2.2
    omega

theorem program_wellFormed :
    observedWellFormed (labelPrepend (N:=L) (word image pre e) (.halt false)) :=
  labelPrepend_wellFormed _ _ (resources image pre e).1 True.intro

/-- The actual syntax has no measurement branches or hidden query charges. -/
theorem path_resources :
    ∀ ψ t, t ∈ observedTraces 1 (labelPrepend (N:=L) (word image pre e) (.halt false)) ψ →
      t.queries=0 ∧ t.gates=(word image pre e).length ∧ t.measurements=0 := by
  intro ψ t ht
  rw [labelPrepend_traces] at ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  simp only [observedTraces,List.mem_singleton] at hs
  subst s
  simp

variable (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
variable (hMatch : MatchesLookup G P.lookup image pre)
include hMatch

/-- The abstract inverse names a proved returned slot. The executed word
obtains that value through the supplied and paid preimage DAG. -/
theorem basis (bg : Reg L) (a : Fin n) :
    ApplyGate (finiteCodeWordMatrix L (word image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e bg a)) =
      Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e bg ((GrandSingletonSource.imageEquiv G P).symm a)) := by
  have hc := GrandDAGWord.basis_source_partial image pre G P.toPartialGrandSlots hMatch
    e bg a 0 0 ((GrandSingletonSource.imageEquiv G P).symm a)
    (GrandSingletonSource.lookup_inverse G P a)
  have hz : bits 0 0 = (fun _ : Fin 0 => false) := by
    funext i
    exact Fin.elim0 i
  have hcopy : ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e bg a)) =
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun _ => false) (fun _ => false)
        (fun _ => false) (bits m ((GrandSingletonSource.imageEquiv G P).symm a).val)) := by
    simpa only [inputBasis,Fin.val_zero,hz] using hc
  rw [word,finiteWordMatrix_append,applyGate_mul,hcopy]
  exact GrandReturned.swapWord_basis e bg (fun _ => false)
    (bits m ((GrandSingletonSource.imageEquiv G P).symm a).val)
    (fun _ => false) (fun _ => false)

/-- Input is the forward image; the physical output is its old preimage. -/
theorem basis_image (bg : Reg L) (x : Fin n) :
    ApplyGate (finiteCodeWordMatrix L (word image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e bg (G.image 0 x))) =
      Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e bg x) := by
  simpa only [GrandSingletonSource.inverse_image] using
    basis image pre e G P hMatch bg (G.image 0 x)

/-- Arbitrary complex amplitudes and coherent outside backgrounds retain
their full phase. Each term starts with the stated clean work banks. -/
theorem coherent (T : Type) [Fintype T] (bg : T → Reg L)
    (amplitude : T → ℂ) (a : T → Fin n) :
    ApplyGate (finiteCodeWordMatrix L (word image pre e))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e (bg t) (a t))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (inputBasis image pre e (bg t)
        ((GrandSingletonSource.imageEquiv G P).symm (a t))) := by
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v) (basis image pre e G P hMatch (bg t) (a t))

/-- Same physical word, same encoded source bank, and the original Kraus
matrix. No decoder, postselection, or approximate-state premise is supplied. -/
theorem intertwine (π : StationaryLaw S) (bg : Reg L) :
    relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e)) *
        inputFrame (n:=n) image pre e bg =
      inputFrame (n:=n) image pre e bg * seedKraus G π 0 := by
  ext v a
  have he (x : Fin n) : G.image 0 x=a ↔ x=(GrandSingletonSource.imageEquiv G P).symm a :=
    (GrandSingletonSource.imageEquiv G P).apply_eq_iff_eq_symm_apply
  have hcol : (inputFrame (n:=n) image pre e bg * seedKraus G π 0) v a =
      inputFrame (n:=n) image pre e bg v ((GrandSingletonSource.imageEquiv G P).symm a) := by
    simp only [Matrix.mul_apply,GrandSingletonSource.seedKraus_entry G P π,he,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hcol]
  have h := congrFun (basis image pre e G P hMatch bg a) ((bitVecEquiv L).symm v)
  change (∑ z : Fin (2^L),
      (finiteCodeWordMatrix L (word image pre e)) ((bitVecEquiv L).symm v)
        ((bitVecEquiv L).symm z) *
        (if z=bitVecEquiv L (inputBasis image pre e bg a) then (1:ℂ) else 0)) = _
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.symm_apply_apply,ApplyGate,mulVec_ket_apply,Qatlib.Foundations.PureStateMath.Ket,inputFrame,
    GrandObserved.address,Equiv.symm_apply_eq] using h

/-- Exact same-bank original channel on every raw complex finite-reference
input, including reference dimension zero. The rejecting halt leaf is included
in the existing leaf sum; no success projection is applied. -/
theorem raw_reference (π : StationaryLaw S) (bg : Reg L) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E := inputFrame (n:=n) image pre e bg ⊗ₖ (1 : Operator q)
    tensorLeft (labelQuantumMap (labelPrepend (N:=L) (word image pre e) (.halt false)))
        (E*X*E.conjTranspose) =
      E*tensorLeft (weightedMap S π) X*E.conjTranspose := by
  dsimp only
  let V := relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e))
  let I := inputFrame (n:=n) image pre e bg
  let U := seedKraus G π 0
  have hm : labelQuantumMap (labelPrepend (N:=L) (word image pre e) (.halt false)) =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch V := by
    apply LinearMap.ext
    intro A
    simp only [labelQuantumMap_prepend,labelQuantumMap_halt,conjBranch_apply,V]
  have hu : weightedMap S π = Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch U := by
    apply LinearMap.ext
    intro A
    exact GrandSingletonSource.weightedMap_conjugate G π A
  rw [hm,hu,tensorLeft_conjBranch,tensorLeft_conjBranch]
  have hk : (V ⊗ₖ (1 : Operator q))*(I ⊗ₖ (1 : Operator q)) =
      (I ⊗ₖ (1 : Operator q))*(U ⊗ₖ (1 : Operator q)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact congrArg (fun M => M ⊗ₖ (1 : Operator q)) (intertwine image pre e G P hMatch π bg)
  change (V ⊗ₖ (1 : Operator q))*((I ⊗ₖ (1 : Operator q))*X*
      (I ⊗ₖ (1 : Operator q)).conjTranspose)*(V ⊗ₖ (1 : Operator q)).conjTranspose =
    (I ⊗ₖ (1 : Operator q))*((U ⊗ₖ (1 : Operator q))*X*
      (U ⊗ₖ (1 : Operator q)).conjTranspose)*(I ⊗ₖ (1 : Operator q)).conjTranspose
  calc
    _ = ((V ⊗ₖ (1 : Operator q))*(I ⊗ₖ (1 : Operator q)))*X*
        ((V ⊗ₖ (1 : Operator q))*(I ⊗ₖ (1 : Operator q))).conjTranspose := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = ((I ⊗ₖ (1 : Operator q))*(U ⊗ₖ (1 : Operator q)))*X*
        ((I ⊗ₖ (1 : Operator q))*(U ⊗ₖ (1 : Operator q))).conjTranspose := by rw [hk]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonWord
