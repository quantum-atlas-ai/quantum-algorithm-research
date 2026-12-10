import QuantumAlgorithmResearch.DenseHistory.PredicatePauliSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PauliFinitePulseSequence
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual finite predicate-controlled Pauli words in one common register.
Each item retains its own rational time, source packet, controller precision
and guard. The ideal trajectory stays in the common initialization frame;
later actual unitaries propagate all earlier residuals, including flag and
source-work leakage. Neither reset nor commutation of actual words is used.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PredicatePauliPulseSequence

open Matrix TaylorFiniteInstructions
open scoped Classical Matrix.Norms.L2Operator

structure Pulse (k : ℕ) where
  time : ℚ
  precision : ℕ
  controlPrecision : ℕ
  guard : FinitePredicateControl.Guard k
  deriving DecidableEq, Repr

def demand (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) {k : ℕ} (p : Pulse k) : ℕ :=
  PredicatePauliSharedFrame.aux n R hRn p.time p.precision h J +
    PredicatePauliSharedFrame.oaa n R hRn p.time p.precision h J

def commonWork (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) {k : ℕ} : List (Pulse k) → ℕ
  | [] => 0
  | p::ps => max (demand n R hRn h J p) (commonWork n R hRn h J ps)

def Fits (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (P : ℕ) {k : ℕ} :
    List (Pulse k) → Prop
  | [] => True
  | p::ps => demand n R hRn h J p ≤ P ∧ Fits n R hRn h J P ps

theorem fits_mono (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P Q : ℕ) (hPQ : P ≤ Q) {k : ℕ} (ps : List (Pulse k)) :
    Fits n R hRn h J P ps → Fits n R hRn h J Q ps := by
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih => intro hp; exact ⟨hp.1.trans hPQ,ih hp.2⟩

theorem fits_commonWork (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) : Fits n R hRn h J (commonWork n R hRn h J ps) ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨Nat.le_max_left _ _,fits_mono n R hRn h J _ _ (Nat.le_max_right _ _) ps ih⟩

def instructionsAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (P : ℕ) {k : ℕ} :
    (ps : List (Pulse k)) → Fits n R hRn h J P ps → List (Instruction (P+n+k+2))
  | [], _ => []
  | p::ps, hp =>
    PredicatePauliSharedFrame.instructions n R hRn p.time p.precision p.controlPrecision
      h J P hp.1 p.guard ++ instructionsAt n R hRn h J P ps hp.2

def instructions (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) {k : ℕ}
    (ps : List (Pulse k)) : List (Instruction (commonWork n R hRn h J ps+n+k+2)) :=
  instructionsAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

noncomputable def targetProduct (n R : ℕ) (h J : ℕ → ℚ) {k : ℕ} :
    List (Pulse k) → Matrix (Reg n × Reg k) (Reg n × Reg k) ℂ
  | [] => 1
  | p::ps => targetProduct n R h J ps * PredicatePauliEvolution.target n R p.time h J p.guard

noncomputable def itemError (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (p : Pulse k) : ℝ :=
  1/(2:ℝ)^p.precision +
    4*(FiniteKnownControlWhole.rotationCount (FinitePredicateControl.prefixBody k
      (PredicatePauliEvolution.sourceWord n R hRn p.time p.precision h J)):ℝ)/
        (2:ℝ)^p.controlPrecision

noncomputable def errorBudget (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} : List (Pulse k) → ℝ
  | [] => 0
  | p::ps => itemError n R hRn h J p + errorBudget n R hRn h J ps

def gateBudget (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) {k : ℕ} :
    List (Pulse k) → ℕ
  | [] => 0
  | p::ps => 31*(PredicatePauliEvolution.sourceWord n R hRn p.time p.precision h J).length +
    2*p.guard.computeCost + gateBudget n R hRn h J ps

theorem instructionsAt_legal (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) {k : ℕ} (ps : List (Pulse k)) : ∀ hp : Fits n R hRn h J P ps,
    reflectionLegal ((instructionsAt n R hRn h J P ps hp).map interpret) := by
  induction ps with
  | nil => intro _ g hg; cases hg
  | cons p ps ih =>
    intro hp
    rw [instructionsAt,List.map_append,reflectionLegal_append]
    exact ⟨(PredicatePauliSharedFrame.resources n R hRn p.time p.precision p.controlPrecision
      h J P hp.1 p.guard).1,ih hp.2⟩

theorem instructionsAt_unitary (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) {k : ℕ} (ps : List (Pulse k)) (hp : Fits n R hRn h J P ps) :
    FiniteKnownControlWord.matrix (instructionsAt n R hRn h J P ps hp) ∈
      Matrix.unitaryGroup (Reg (P+n+k+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructionsAt_legal n R hRn h J P ps hp)

theorem targetProduct_unitary (n R : ℕ) (h J : ℕ → ℚ) {k : ℕ} (ps : List (Pulse k)) :
    targetProduct n R h J ps ∈ Matrix.unitaryGroup (Reg n × Reg k) ℂ := by
  induction ps with
  | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | cons p ps ih =>
    exact (Matrix.unitaryGroup _ ℂ).mul_mem ih
      (PredicatePauliEvolution.target_unitary n R p.time h J p.guard)

theorem output_errorAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) {k : ℕ} (ps : List (Pulse k)) : ∀ hp : Fits n R hRn h J P ps,
    ∀ Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k),
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructionsAt n R hRn h J P ps hp) *ᵥ
          (PredicatePauliSharedFrame.globalFrame P n k *ᵥ Ψ) -
        PredicatePauliSharedFrame.globalFrame P n k *ᵥ (targetProduct n R h J ps *ᵥ Ψ))‖ ≤
      errorBudget n R hRn h J ps * ‖toEuclidean_fromVec Ψ‖ := by
  induction ps with
  | nil => intro _ Ψ; simp [instructionsAt,FiniteKnownControlWord.matrix,
      reflectionProgramMatrix,targetProduct,errorBudget,toEuclidean_fromVec]
  | cons p ps ih =>
    intro hp Ψ
    rw [instructionsAt,FiniteKnownControlWord.matrix_append,targetProduct,errorBudget]
    exact PauliFinitePulseSequence.compose_output_error _ _ _ _ _
      (instructionsAt_unitary n R hRn h J P ps hp.2)
      (PredicatePauliEvolution.target_unitary n R p.time h J p.guard)
      (itemError n R hRn h J p) (errorBudget n R hRn h J ps)
      (PredicatePauliSharedFrame.output_error n R hRn p.time p.precision p.controlPrecision
        h J P hp.1 p.guard) (ih hp.2) Ψ

theorem output_error (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn h J ps) *ᵥ
          (PredicatePauliSharedFrame.globalFrame (commonWork n R hRn h J ps) n k *ᵥ Ψ) -
        PredicatePauliSharedFrame.globalFrame (commonWork n R hRn h J ps) n k *ᵥ
          (targetProduct n R h J ps *ᵥ Ψ))‖ ≤
      errorBudget n R hRn h J ps * ‖toEuclidean_fromVec Ψ‖ :=
  output_errorAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps) Ψ

theorem length_le (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) {k : ℕ} (ps : List (Pulse k)) : ∀ hp : Fits n R hRn h J P ps,
    (instructionsAt n R hRn h J P ps hp).length ≤ gateBudget n R hRn h J ps := by
  induction ps with
  | nil => intro _; exact Nat.le_refl _
  | cons p ps ih =>
    intro hp
    rw [instructionsAt,List.length_append,gateBudget,
      PredicatePauliSharedFrame.length_eq]
    exact Nat.add_le_add (PredicatePauliEvolution.instructions_length_le n R hRn
      p.time p.precision p.controlPrecision h J p.guard) (ih hp.2)

theorem resources (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) :
    reflectionLegal ((instructions n R hRn h J ps).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn h J ps).map interpret)) ≤
        gateBudget n R hRn h J ps := by
  refine ⟨instructionsAt_legal n R hRn h J _ ps (fits_commonWork n R hRn h J ps),
    queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact length_le n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) {k : ℕ}
    (ps : List (Pulse k)) : List (Instruction (commonWork n R hRn h J ps+n+k+2)) :=
  wordAdjoint (instructions n R hRn h J ps)

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) :
    reflectionLegal ((inverseInstructions n R hRn h J ps).map interpret) ∧
      (inverseInstructions n R hRn h J ps).length=(instructions n R hRn h J ps).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn h J ps).map interpret)) ≤
        gateBudget n R hRn h J ps := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn h J ps).1
  · have hh := (resources n R hRn h J ps).2.2
    simpa only [gateCount_reflectionCompile,List.length_map,inverseInstructions,
      wordAdjoint_length] using hh

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) :
    FiniteKnownControlWord.matrix (inverseInstructions n R hRn h J ps)=
      (FiniteKnownControlWord.matrix (instructions n R hRn h J ps))ᴴ :=
  FiniteKnownControlWord.matrix_wordAdjoint _ (resources n R hRn h J ps).1

theorem inverse_output_error (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    {k : ℕ} (ps : List (Pulse k)) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn h J ps) *ᵥ
          (PredicatePauliSharedFrame.globalFrame (commonWork n R hRn h J ps) n k *ᵥ Ψ) -
        PredicatePauliSharedFrame.globalFrame (commonWork n R hRn h J ps) n k *ᵥ
          ((targetProduct n R h J ps)ᴴ *ᵥ Ψ))‖ ≤
      errorBudget n R hRn h J ps * ‖toEuclidean_fromVec Ψ‖ := by
  rw [inverseInstructions,FiniteKnownControlWord.matrix_wordAdjoint _ (resources n R hRn h J ps).1]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (reflectionProgramMatrix_unitary _ (resources n R hRn h J ps).1)
    (targetProduct_unitary n R h J ps) _ (output_error n R hRn h J ps) Ψ

end QuantumAlgorithmResearch.DenseHistory.PredicatePauliPulseSequence
