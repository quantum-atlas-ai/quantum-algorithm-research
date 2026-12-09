import QuantumAlgorithmResearch.DenseHistory.PauliFiniteSharedFrame
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
A finite sequence of actual rational-input Pauli evolution words sharing
one real work pool and the original n data wires. Each item has its own
time, precision, packet, kappa, preparation precision and local layout.
The pool is the finite maximum of those actual auxiliary-plus-OAA demands.
All words are really renamed by PauliFiniteSharedFrame.pauliInstructions
and concatenated in their original order. No routing matrix is executed.

The full output estimate uses actual unitary propagation of every earlier
leakage vector. Only the ideal comparison trajectory remains in the common
zero frame. Neither exact physical reset nor commutation of actual words
is assumed. The target is the ordered product of evolutions of the same
unrounded originalCut, with a sum of the actual per-item error budgets.

The empty sequence has pool zero and an empty actual instruction word.
Zero-time items are retained; no zero-time or zero-width optimization is
claimed. This is an unconditional sequence of fixed finite evolutions,
not a coherent clock-controlled pulse consumer or a complete signal.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFinitePulseSequence

open Matrix TaylorFiniteInstructions
open PauliFiniteSharedFrame PauliFiniteZeroFrame
open scoped Classical BigOperators Matrix.Norms.L2Operator

structure Pulse where
  time : ℚ
  precision : ℕ
  deriving DecidableEq, Repr

/-- The actual local layout is produced separately for every item. -/
def demand (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (p : Pulse) : ℕ :=
  pauliAux n R hRn p.time p.precision h J +
    pauliWork n R hRn p.time p.precision h J

def commonWork (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) : List Pulse → ℕ
  | [] => 0
  | p::ps => max (demand n R hRn h J p) (commonWork n R hRn h J ps)

/-- A purely finite address bound, not a source-action or reset premise. -/
def Fits (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (P : ℕ) : List Pulse → Prop
  | [] => True
  | p::ps => demand n R hRn h J p ≤ P ∧ Fits n R hRn h J P ps

theorem fits_mono (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P Q : ℕ) (hPQ : P ≤ Q) (ps : List Pulse) :
    Fits n R hRn h J P ps → Fits n R hRn h J Q ps := by
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih =>
    intro hp
    exact ⟨hp.1.trans hPQ,ih hp.2⟩

theorem fits_commonWork (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    Fits n R hRn h J (commonWork n R hRn h J ps) ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨Nat.le_max_left _ _,fits_mono n R hRn h J _ _ (Nat.le_max_right _ _) ps ih⟩

/-- Same chosen global layout for the entire recursive concatenation. -/
def instructionsAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (P : ℕ) :
    (ps : List Pulse) → Fits n R hRn h J P ps → List (Instruction (P+n))
  | [], _ => []
  | p::ps, hp =>
      pauliInstructions n R hRn p.time p.precision h J P hp.1 ++
        instructionsAt n R hRn h J P ps hp.2

/-- The finite actual word list, in the same chosen global register. Empty
individual words, when the original producer emits one, are also retained. -/
def wordsAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (P : ℕ) :
    (ps : List Pulse) → Fits n R hRn h J P ps → List (List (Instruction (P+n)))
  | [], _ => []
  | p::ps, hp =>
      pauliInstructions n R hRn p.time p.precision h J P hp.1 ::
        wordsAt n R hRn h J P ps hp.2

theorem wordsAt_length (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) : ∀ hp : Fits n R hRn h J P ps,
    (wordsAt n R hRn h J P ps hp).length=ps.length := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih => intro hp; simp only [wordsAt,List.length_cons,ih hp.2]

theorem flatten_wordsAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) : ∀ hp : Fits n R hRn h J P ps,
    (wordsAt n R hRn h J P ps hp).flatten=instructionsAt n R hRn h J P ps hp := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih => intro hp; simp only [wordsAt,List.flatten_cons,ih hp.2,instructionsAt]

/-- No caller layout certificate is needed by the actual finite producer. -/
def instructions (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    List (Instruction (commonWork n R hRn h J ps+n)) :=
  instructionsAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

def words (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    List (List (Instruction (commonWork n R hRn h J ps+n))) :=
  wordsAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

theorem words_length (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    (words n R hRn h J ps).length=ps.length :=
  wordsAt_length n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

theorem instructions_eq_flatten_words (n R : ℕ) (hRn : R ≤ n)
    (h J : ℕ → ℚ) (ps : List Pulse) :
    instructions n R hRn h J ps=(words n R hRn h J ps).flatten :=
  (flatten_wordsAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps)).symm

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    List (Instruction (commonWork n R hRn h J ps+n)) :=
  wordAdjoint (instructions n R hRn h J ps)

/-- Ordered ideal product: the list head acts first. All targets use the same
unrounded originalCut, even though the actual packets and layouts differ. -/
noncomputable def targetProduct (n R : ℕ) (h J : ℕ → ℚ) :
    List Pulse → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | p::ps => targetProduct n R h J ps * target n R p.time h J

noncomputable def errorBudget : List Pulse → ℝ
  | [] => 0
  | p::ps => 1/(2 : ℝ)^p.precision + errorBudget ps

theorem errorBudget_eq_sum (ps : List Pulse) :
    errorBudget ps=(ps.map (fun p => 1/(2 : ℝ)^p.precision)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [errorBudget,List.map_cons,List.sum_cons,ih]

/-- The ledger is the sum of the original fully expanded source charges. -/
noncomputable def gateBudget (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) : List Pulse → ℕ
  | [] => 0
  | p::ps =>
      adjointGateCount (TaylorQueryInstructions.compile
        (PauliFiniteInputEvolution.instructions n R hRn p.time p.precision h J)) +
        gateBudget n R hRn h J ps

theorem instructionsAt_legal (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) :
    ∀ hp : Fits n R hRn h J P ps,
      reflectionLegal ((instructionsAt n R hRn h J P ps hp).map interpret) := by
  induction ps with
  | nil => intro _ a ha; cases ha
  | cons p ps ih =>
    intro hp
    rw [instructionsAt,List.map_append,reflectionLegal_append]
    exact ⟨(pauli_resources n R hRn p.time p.precision h J P hp.1).1,ih hp.2⟩

theorem instructionsAt_unitary (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) (hp : Fits n R hRn h J P ps) :
    matrix (instructionsAt n R hRn h J P ps hp) ∈ Matrix.unitaryGroup (Reg (P+n)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructionsAt_legal n R hRn h J P ps hp)

theorem instructionsAt_matrix_cons (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (p : Pulse) (ps : List Pulse) (hp : Fits n R hRn h J P (p::ps)) :
    matrix (instructionsAt n R hRn h J P (p::ps) hp)=
      matrix (instructionsAt n R hRn h J P ps hp.2) *
        matrix (pauliInstructions n R hRn p.time p.precision h J P hp.1) := by
  simp only [instructionsAt,matrix,List.map_append,reflectionProgramMatrix_append]

theorem targetProduct_unitary (n R : ℕ) (h J : ℕ → ℚ) (ps : List Pulse) :
    targetProduct n R h J ps ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  induction ps with
  | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | cons p ps ih =>
    exact (Matrix.unitaryGroup _ ℂ).mul_mem ih (target_unitary n R p.time h J)

private theorem item_length (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (p : Pulse) (hp : demand n R hRn h J p ≤ P) :
    (pauliInstructions n R hRn p.time p.precision h J P hp).length =
      adjointGateCount (TaylorQueryInstructions.compile
        (PauliFiniteInputEvolution.instructions n R hRn p.time p.precision h J)) := by
  have hh := (pauli_resources n R hRn p.time p.precision h J P hp).2.2
  simpa only [gateCount_reflectionCompile,List.length_map] using hh

theorem instructionsAt_length (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) :
    ∀ hp : Fits n R hRn h J P ps,
      (instructionsAt n R hRn h J P ps hp).length=gateBudget n R hRn h J ps := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hp
    rw [instructionsAt,List.length_append,gateBudget,item_length,ih hp.2]

/-- Full-output composition. The later actual unitary propagates the whole
earlier residual, including leakage outside the ideal frame. This generic
algebra is instantiated below by actual Pauli producers and their theorems. -/
theorem compose_output_error {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (A0 A1 : Matrix O O ℂ) (F : Matrix O I ℂ)
    (U0 U1 : Matrix I I ℂ) (hA1 : A1 ∈ Matrix.unitaryGroup O ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ) (ε0 ε1 : ℝ)
    (h0 : ∀ ψ, ‖toEuclidean_fromVec (A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))‖ ≤
      ε0*‖toEuclidean_fromVec ψ‖)
    (h1 : ∀ ψ, ‖toEuclidean_fromVec (A1*ᵥ(F*ᵥψ)-F*ᵥ(U1*ᵥψ))‖ ≤
      ε1*‖toEuclidean_fromVec ψ‖) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec ((A1*A0)*ᵥ(F*ᵥψ)-F*ᵥ((U1*U0)*ᵥψ))‖ ≤
      (ε0+ε1)*‖toEuclidean_fromVec ψ‖ := by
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
    _ = ‖toEuclidean_fromVec (A0*ᵥ(F*ᵥψ)-F*ᵥ(U0*ᵥψ))‖+
        ‖toEuclidean_fromVec (A1*ᵥ(F*ᵥ(U0*ᵥψ))-F*ᵥ(U1*ᵥ(U0*ᵥψ)))‖ := by rw [hp]
    _ ≤ ε0*‖toEuclidean_fromVec ψ‖+ε1*‖toEuclidean_fromVec (U0*ᵥψ)‖ :=
      add_le_add (h0 ψ) (h1 (U0*ᵥψ))
    _ = (ε0+ε1)*‖toEuclidean_fromVec ψ‖ := by rw [hu]; ring

/-- Actual Pauli instantiation at every list step. Fits is solely a finite
wire bound; no source/corner/action/reset law is supplied by the caller. -/
theorem output_errorAt (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (P : ℕ) (ps : List Pulse) :
    ∀ hp : Fits n R hRn h J P ps, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      ‖toEuclidean_fromVec
        (matrix (instructionsAt n R hRn h J P ps hp)*ᵥ(zeroFrame P n 0*ᵥψ)-
          zeroFrame P n 0*ᵥ(targetProduct n R h J ps*ᵥψ))‖ ≤
        errorBudget ps*‖toEuclidean_fromVec ψ‖ := by
  induction ps with
  | nil =>
    intro _ ψ
    simp [instructionsAt,matrix,reflectionProgramMatrix,targetProduct,errorBudget,
      toEuclidean_fromVec]
  | cons p ps ih =>
    intro hp ψ
    rw [instructionsAt_matrix_cons,targetProduct,errorBudget]
    exact compose_output_error _ _ _ _ _
      (instructionsAt_unitary n R hRn h J P ps hp.2)
      (target_unitary n R p.time h J)
      (1/(2 : ℝ)^p.precision) (errorBudget ps)
      (pauli_output_error n R hRn p.time p.precision h J P hp.1)
      (ih hp.2) ψ

/-- The outer consumer closes every placement bound by the actual finite max. -/
theorem output_error (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ)
    (ps : List Pulse) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (matrix (instructions n R hRn h J ps)*ᵥ
          (zeroFrame (commonWork n R hRn h J ps) n 0*ᵥψ)-
        zeroFrame (commonWork n R hRn h J ps) n 0*ᵥ(targetProduct n R h J ps*ᵥψ))‖ ≤
      errorBudget ps*‖toEuclidean_fromVec ψ‖ :=
  output_errorAt n R hRn h J _ ps (fits_commonWork n R hRn h J ps) ψ

theorem resources (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    reflectionLegal ((instructions n R hRn h J ps).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn h J ps).map interpret))=
        gateBudget n R hRn h J ps := by
  refine ⟨instructionsAt_legal n R hRn h J _ ps (fits_commonWork n R hRn h J ps),
    queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact instructionsAt_length n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

theorem instructions_unitary (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    matrix (instructions n R hRn h J ps) ∈
      Matrix.unitaryGroup (Reg (commonWork n R hRn h J ps+n)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources n R hRn h J ps).1

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    reflectionLegal ((inverseInstructions n R hRn h J ps).map interpret) ∧
      (inverseInstructions n R hRn h J ps).length=(instructions n R hRn h J ps).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn h J ps).map interpret))=
        gateBudget n R hRn h J ps := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn h J ps).1
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length]
    exact instructionsAt_length n R hRn h J _ ps (fits_commonWork n R hRn h J ps)

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) (ps : List Pulse) :
    matrix (inverseInstructions n R hRn h J ps)=(matrix (instructions n R hRn h J ps))ᴴ := by
  simpa only [inverseInstructions,matrix,interpret_wordAdjoint] using
    reflectionAdjoint_matrix ((instructions n R hRn h J ps).map interpret)
      (resources n R hRn h J ps).1

theorem commonWork_nil (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) :
    commonWork n R hRn h J []=0 := rfl

theorem instructions_nil (n R : ℕ) (hRn : R ≤ n) (h J : ℕ → ℚ) :
    instructions n R hRn h J []=[] := rfl

theorem targetProduct_nil (n R : ℕ) (h J : ℕ → ℚ) :
    targetProduct n R h J []=1 := rfl

end QuantumAlgorithmResearch.DenseHistory.PauliFinitePulseSequence
