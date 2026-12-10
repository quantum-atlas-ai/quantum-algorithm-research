import QuantumAlgorithmResearch.MultivarNorm.JointMemoryFilter
import Qatlib.Concepts.OperatorErrors.Robustness
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Frozen G34/G35 types, explicit memory, and nonempty-bank Born executions. -/
namespace Tests.MultivarNormMemory
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator Kronecker

-- Complete G34: the source supplies one original joint block only.
example : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Aux] [DecidableEq Aux]
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ)
    (F : J → Matrix Y X ℂ),
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemoryWork X Rin) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemoryWork X Fout) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved X Rin) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved X Fout) ∧
  (packingMemoryWork X Rin)ᴴ * packingMemorySaved X Rin = 0 ∧
  (packingMemoryWork X Fout)ᴴ * packingMemorySaved X Fout = 0 ∧
  Fintype.card (PackingMemoryAux Aux X) = (1 + Fintype.card X) * Fintype.card Aux ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  let V := packingMemoryRaw (Unit ⊕ X) U
  V ∈ Matrix.unitaryGroup (PackingMemoryAux Aux X × S) ℂ ∧
  (Matrix.kronecker (packingMemoryWork X Fout) (1 : Matrix S S ℂ))ᴴ * V *
    Matrix.kronecker (packingMemoryWork X Rin) (1 : Matrix S S ℂ) = packingJointBlock F A ∧
  (Matrix.kronecker (packingMemorySaved X Fout) (1 : Matrix S S ℂ))ᴴ * V *
    Matrix.kronecker (packingMemorySaved X Rin) (1 : Matrix S S ℂ) = 1 ∧
  V = Qatlib.Foundations.PureStateMath.BornBridge.relabelGate (Equiv.prodAssoc (Unit ⊕ X) Aux S).symm
    (parallelOracle (J := Unit ⊕ X) U) ∧
  Vᴴ = packingMemoryRaw (Unit ⊕ X) Uᴴ := packing_memory_banks

-- Complete G35: no supplied saved frames or additional identity corner premise.
example : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Aux] [DecidableEq Aux]
    (a : Matrix X Y ℂ) (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ)
    (H : List J → EuclideanSpace ℂ X) (q : NCPoly J) (degree : ℕ)
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ),
  (∀ j w, (packingTransition a F j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, degree ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, packingCollection c F j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout → ‖packingTransfer a (H []) c d‖ ≤ 1 →
  ∃ Dgate Pgate : Matrix (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X)
      (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X) ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  let cs := packingFeedbackWord (S := S) (packingMemoryWork X Rin)
    (packingMemorySaved X Rin) H degree Dgate Pgate
  let E := packingExternalFrame (S := S) (packingMemoryWork X Rin)
  let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ X) U)
  ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 2 * degree + 1 ∧
  adjointGateCount cs = 7 * degree + 2 ∧
  Fintype.card (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X) =
    2 * (1 + Fintype.card X) * Fintype.card Aux ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = (ncPolyEval A q) *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((ncPolyEval A q) *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState ((ncPolyEval A q) *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    ((ncPolyEval A q) *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := packing_memory_polynomial_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_memory_banks
#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_memory_polynomial_filter

-- State dimension zero still allocates the original work label.
example : Fintype.card (PackingMemoryAux (Fin 3) (Fin 0)) = 3 := by
  rw [packing_memory_dimension]
  decide

private abbrev RawAux := Unit ⊕ Unit
private abbrev MemAux := PackingMemoryAux RawAux Unit

-- Unlike the earlier constant-only boundary test, the saved bank is nonempty.
example : Fintype.card (MemAux ⊕ MemAux) = 8 := by decide
example : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved Unit (1 : Matrix RawAux RawAux ℂ)) :=
  packing_memory_saved_isometry _ (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])
example : (packingMemoryWork Unit (1 : Matrix RawAux RawAux ℂ))ᴴ *
    packingMemorySaved Unit (1 : Matrix RawAux RawAux ℂ) = 0 :=
  packing_memory_work_saved _ _

private noncomputable def constantWord {S : Type} [Fintype S] [DecidableEq S]
    (D P : Matrix (MemAux ⊕ MemAux) (MemAux ⊕ MemAux) ℂ) :=
  packingFeedbackWord (S := S) (packingMemoryWork Unit (1 : Matrix RawAux RawAux ℂ))
    (packingMemorySaved Unit (1 : Matrix RawAux RawAux ℂ))
    (fun _ : List Unit => (0 : EuclideanSpace ℂ Unit)) 0 D P

private theorem identity_specified {S : Type} [Fintype S] [DecidableEq S] :
    ((1 : Matrix RawAux RawAux ℂ) ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
      (1 : Matrix (RawAux × S) (RawAux × S) ℂ) *
      ((1 : Matrix RawAux RawAux ℂ) ⊗ₖ (1 : Matrix S S ℂ)) =
    packingJointBlock (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      (fun _ : Unit => (1 : Matrix S S ℂ)) := by
  simp only [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul]
  ext ⟨i,s⟩ ⟨j,t⟩
  cases i <;> cases j <;> simp [packingJointBlock, Matrix.one_apply]

private theorem constant_transfer_bound (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ‖packingTransfer (d • (1 : Matrix Unit Unit ℂ)) (0 : EuclideanSpace ℂ Unit)
      (fun _ : Unit => (0 : ℂ)) d‖ ≤ 1 := by
  have he : packingTransfer (d • (1 : Matrix Unit Unit ℂ)) (0 : EuclideanSpace ℂ Unit)
      (fun _ : Unit => (0 : ℂ)) d = d • (1 : Matrix RawAux RawAux ℂ) := by
    ext i j
    cases i <;> cases j <;> simp [packingTransfer]
  rw [he, norm_smul]
  have hi : ‖(1 : Matrix RawAux RawAux ℂ)‖ ≤ 1 := unitary_norm_le_one (by simp)
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg d)).trans (by simpa using hd)

private theorem constant_memory_execution (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ∃ D P : Matrix (MemAux ⊕ MemAux) (MemAux ⊕ MemAux) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S],
      let cs := constantWord (S := S) D P
      let E := packingExternalFrame (S := S) (packingMemoryWork Unit (1 : Matrix RawAux RawAux ℂ))
      let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ Unit)
        (1 : Matrix (RawAux × S) (RawAux × S) ℂ))
      adjointQueryCount cs = 1 ∧ adjointGateCount cs = 2 ∧
      ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
        postselectionVector (evaluate V cs) E E ψ = d • ψ ∧
        postselectionProbability (evaluate V cs) E E ψ =
          ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (d • ψ)‖ ^ 2 ∧
        postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (d • ψ) := by
  let F : Unit → Matrix Unit Unit ℂ := fun _ => 1
  let H : List Unit → EuclideanSpace ℂ Unit := fun _ => 0
  let q : NCPoly Unit := Finsupp.single [] d
  have hrec : ∀ j w, (packingTransition (d • (1 : Matrix Unit Unit ℂ)) F j).toEuclideanLin
      (H w) = H (j :: w) := by intro j w; simp [H]
  have htr : ∀ w, 0 ≤ w.length → H w = 0 := by intro w _; rfl
  have hnil : q [] = d := by simp [q]
  have hcoef : ∀ j w, q (j :: w) =
      ∑ x, packingCollection (fun _ : Unit => (0 : ℂ)) F j x * H w x := by
    intro j w
    simp [q, H]
  obtain ⟨D,P,h⟩ := packing_memory_polynomial_filter Unit Unit Unit RawAux
    (d • (1 : Matrix Unit Unit ℂ)) (fun _ => 0) d F H q 0 1 1 hrec htr hnil hcoef
    (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (constant_transfer_bound d hd)
  refine ⟨D,P,?_⟩
  intro S _ _
  obtain ⟨_,_,hq,hg,_,hb⟩ := h S (fun _ => 1) 1 (by simp) identity_specified
  refine ⟨hq,hg,?_⟩
  intro ψ
  have heval : ncPolyEval (fun _ : Unit => (1 : Matrix S S ℂ)) q = d • 1 := by
    simp [q, ncPolyEval, ncWordEval]
  obtain ⟨hv,hp,ho,_,_⟩ := hb ψ
  have hpieces := And.intro hv (And.intro hp ho)
  simpa only [heval, Matrix.smul_mulVec, Matrix.one_mulVec, constantWord, H] using hpieces

-- Half amplitude, not half probability: the same actual word succeeds with 1/4.
example : ∃ D P : Matrix (MemAux ⊕ MemAux) (MemAux ⊕ MemAux) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (ψ : Qatlib.Foundations.PureStateMath.QState S),
      Qatlib.Foundations.PureStateMath.Normalized ψ →
      let E := packingExternalFrame (S := S) (packingMemoryWork Unit (1 : Matrix RawAux RawAux ℂ))
      let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ Unit)
        (1 : Matrix (RawAux × S) (RawAux × S) ℂ))
      postselectionProbability (evaluate V (constantWord D P)) E E ψ = 1 / 4 := by
  obtain ⟨D,P,h⟩ := constant_memory_execution (1 / 2) (by norm_num)
  refine ⟨D,P,?_⟩
  intro S _ _ ψ hψ
  dsimp only
  have hp := ((h S).2.2 ψ).2.1
  rw [hp]
  have hs : Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((1 / 2 : ℂ) • ψ) =
      (1 / 2 : ℂ) • Qatlib.Concepts.BlockEncoding.Postselection.stateVector ψ := rfl
  rw [hs, norm_smul, (Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm ψ).mp hψ]
  norm_num

-- Zero amplitude has zero mass and no conditional output on every physical input.
example : ∃ D P : Matrix (MemAux ⊕ MemAux) (MemAux ⊕ MemAux) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (ψ : Qatlib.Foundations.PureStateMath.QState S),
      let E := packingExternalFrame (S := S) (packingMemoryWork Unit (1 : Matrix RawAux RawAux ℂ))
      let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ Unit)
        (1 : Matrix (RawAux × S) (RawAux × S) ℂ))
      postselectionProbability (evaluate V (constantWord D P)) E E ψ = 0 ∧
      postselectionOutput (evaluate V (constantWord D P)) E E ψ = none := by
  obtain ⟨D,P,h⟩ := constant_memory_execution 0 (by simp)
  refine ⟨D,P,?_⟩
  intro S _ _ ψ
  dsimp only
  have hp := (h S).2.2 ψ
  constructor
  · rw [hp.2.1, zero_smul]
    simp [Qatlib.Concepts.BlockEncoding.Postselection.stateVector]
  · rw [hp.2.2, zero_smul]
    simp [Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, Qatlib.Foundations.PureStateMath.BornProb]

-- Empty signal space does not erase syntactically executed original queries.
example : ∃ D P : Matrix (MemAux ⊕ MemAux) (MemAux ⊕ MemAux) ℂ,
    adjointQueryCount (constantWord (S := Fin 0) D P) = 1 ∧
    adjointGateCount (constantWord (S := Fin 0) D P) = 2 := by
  obtain ⟨D,P,h⟩ := constant_memory_execution 0 (by simp)
  exact ⟨D,P,(h (Fin 0)).1,(h (Fin 0)).2.1⟩

-- Both memory labels receive U, including the false label; inverse is genuinely U†.
example : packingMemoryRaw Bool (fun _ _ : Unit × Unit => Complex.I)
    ((false,()),()) ((false,()),()) = Complex.I := by
  simp [packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight]
example : packingMemoryRaw Bool (fun _ _ : Unit × Unit => Complex.I)
    ((false,()),()) ((true,()),()) = 0 := by simp [packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight]
example : (packingMemoryRaw Bool (fun _ _ : Unit × Unit => Complex.I))ᴴ
    ((false,()),()) ((false,()),()) = -Complex.I := by
  simp [packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight, Matrix.conjTranspose_apply]

end Tests.MultivarNormMemory
