import QuantumAlgorithmResearch.DenseHistory.PaidAEProgram
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Exact identification of PaidAEProgram's proof-side target with the retained
Frozen counted AE circuit.  This file does not create another producer: the
actual finite instructions remain exactly PaidAEProgram.instructions.  Its
only matrix interpretation uses the same finite Aword, its full zero seed,
and the physical readout event old[r] = false.

The counter coordinate is changed by bitVecEquiv, without an additional bit
reversal.  PaidAEThreshold.predicate already incorporates that convention.
The mark is negative on the false-readout sector, and the final Fourier is
the adjoint of the initial Fourier.  The list theorem keeps chronological
execution and applies to arbitrary joint counter/flag/old-register states.

The final actual-output corollary retains the entire Common.frame residual;
it does not assert an exact native execution, sampling, or fresh repetition.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEReference

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Reference (h D : ℕ) := Fin (2^h) × (Bool × Reg D)

/-- Frozen counter labels to the existing Common logical register coordinates. -/
def reader (h D : ℕ) : Reference h D ≃ PaidAECommonFrame.Logical h D :=
  Equiv.prodCongr (bitVecEquiv h).symm (Equiv.refl (Bool × Reg D))

/-- The same physical false-readout event used to prepare the AE input. -/
def goodEvent {D : ℕ} (r : Fin D) : Finset (Reg D) :=
  Finset.univ.filter (fun d => d r=false)

noncomputable def oracle (h : ℕ) {D : ℕ} (r : Fin D) :
    Matrix (Reference h D) (Reference h D) ℂ :=
  aeControlledGate (2^h) (preparedMark (goodEvent r))

noncomputable def referenceInstruction (h D : ℕ) (Aword : List (Instruction D)) :
    PaidAEWordPlan.Step → Qatlib.Foundations.QueryWordCore.Circuit.Step (Reference h D) :=
  fun s => aeAccessInstruction (2^h) (matrix Aword) (ZeroStr D)
    (PaidAEWordPlan.reference (I:=Reg D) (2^h) s)

noncomputable def referenceCircuit (h D : ℕ) (Aword : List (Instruction D))
    (ss : List PaidAEWordPlan.Step) : Circuit (Reference h D) :=
  ss.map (referenceInstruction h D Aword)

/-- Resolve the retained query using the actual false-readout mark. -/
noncomputable def referenceGate (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (s : PaidAEWordPlan.Step) : Matrix (Reference h D) (Reference h D) ℂ :=
  match referenceInstruction h D Aword s with
  | .gate U => U
  | .query => oracle h r

theorem reader_tensor (h D : ℕ) (U : Matrix (Fin (2^h)) (Fin (2^h)) ℂ)
    (V : Matrix (Bool × Reg D) (Bool × Reg D) ℂ) :
    relabelGate (reader h D) (TensorGate U V)=
      TensorGate (relabelGate (bitVecEquiv h).symm U) V := by
  ext ⟨x,p⟩ ⟨y,z⟩
  rfl

theorem reader_parallel (h D : ℕ) (V : Matrix (Bool × Reg D) (Bool × Reg D) ℂ) :
    relabelGate (reader h D) (TensorGate (1 : Matrix (Fin (2^h)) (Fin (2^h)) ℂ) V)=
      TensorGate (1 : Matrix (Reg h) (Reg h) ℂ) V := by
  rw [reader_tensor,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

/-- The native comparator's logical predicate uses precisely the Frozen
counter value, including its retained endian convention. -/
theorem threshold_coordinates (h D t : ℕ) (u : PaidAECommonFrame.Logical h D) :
    phaseThresholdFlip (I:=Reg D) (2^h) t ((reader h D).symm u)=
      (reader h D).symm (PaidAEThresholdContext.flip h D t u) := by
  rcases u with ⟨x,b,d⟩
  by_cases ht : t<(bitVecEquiv h x).val <;> cases b <;>
    simp [reader,phaseThresholdFlip,PaidAEThresholdContext.flip,
      PaidAEThreshold.predicate,ht]

theorem threshold_reference (h D t : ℕ) :
    relabelGate (reader h D) (permMatrix (phaseThresholdFlip (I:=Reg D) (2^h) t))=
      PaidAEThresholdContext.target h D t := by
  ext u v
  change (if (reader h D).symm u=
      phaseThresholdFlip (I:=Reg D) (2^h) t ((reader h D).symm v) then (1:ℂ) else 0)=
    (if u=PaidAEThresholdContext.flip h D t v then (1:ℂ) else 0)
  rw [threshold_coordinates]
  simp only [(reader h D).symm.injective.eq_iff]

theorem preparedMark_diagonal {D : ℕ} (r : Fin D) :
    preparedMark (goodEvent r)=
      Matrix.diagonal (fun d : Reg D => if d r=false then (-1:ℂ) else 1) := by
  ext x y
  by_cases hxy : x=y
  · subst y
    cases hx : x r <;>
      norm_num [preparedMark,Projector,goodEvent,hx]
  · simp [preparedMark,Projector,goodEvent,hxy]

private theorem controlled_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) :
    controlOracle (Matrix.diagonal f)=
      Matrix.diagonal (fun p : Bool × I => if p.1 then f p.2 else 1) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  cases a <;> cases b <;> by_cases hxy : x=y <;>
    simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,hxy]

theorem local_mark_reference {D : ℕ} (r : Fin D) :
    controlOracle (preparedMark (goodEvent r))=
      Matrix.diagonal (fun p : Bool × Reg D => if p.1 && !(p.2 r) then (-1:ℂ) else 1) := by
  rw [preparedMark_diagonal,controlled_diagonal]
  congr 1
  funext p
  rcases p with ⟨b,d⟩
  cases b <;> cases hd : d r <;> simp [hd]

/-- Full-space mark equality.  It is not a success-probability premise. -/
theorem mark_reference (h D : ℕ) (r : Fin D) :
    relabelGate (reader h D) (oracle h r)=PaidAESeedMarkContext.markTarget h r := by
  unfold oracle aeControlledGate
  rw [reader_parallel,local_mark_reference]
  ext ⟨x,p⟩ ⟨y,z⟩
  by_cases hxy : x=y <;> by_cases hpz : p=z <;>
    simp [TensorGate,PaidAESeedMarkContext.markTarget,
      PaidAESeedMarkContext.markPhase,hxy,hpz,Prod.mk.injEq]

/-- Every actual Program target branch is exactly the corresponding Frozen
instruction, reindexed on the counter only.  No validity or action law is
supplied by a caller; this is an equality of the displayed matrix definitions. -/
theorem idealStep_reference (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (s : PaidAEWordPlan.Step) :
    relabelGate (reader h D) (referenceGate h D Aword r s)=
      PaidAEProgram.idealStep h D Aword r s := by
  cases s with
  | init =>
    change relabelGate (reader h D)
      (TensorGate (1 : Matrix (Fin (2^h)) (Fin (2^h)) ℂ)
        (TensorGate (1 : Matrix Bool Bool ℂ) (matrix Aword)))=_
    exact reader_parallel h D _
  | fourier =>
    change relabelGate (reader h D)
      (TensorGate (QFTMatrix (2^h)) (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ))=_
    exact reader_tensor h D _ _
  | threshold t => exact threshold_reference h D t
  | mark => exact mark_reference h D r
  | backward =>
    change relabelGate (reader h D)
      (TensorGate (1 : Matrix (Fin (2^h)) (Fin (2^h)) ℂ) (controlOracle ((matrix Aword)ᴴ)))=
      (TensorGate (1 : Matrix (Reg h) (Reg h) ℂ) (controlOracle (matrix Aword)))ᴴ
    rw [tensorGate_conjTranspose,Matrix.conjTranspose_one,controlOracle_adjoint]
    exact reader_parallel h D _
  | seedReflection =>
    change relabelGate (reader h D)
      (TensorGate (1 : Matrix (Fin (2^h)) (Fin (2^h)) ℂ)
        (controlOracle (ReflectionAbout (outerProduct (Ket (ZeroStr D))))))=_
    exact reader_parallel h D _
  | forward =>
    change relabelGate (reader h D)
      (TensorGate (1 : Matrix (Fin (2^h)) (Fin (2^h)) ℂ) (controlOracle (matrix Aword)))=_
    exact reader_parallel h D _
  | inverseFourier =>
    change relabelGate (reader h D)
      (TensorGate (QFTMatrix (2^h))ᴴ (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ))=
      (PaidAEFourierContext.target h D)ᴴ
    rw [reader_tensor]
    change TensorGate (relabelGate (bitVecEquiv h).symm (QFTMatrix (2^h))ᴴ)
        (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ)=
      (TensorGate (relabelGate (bitVecEquiv h).symm (QFTMatrix (2^h)))
        (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ))ᴴ
    rw [tensorGate_conjTranspose,Matrix.conjTranspose_one,relabelGate_conjTranspose]

theorem run_reference_cons (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (s : PaidAEWordPlan.Step) (ss : List PaidAEWordPlan.Step) (ψ : QState (Reference h D)) :
    Run (oracle h r) (referenceCircuit h D Aword (s::ss)) ψ=
      Run (oracle h r) (referenceCircuit h D Aword ss)
        (ApplyGate (referenceGate h D Aword r s) ψ) := by
  cases s <;> rfl

/-- Arbitrary descriptor lists, with all joint amplitudes retained.  The product
is later*earlier, exactly as Frozen Run executes its chronological list. -/
theorem targetProgram_run_reference (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (ss : List PaidAEWordPlan.Step) (ψ : QState (Reference h D)) :
    ApplyGate (PaidAEProgram.targetProgram h D Aword r ss) (relabelState (reader h D) ψ)=
      relabelState (reader h D) (Run (oracle h r) (referenceCircuit h D Aword ss) ψ) := by
  induction ss generalizing ψ with
  | nil => simp [PaidAEProgram.targetProgram,referenceCircuit]
  | cons s ss ih =>
    rw [PaidAEProgram.targetProgram,applyGate_mul,← idealStep_reference,
      applyGate_relabelGate,ih,run_reference_cons]

theorem referenceCircuit_steps (h D : ℕ) (Aword : List (Instruction D)) :
    referenceCircuit h D Aword (PaidAEWordPlan.steps h)=
      countedAECircuit (2^h) (matrix Aword) (ZeroStr D) := by
  unfold referenceCircuit referenceInstruction
  simpa only [List.map_map,Function.comp_def] using
    PaidAEWordPlan.steps_counted_reference h (matrix Aword) (ZeroStr D)

/-- The actual descriptor schedule has the retained Frozen counted execution,
not merely a separately stipulated reference iterate. -/
theorem target_run_counted (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (ψ : QState (Reference h D)) :
    ApplyGate (PaidAEProgram.target h D Aword r) (relabelState (reader h D) ψ)=
      relabelState (reader h D)
        (Run (aeControlledGate (2^h) (preparedMark (goodEvent r)))
          (countedAECircuit (2^h) (matrix Aword) (ZeroStr D)) ψ) := by
  simpa only [PaidAEProgram.target,referenceCircuit_steps,oracle] using
    targetProgram_run_reference h D Aword r (PaidAEWordPlan.steps h) ψ

/-- Direct consumer of the actual native full-output error.  The supplied
state may entangle the counter, AE flag, and every old A-register bit. -/
theorem actual_output_counted_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret))
    (ψ : QState (Reference h D)) :
    ‖toEuclidean_fromVec
      (matrix (PaidAEProgram.instructions h D Aword r kF bPhi bA)*ᵥ
          (PaidAECommonFrame.frame h D*ᵥrelabelState (reader h D) ψ)-
        PaidAECommonFrame.frame h D*ᵥrelabelState (reader h D)
          (Run (aeControlledGate (2^h) (preparedMark (goodEvent r)))
            (countedAECircuit (2^h) (matrix Aword) (ZeroStr D)) ψ))‖≤
      PaidAEProgram.errorBudget h Aword kF bPhi bA*
        ‖toEuclidean_fromVec (relabelState (reader h D) ψ)‖ := by
  have he := PaidAEProgram.output_error h D Aword r kF bPhi bA hA
    (relabelState (reader h D) ψ)
  change ‖toEuclidean_fromVec
    (matrix (PaidAEProgram.instructions h D Aword r kF bPhi bA)*ᵥ
        (PaidAECommonFrame.frame h D*ᵥrelabelState (reader h D) ψ)-
      PaidAECommonFrame.frame h D*ᵥ
        ApplyGate (PaidAEProgram.target h D Aword r) (relabelState (reader h D) ψ))‖≤_ at he
  rw [target_run_counted] at he
  exact he

/-- The genuine reference input; the old A word has not yet been applied. -/
noncomputable def initial (h D : ℕ) : QState (Reference h D) :=
  TensorState (Ket (0 : Fin (2^h))) (TensorState (Ket false) (Ket (ZeroStr D)))

theorem initial_reader (h D : ℕ) :
    relabelState (reader h D) (initial h D)=Ket (ZeroStr h,(false,ZeroStr D)) := by
  rw [initial,tensorState_ket_ket,tensorState_ket_ket,relabelState_ket]
  change Ket ((bitVecEquiv h).symm 0,(false,ZeroStr D))=Ket (ZeroStr h,(false,ZeroStr D))
  rw [bitVecEquiv_symm_zero]

/-- Exact zero-input reference output.  This does not assert that native
controlled rotations or native Fourier gates have zero approximation error. -/
theorem target_zero_qpe (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    ApplyGate (PaidAEProgram.target h D Aword r) (Ket (ZeroStr h,(false,ZeroStr D)))=
      relabelState (reader h D)
        (phaseFlagEmbed (2^h)
          (qpeOutput (2^h) (preparedAAIterate (matrix Aword) (ZeroStr D) (goodEvent r))
            (preparedAAState (matrix Aword) (ZeroStr D)))) := by
  rw [← initial_reader,target_run_counted]
  congr 1
  exact countedAE_output (2^h) (by positivity) (matrix Aword) (ZeroStr D) (goodEvent r)

end QuantumAlgorithmResearch.DenseHistory.PaidAEReference
