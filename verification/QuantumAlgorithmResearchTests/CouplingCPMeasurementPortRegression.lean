import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementFeedForward
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementPortReference
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! The actual observed measurement's two leaves determine the same reported
bit used by a fixed conditional-write table and a fixed native continuation.
These identities do not implement the joint control handoff, raw address
decoding or a complete quantum/classical driver. No branch is postselected. -/
namespace Tests.CouplingCPMeasurementPort
set_option autoImplicit false
set_option warningAsError true
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanController
open scoped BigOperators

example {N : ℕ} (w : Fin N) : observedLeafCount (RegisteredScanMeasurementPort.program w)=2 :=
  RegisteredScanMeasurementPort.leafCount w

example {N : ℕ} (w : Fin N) :
    Function.Injective (RegisteredScanMeasurementPort.index w) ∧ Function.Surjective (RegisteredScanMeasurementPort.index w) :=
  ⟨RegisteredScanMeasurementPort.index_injective w,RegisteredScanMeasurementPort.index_surjective w⟩

example {N : ℕ} (w : Fin N) (o : Fin 2) :
    (RegisteredScanMeasurementPort.leaf w o).operator=RegisteredScanMeasurementPort.projector w o ∧
    (RegisteredScanMeasurementPort.leaf w o).accepted=decide (o≠0) ∧
    (RegisteredScanMeasurementPort.leaf w o).outcomes=[(2,o.val)] ∧
    (RegisteredScanMeasurementPort.leaf w o).queries=0 ∧ (RegisteredScanMeasurementPort.leaf w o).gates=0 ∧
    (RegisteredScanMeasurementPort.leaf w o).measurements=1 :=
  ⟨RegisteredScanMeasurementPort.leaf_operator w o,RegisteredScanMeasurementPort.leaf_accepted w o,RegisteredScanMeasurementPort.leaf_outcomes w o,
    RegisteredScanMeasurementPort.leaf_counts w o⟩

example {N : ℕ} (w : Fin N) (o : Fin 2) :
    (RegisteredScanMeasurementPort.instrument w).branch (RegisteredScanMeasurementPort.index w o)=conjBranch (RegisteredScanMeasurementPort.projector w o) :=
  RegisteredScanMeasurementPort.branch_eq w o

-- One fixed write table, one actual instruction and no head movement,
-- using the report of that same syntax-generated measurement leaf.
example {N : ℕ} (w : Fin N) (o : Fin 2) (tail : Bits) :
    run RegisteredScanResultCellWrite.program 1
      ⟨RegisteredScanResultCellWrite.latched (RegisteredScanMeasurementPort.leaf w o).accepted,
        Tape.mk₁ ((false::tail).map some)⟩=
      some ⟨2,Tape.mk₁ ((decide (o≠0)::tail).map some)⟩ ∧
    offset RegisteredScanResultCellWrite.program
      ⟨RegisteredScanResultCellWrite.latched (RegisteredScanMeasurementPort.leaf w o).accepted,
        Tape.mk₁ ((false::tail).map some)⟩ 1=0 ∧
    TM0.step RegisteredScanResultCellWrite.program
      ⟨2,Tape.mk₁ ((decide (o≠0)::tail).map some)⟩=none :=
  RegisteredScanMeasurementPort.run_write w o tail

-- The native machine is fixed before the measured wire, configuration and
-- outcome. This is a same-leaf diagram, not a Runs across the measurement.
example :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
        (ts : List (Task N)) (o : Fin 2),
      let tail := .erase rest::ts
      let response := RegisteredScanConfiguredMeasurement.response W ws V w tail
      let report := (RegisteredScanMeasurementPort.leaf w o).accepted
      let after := State.running (supply w o tail)
      let D := 1+(natBits w.val).length+
        (RegisteredScanControlBits.natList (rest.map Fin.val)).length+
        (RegisteredScanControlBits.tasks ts).length+
        (RegisteredScanConfiguredGate.configBits W ws V).length
      report=decide (o≠0) ∧
      run RegisteredScanResultCellWrite.program 1
        ⟨RegisteredScanResultCellWrite.latched report,Tape.mk₁ ((false::response).map some)⟩=
        some ⟨2,Tape.mk₁ ((report::response).map some)⟩ ∧
      offset RegisteredScanResultCellWrite.program
        ⟨RegisteredScanResultCellWrite.latched report,Tape.mk₁ ((false::response).map some)⟩ 1=0 ∧
      TM0.step RegisteredScanResultCellWrite.program
        ⟨2,Tape.mk₁ ((report::response).map some)⟩=none ∧
      Runs M (report::response) (RegisteredScanConfiguredGate.request W ws V after)
        (C*D^2) (C*D^2) ∧
      advance W ws V (.pending w tail) (some o)=.ok (.silent,after) ∧
      stateDenote W ws V after=FixedAngle.labelResetMeasured w o (denote W ws V tail) :=
  RegisteredScanMeasurementFeedForward.raw_feedback

-- Raw/reference identities require neither a density certificate nor a
-- nonzero branch probability. The full mutually exclusive blocks remain.
example {N r : ℕ} (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    (o : Fin 2) (x y : Fin (2^N) × Fin r) :
    RegisteredScanMeasurementPortReference.referenceCQ w X (x,o) (y,o)=
      tensorLeft ((RegisteredScanMeasurementPort.instrument w).branch
        (RegisteredScanMeasurementPort.index w o)) X x y :=
  RegisteredScanMeasurementPortReference.diagonal w X o x y

example {N r : ℕ} (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    {o p : Fin 2} (hop : o≠p) (x y : Fin (2^N) × Fin r) :
    RegisteredScanMeasurementPortReference.referenceCQ w X (x,o) (y,p)=0 :=
  RegisteredScanMeasurementPortReference.off_diagonal w X hop x y

example {N r : ℕ} (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    (o p : Fin 2) (i j : Fin (2^N)) (a b : Fin r) :
    RegisteredScanMeasurementPortReference.referenceCQ w X ((i,a),o) ((j,b),p)=
      if o=p then
        if FixedAngle.labelReadWire w ((bitVecEquiv N).symm i)=o ∧
            FixedAngle.labelReadWire w ((bitVecEquiv N).symm j)=o
        then X (i,a) (j,b) else 0
      else 0 :=
  RegisteredScanMeasurementPortReference.entry w X o p i j a b

example {N : ℕ} (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin 0) (Fin (2^N) × Fin 0) ℂ) :
    RegisteredScanMeasurementPortReference.referenceCQ w X=0 := by
  ext x y
  exact Fin.elim0 x.1.2

def wOne : Fin 1 := 0
def zOne : Fin 2 := bitVecEquiv 1 (fun _ => false)
def oOne : Fin 2 := bitVecEquiv 1 (fun _ => true)
def excited : Operator 2 := fun i j => if i=oOne ∧ j=oOne then 1 else 0

-- The |1><1| raw matrix forces report one, rejecting a constant-zero port.
example : (RegisteredScanMeasurementPort.instrument wOne).branch
    (RegisteredScanMeasurementPort.index wOne 0) excited oOne oOne=0 := by
  rw [RegisteredScanMeasurementPortReference.branch_entry]
  simp [wOne,oOne,FixedAngle.labelReadWire]

example : (RegisteredScanMeasurementPort.instrument wOne).branch
    (RegisteredScanMeasurementPort.index wOne 1) excited oOne oOne=1 := by
  rw [RegisteredScanMeasurementPortReference.branch_entry]
  simp [wOne,oOne,FixedAngle.labelReadWire,excited]

def wTwo : Fin 2 := 0
def zeroTwo : Fin 4 := bitVecEquiv 2 (fun _ => false)
def otherTwo : Fin 4 := bitVecEquiv 2 (fun k => decide (k=1))
noncomputable def withinFiber : Operator 4 := fun i j =>
  if (i=zeroTwo ∨ i=otherTwo) ∧ (j=zeroTwo ∨ j=otherTwo) then 1/2 else 0

example : zeroTwo≠otherTwo := by decide

-- These are exact raw matrix entries of the half-weight |0+> pattern.
-- No positivity/normalization theorem for this fixture is claimed here.
-- Measuring w0 preserves the off-diagonal coherence in its zero fiber.
example : (RegisteredScanMeasurementPort.instrument wTwo).branch
    (RegisteredScanMeasurementPort.index wTwo 0) withinFiber zeroTwo otherTwo=(1/2 : ℂ) := by
  rw [RegisteredScanMeasurementPortReference.branch_entry]
  simp [wTwo,zeroTwo,otherTwo,FixedAngle.labelReadWire,withinFiber]

-- A genuine full basis measurement followed by coarsening has a different
-- output on the same raw entry: the coherence has already been erased.
example : ((projectiveInstrument (D:=4)).coarsen
    (fun i => FixedAngle.labelReadWire wTwo ((bitVecEquiv 2).symm i))).branch
    0 withinFiber zeroTwo otherTwo=0 := by
  have hne : zeroTwo≠otherTwo := by decide
  change ((∑ c ∈ Finset.univ.filter
    (fun i : Fin 4 => FixedAngle.labelReadWire wTwo ((bitVecEquiv 2).symm i)=0),
      conjBranch (Qatlib.Foundations.InstrumentCore.Measurement.Projector
        ({c} : Finset (Fin 4)))) withinFiber) zeroTwo otherTwo=0
  simp only [LinearMap.sum_apply,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [conjBranch_projector_apply]
  exact Matrix.diagonal_apply_ne _ hne

def bellZero : Fin 2 × Fin 2 := (zOne,0)
def bellOne : Fin 2 × Fin 2 := (oOne,1)
noncomputable def bellRaw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j =>
  if i=bellZero ∧ j=bellZero then 1/2
  else if i=bellOne ∧ j=bellOne then 1/2
  else if i=bellZero ∧ j=bellOne then -Complex.I/2
  else if i=bellOne ∧ j=bellZero then Complex.I/2 else 0

-- The complex Bell-pattern raw matrix tests the joint outcome/reference
-- blocks. Merely matching the two marginal outcome probabilities is weaker.
example : RegisteredScanMeasurementPortReference.referenceCQ wOne bellRaw
    (bellZero,0) (bellZero,0)=(1/2 : ℂ) := by
  dsimp only [bellZero]
  rw [RegisteredScanMeasurementPortReference.entry]
  simp [bellZero,zOne,wOne,FixedAngle.labelReadWire,bellRaw]

example : RegisteredScanMeasurementPortReference.referenceCQ wOne bellRaw
    (bellOne,1) (bellOne,1)=(1/2 : ℂ) := by
  dsimp only [bellOne]
  rw [RegisteredScanMeasurementPortReference.entry]
  simp [bellZero,bellOne,zOne,oOne,wOne,FixedAngle.labelReadWire,bellRaw]

example : RegisteredScanMeasurementPortReference.referenceCQ wOne bellRaw
    (bellOne,0) (bellOne,0)=0 := by
  dsimp only [bellOne]
  rw [RegisteredScanMeasurementPortReference.entry]
  simp [oOne,wOne,FixedAngle.labelReadWire]

-- An independent fair bit would put 1/4 in this mismatched diagonal block.
example : (1/2 : ℂ)*bellRaw bellOne bellOne=1/4 := by
  norm_num [bellRaw,bellZero,bellOne,zOne,oOne]

example : RegisteredScanMeasurementPortReference.referenceCQ wOne bellRaw
    (bellZero,0) (bellOne,1)=0 :=
  RegisteredScanMeasurementPortReference.off_diagonal wOne bellRaw (by decide) bellZero bellOne

-- The off-diagonal raw input actually contains a non-real value; these
-- tests do not silently reduce the Bell-pattern input to a real matrix.
example : bellRaw bellZero bellOne=-Complex.I/2 := by
  norm_num [bellRaw,bellZero,bellOne,zOne,oOne]

end Tests.CouplingCPMeasurementPort
