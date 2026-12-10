module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PaidNativeWord
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationSemantics

/-!

The flat circuit's amplitude interpretation uses one addressed
register. The two query letters act on the same packed seed and
XOR destination throughout the schedule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.WordExecution

open NativeWord
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (dyadicPhaseAngle)
open Qatlib.Foundations.PureStateMath (Hadamard Reg)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctGen)
open scoped BigOperators Classical

def dataBase (b : ℕ) : ℕ := b+4
def destination (b w : ℕ) : ℕ := dataBase b+SeedConversion.workspace w
def flagBase (b w : ℕ) : ℕ := destination b w+w

abbrev Address (b w L : ℕ) := Reg (spaceBudget b w L)
abbrev State (b w L : ℕ) := Address b w L → ℂ

variable {b w L : ℕ}

def read (r : Address b w L) (i : ℕ) : Bool :=
  if h : i < spaceBudget b w L then r ⟨i,h⟩ else false

def write (r : Address b w L) (i : ℕ) (v : Bool) : Address b w L :=
  fun j => if j.val = i then v else r j

def toggle (r : Address b w L) (i : ℕ) (v : Bool) : Address b w L :=
  write r i (read r i ^^ v)

noncomputable section

def matrixOn (A : Matrix Bool Bool ℂ) (i : ℕ) (f : State b w L) : State b w L :=
  fun r => ∑ bit : Bool, A (read r i) bit*f (write r i bit)

def flagOn (address : ℕ → ℕ) (f : State b w L) : PrefixControl.Gate → State b w L
  | .x i => fun r => f (toggle r (flagBase b w+i) true)
  | .extend i c => fun r => f (toggle r (flagBase b w+i+1)
    (read r (flagBase b w+i) && (read r (address c.wire) == c.positive)))

def prepOn (address : ℕ → ℕ) (f : State b w L) : PreparationNative.Opcode → State b w L
  | .flag g => flagOn address f g
  | .localGate i flag letter => fun r =>
    if read r (flagBase b w+flag) then
      matrixOn (fun j k => ctGen letter (finTwoEquiv.symm j) (finTwoEquiv.symm k)) (address i) f r
    else f r

def phaseOn (address : ℕ → ℕ) (f : State b w L) : PhaseMark.Gate → State b w L
  | .flag g => flagOn address f g
  | .phase flag p => fun r => if read r (flagBase b w+flag) then p.value*f r else f r

def preparedOn (address : ℕ → ℕ) (f : State b w L) :
    PreparationNative.PreparedOpcode → State b w L
  | .prepare g => prepOn address f g
  | .mark g => phaseOn address f g

def packedAddress (b w i : ℕ) : ℕ := dataBase b+(w-1-i)

def selectorAddress (b clock i : ℕ) : ℕ :=
  if i = 0 then clock else b+i

def labelAddress (b w L i : ℕ) : ℕ :=
  dataBase b+3*w+(InputReflection.labelWidth L-1-i)

def centerAddress (b w L clock i : ℕ) : ℕ :=
  if i < 4 then selectorAddress b clock i else labelAddress b w L (i-4)

def inputOn (i : ℕ) (f : State b w L) : InputReflection.Opcode → State b w L
  | .arithmetic g => fun r =>
    let en := g.enable (fun j => read r (dataBase b+j))
    f (toggle r (dataBase b+g.target) en)
  | .labelPrep g => prepOn (labelAddress b w L) f g
  | .labelSign g => phaseOn (labelAddress b w L) f g
  | .center g => phaseOn (centerAddress b w L i) f g

/-- A query XORs all addressed destination bits simultaneously,
    with the packed source as its argument. -/
def queryOn (p : DeviceXor.Register w → DeviceXor.Register w) (r : Address b w L) :
    Address b w L :=
  let v := p (fun i => read r (dataBase b+i.val))
  fun j =>
    if h : destination b w ≤ j.val ∧ j.val < destination b w+w then
      r j ^^ v ⟨j.val-destination b w,by omega⟩
    else r j

private theorem queryAt (p : DeviceXor.Register w → DeviceXor.Register w)
    (r : Address b w L) (j : Fin (spaceBudget b w L)) :
    queryOn p r j =
      if h : destination b w ≤ j.val ∧ j.val < destination b w+w then
        r j ^^ p (fun i => read r (dataBase b+i.val)) ⟨j.val-destination b w,by omega⟩
      else r j := rfl

private theorem querySource (p : DeviceXor.Register w → DeviceXor.Register w)
    (r : Address b w L) (i : Fin w) :
    read (queryOn p r) (dataBase b+i.val) = read r (dataBase b+i.val) := by
  have hi := i.isLt
  have hj : ¬(destination b w ≤ dataBase b+i.val ∧ dataBase b+i.val < destination b w+w) := by
    unfold destination SeedConversion.workspace
    omega
  unfold read
  split
  · simp only [queryOn, dite_eq_right hj]
  · rfl

/-- The data and XOR destination are disjoint, so each physical
    query is an involution on the entire address space. -/
theorem query_involutive (p : DeviceXor.Register w → DeviceXor.Register w) :
    Function.Involutive (queryOn (b := b) (L := L) p) := by
  intro r
  funext j
  have hp : (fun i : Fin w => read (queryOn p r) (dataBase b+i.val)) =
      fun i : Fin w => read r (dataBase b+i.val) := funext (querySource p r)
  rw [queryAt p (queryOn p r)]
  split
  · next h =>
      rw [hp]
      have hquery :
          queryOn p r j = (r j ^^ p (fun i => read r (dataBase b+i.val))
            ⟨j.val-destination b w,by omega⟩) := by
        simp only [queryOn,dite_eq_left h]
      rw [hquery,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · next h => simp only [queryOn,dite_eq_right h]

theorem query_mass (p : DeviceXor.Register w → DeviceXor.Register w) (f : State b w L) :
    (∑ r, Complex.normSq (f (queryOn p r))) = ∑ r, Complex.normSq (f r) :=
  Equiv.sum_comp (Function.Involutive.toPerm (queryOn p) (query_involutive p))
    (fun r => Complex.normSq (f r))

def transportOn (p : Equiv.Perm (DeviceXor.Register w)) (i : ℕ)
    (f : State b w L) : FlaggedTransport.Gate w → State b w L
  | .flag g => flagOn (selectorAddress b i) f g
  | .query inv j => fun r =>
      if read r (flagBase b w+j) then f (queryOn (if inv then p.symm else p) r) else f r
  | .toffoli right j k => fun r =>
      let a := dataBase b+k.val
      let c := destination b w+k.val
      if right then f (toggle r c (read r (flagBase b w+j) && read r a))
      else f (toggle r a (read r (flagBase b w+j) && read r c))

/-- Every opcode applies to the same register and state. -/
def step (p : Equiv.Perm (DeviceXor.Register w)) (f : State b w L) : Gate w → State b w L
  | .start g => preparedOn (packedAddress b w) f g
  | .selector i g => preparedOn (selectorAddress b i) f g
  | .phase i g => phaseOn (selectorAddress b i) f g
  | .input i g => inputOn i f g
  | .transport i g => transportOn p i f g
  | .clock (.h i) => matrixOn Hadamard i.val f
  | .clock (.swap i j) => fun r =>
      f (write (write r i.val (read r j.val)) j.val (read r i.val))
  | .clock (.cp i j e neg) => fun r =>
      if read r i.val && read r j.val then
        Complex.exp (dyadicPhaseAngle e neg*Complex.I)*f r
      else f r

def run (p : Equiv.Perm (DeviceXor.Register w)) (word : List (Gate w)) : State b w L :=
  word.foldl (step p) (fun r => if r = (fun _ => false) then 1 else 0)

/-- The actual native measurement projects the physical state onto
    the same accepted clock coordinates. -/
def observed {n : ℕ} (S : ScalarPhaseSynthesizer) (depth : ℕ)
    (defect : ExecutionTape.Vertex n → ExecutionTape.Label L → Bool) (x y : ℚ)
    (τ : ℝ) (ht : 0 < τ) : ℝ :=
  let b := Device.phaseBits τ ht
  let w := LCUWalk.seedWidth n L
  let word := PaidNativeWord.emit S b n L (NativeWord.precision b w L) depth x y
  let f : State b w L := run (LCUWalk.paddedTransport defect) word
  if Device.rejectsPublicly (((x : ℝ) : ℂ)+((y : ℝ) : ℂ)*Complex.I) τ then 0
  else ∑ r, if PhysicalDetector.event (S := Unit) b τ
    ((ClockNative.register b).symm (fun i => read r i.val),0,()) then Complex.normSq (f r) else 0

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.WordExecution
