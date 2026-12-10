import QuantumAlgorithmResearch.DenseHistory.DyadicClockPulses
import QuantumAlgorithmResearch.DenseHistory.PredicatePauliEvolution
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite guard descriptors and the ideal target of the actual midpoint pulse
tables. The low q passive bits are the first clock and the high q bits are
the second clock. Descriptor construction reads only finite indices and
rational times; the matrices below are exclusively comparison objects.

The ordered product theorem holds for every finite pulse list and every
matrix H. It uses the exact one-parameter exponential group law for the
same H. It does not assert commutation of physical words, identify their
different source packets or frames, or implement a controlled evolution.
Zero-time descriptors remain in the list. The empty target is identity.
No physical placement, accumulated approximation, signal or AE is claimed.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.DyadicClockPulseFlow

open Matrix Qatlib FilteredEvolution
open DyadicClockPulses
open scoped Classical BigOperators

/-- These casts only identify two equal finite widths; they execute no routing. -/
def firstWire {q : ℕ} (i : Fin q) : Fin (2*q) :=
  Fin.cast (by omega : q+q=2*q) (Fin.castAdd q i)

def secondWire {q : ℕ} (i : Fin q) : Fin (2*q) :=
  Fin.cast (by omega : q+q=2*q) (Fin.natAdd q i)

theorem firstWire_ne_secondWire {q : ℕ} (i j : Fin q) :
    firstWire i ≠ secondWire j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val=q+j.val at hv
  have hi := i.isLt
  omega

/-- Exactly regAppendEquiv q q, with its input width written as 2*q. -/
def clockRead (q : ℕ) (z : Reg (2*q)) : Reg q × Reg q :=
  regAppendEquiv q q (fun i => z (Fin.cast (by omega : q+q=2*q) i))

@[simp] theorem clockRead_first (q : ℕ) (z : Reg (2*q)) (i : Fin q) :
    (clockRead q z).1 i=z (firstWire i) := rfl

@[simp] theorem clockRead_second (q : ℕ) (z : Reg (2*q)) (i : Fin q) :
    (clockRead q z).2 i=z (secondWire i) := rfl

/-- Finite guard input for the actual predicate-control constructor. -/
def guardOfControl {q : ℕ} : Control q → FinitePredicateControl.Guard (2*q)
  | .constant => .always
  | .first i => .bit (firstWire i)
  | .second i => .bit (secondWire i)
  | .both i j => .both (firstWire i) (secondWire j)

theorem guard_enabled {q : ℕ} (c : Control q) (z : Reg (2*q)) :
    (guardOfControl c).enabled z=c.enabled (clockRead q z).1 (clockRead q z).2 := by
  cases c <;> rfl

theorem guard_computeCost {q : ℕ} (c : Control q) :
    (guardOfControl c).computeCost =
      match c with
      | .constant => 1
      | .first _ => 1
      | .second _ => 1
      | .both _ _ => 15 := by
  cases c with
  | constant => rfl
  | first i => rfl
  | second i => rfl
  | both i j =>
    simp only [guardOfControl, FinitePredicateControl.Guard.computeCost,
      if_neg (firstWire_ne_secondWire i j)]

/-- A finite classical descriptor table, with no label enumeration. -/
def guardedPulses {q : ℕ} (ps : List (Pulse q)) :
    List (FinitePredicateControl.Guard (2*q) × ℚ) :=
  ps.map (fun p => (guardOfControl p.control,p.time))

theorem guardedPulses_length {q : ℕ} (ps : List (Pulse q)) :
    (guardedPulses ps).length=ps.length := by simp [guardedPulses]

section Ideal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Data-first coordinates, identical to PredicatePauliEvolution.logicalSelected. -/
noncomputable def sector {q : ℕ} (U : Reg (2*q) → Matrix I I ℂ) :
    Matrix (I × Reg (2*q)) (I × Reg (2*q)) ℂ :=
  relabelGate (Equiv.prodComm (Reg (2*q)) I) (Qatlib.Concepts.BlockEncoding.LCU.select U)

omit [Fintype I] [DecidableEq I] in
theorem sector_entry {q : ℕ} (U : Reg (2*q) → Matrix I I ℂ)
    (i j : I) (a b : Reg (2*q)) :
    sector U (i,a) (j,b)=if a=b then U a i j else 0 := rfl

omit [DecidableEq I] in
/-- Full SELECT multiplication, including all off-diagonal clock sectors. -/
private theorem select_mul {C : Type*} [Fintype C] [DecidableEq C]
    (U V : C → Matrix I I ℂ) :
    Qatlib.Concepts.BlockEncoding.LCU.select U * Qatlib.Concepts.BlockEncoding.LCU.select V=Qatlib.Concepts.BlockEncoding.LCU.select (fun c => U c*V c) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a=b
  · subst b
    simp [Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul]
  · simp [Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul,hab]

theorem sector_mul {q : ℕ} (U V : Reg (2*q) → Matrix I I ℂ) :
    sector U * sector V=sector (fun z => U z*V z) := by
  unfold sector
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, select_mul]

theorem sector_one (q : ℕ) :
    sector (q:=q) (fun _ => (1 : Matrix I I ℂ))=1 := by
  have hs : Qatlib.Concepts.BlockEncoding.LCU.select (fun _ : Reg (2*q) => (1 : Matrix I I ℂ))=1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a=b
    · subst b
      simp [Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.one_apply]
    · simp [Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.one_apply,hab]
  rw [sector,hs,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

noncomputable def clockEvolution {q : ℕ} (H : Matrix I I ℂ)
    (t : Reg (2*q) → ℝ) : Matrix (I × Reg (2*q)) (I × Reg (2*q)) ℂ :=
  sector (fun z => hamiltonianEvolution H (t z))

private theorem evolution_add (H : Matrix I I ℂ) (s t : ℝ) :
    hamiltonianEvolution H (s+t)=hamiltonianEvolution H s*hamiltonianEvolution H t := by
  change HamiltonianEvolution H (s+t)=HamiltonianEvolution H s*HamiltonianEvolution H t
  exact Qatlib.Foundations.PureStateMath.hamiltonianEvolution_add H s t

theorem clockEvolution_mul {q : ℕ} (H : Matrix I I ℂ)
    (s t : Reg (2*q) → ℝ) :
    clockEvolution H s * clockEvolution H t=clockEvolution H (fun z => s z+t z) := by
  simp only [clockEvolution,sector_mul]
  congr 1
  funext z
  exact (evolution_add H (s z) (t z)).symm

theorem clockEvolution_zero (q : ℕ) (H : Matrix I I ℂ) :
    clockEvolution (q:=q) H (fun _ => 0)=1 := by
  simpa only [clockEvolution,hamiltonianEvolution_zero_time] using (sector_one (I:=I) q)

/-- Exactly the ideal logicalSelected target consumed by each predicate word. -/
noncomputable def pulseTarget {q : ℕ} (H : Matrix I I ℂ) (p : Pulse q) :
    Matrix (I × Reg (2*q)) (I × Reg (2*q)) ℂ :=
  PredicatePauliEvolution.logicalSelected (guardOfControl p.control)
    (hamiltonianEvolution H (p.time : ℝ))

theorem pulseTarget_eq {q : ℕ} (H : Matrix I I ℂ) (p : Pulse q) :
    pulseTarget H p=clockEvolution H
      (fun z => (contribution p (clockRead q z).1 (clockRead q z).2 : ℝ)) := by
  change sector (fun z => if (guardOfControl p.control).enabled z then
      hamiltonianEvolution H (p.time : ℝ) else 1)=
    sector (fun z => hamiltonianEvolution H
      (contribution p (clockRead q z).1 (clockRead q z).2 : ℝ))
  congr 1
  funext z
  rw [guard_enabled]
  cases he : p.control.enabled (clockRead q z).1 (clockRead q z).2 <;>
    simp [contribution,he,hamiltonianEvolution_zero_time]

/-- Chronological product: the head pulse acts first. -/
noncomputable def orderedProduct {q : ℕ} (H : Matrix I I ℂ) :
    List (Pulse q) → Matrix (I × Reg (2*q)) (I × Reg (2*q)) ℂ
  | [] => 1
  | p::ps => orderedProduct H ps * pulseTarget H p

/-- Any finite table has exactly its active-time ideal flow. No physical
packet commutation or approximate-work reset occurs in this identity. -/
theorem orderedProduct_eq {q : ℕ} (H : Matrix I I ℂ) (ps : List (Pulse q)) :
    orderedProduct H ps=clockEvolution H
      (fun z => (activeTime ps (clockRead q z).1 (clockRead q z).2 : ℝ)) := by
  induction ps with
  | nil =>
    simpa only [orderedProduct,activeTime,List.map_nil,List.sum_nil,Rat.cast_zero] using
      (clockEvolution_zero q H).symm
  | cons p ps ih =>
    rw [orderedProduct,ih,pulseTarget_eq,clockEvolution_mul]
    apply congrArg (clockEvolution H)
    funext z
    simp only [activeTime,List.map_cons,List.sum_cons,Rat.cast_add]
    exact add_comm _ _

theorem static_flow (q : ℕ) (H : Matrix I I ℂ) (S : ℚ) :
    orderedProduct H (staticPulses q S)=clockEvolution H
      (fun z => Clock.staticTime (2^q) (S : ℝ)
        (Clock.clockLabel q (clockRead q z).1)) := by
  rw [orderedProduct_eq]
  apply congrArg (clockEvolution H)
  funext z
  exact static_activeTime q S (clockRead q z).1 (clockRead q z).2

theorem primitive_flow (q : ℕ) (H : Matrix I I ℂ) (S : ℚ) :
    orderedProduct H (primitivePulses q S)=clockEvolution H
      (fun z => Clock.primitiveTime (2^q) (S : ℝ)
        (Clock.clockLabel q (clockRead q z).1,Clock.clockLabel q (clockRead q z).2)) := by
  rw [orderedProduct_eq]
  apply congrArg (clockEvolution H)
  funext z
  exact primitive_activeTime q S (clockRead q z).1 (clockRead q z).2

theorem shifted_flow (q : ℕ) (H : Matrix I I ℂ) (S T : ℚ) :
    orderedProduct H (shiftedPulses q S T)=clockEvolution H
      (fun z => (T : ℝ)+Clock.primitiveTime (2^q) (S : ℝ)
        (Clock.clockLabel q (clockRead q z).1,Clock.clockLabel q (clockRead q z).2)) := by
  rw [orderedProduct_eq]
  apply congrArg (clockEvolution H)
  funext z
  exact shifted_activeTime q S T (clockRead q z).1 (clockRead q z).2

end Ideal

end QuantumAlgorithmResearch.DenseHistory.DyadicClockPulseFlow
