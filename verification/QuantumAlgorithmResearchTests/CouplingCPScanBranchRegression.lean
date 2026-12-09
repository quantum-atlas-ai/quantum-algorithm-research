import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanBranch
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFrontier
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLeaf
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPreparedError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent symbolic consumers of the scan's prefix-mass transport,
complete normalized ideal preparation column, zero-total fallback and the
same paid physical word's error. These do not assert actual selector cleanup
or an original-source access/channel endpoint. -/
namespace Qatlib.CouplingCPScanBranchRegression
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass
open scoped BigOperators Classical
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

-- Writing the current prefix preserves the actual leaf bank and comparison total.
example (c p : ℕ) (x : Reg (bankWidth c p)) (i : Fin p) (q : Bool)
    (r : Fin (slots p)) :
    leafMass c p (Function.update x (prefixSlot c p i) q) r=leafMass c p x r := by
  exact RegisteredScanPrefix.leafMass_update c p x i q r
example (c p : ℕ) (x : Reg (bankWidth c p)) (i : Fin p) (q : Bool) :
    leafTotal c p (Function.update x (prefixSlot c p i) q)=leafTotal c p x := by
  exact RegisteredScanPrefix.leafTotal_update c p x i q

-- Advancing the MSB-first scan selects exactly the branch just saved.
example (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) (q : Bool) :
    parentMass c p i.succ (Function.update x (prefixSlot c p i) q)=
      if q then rightMass c p i.castSucc x
      else parentMass c p i.castSucc x-rightMass c p i.castSucc x := by
  exact RegisteredScanPrefix.parent_next c p i x q

-- The incoming mass factor cancels the conditional ratio without parent positivity.
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (total : ℕ) (q : Bool) (ht : 0<total) :
    (Real.sqrt ((parentMass c p stage x : ℝ)/total) : ℂ)*
      RegisteredFrame.idealRotation (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x)
        q false=
      (Real.sqrt (((if q then rightMass c p stage x
        else parentMass c p stage x-rightMass c p stage x : ℕ) : ℝ)/total) : ℂ) := by
  rw [RegisteredScanChooser.choose_value]
  exact RegisteredScanAmplitude.rotation_mass_split c p stage x total q ht

-- A zero parent keeps both zero-amplitude branches; division is guarded internally.
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (total : ℕ) (q : Bool) (hp : parentMass c p stage x=0) :
    (Real.sqrt ((parentMass c p stage x : ℝ)/total) : ℂ)*
      RegisteredFrame.idealRotation (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)
        q false=0 := by
  simp [hp]

-- Only the destination prefix is fresh. Other prefix values and all leaf counts are arbitrary.
example (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (hx : x (prefixSlot c p i)=false) (total : ℕ) (ht : 0<total) :
    RegisteredScanBranch.stepIdeal c p i *ᵥ
      ((Real.sqrt ((parentMass c p i.castSucc x : ℝ)/(total : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,x))=
      (Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i x false) : ℝ)/
        (total : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i x false)+
      (Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i x true) : ℝ)/
        (total : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i x true) := by
  exact RegisteredScanBranch.step_branch c p i x hx total ht

-- At stage zero the input is a bare unit ket, not an assumed normalized output.
example (c p : ℕ) (i : Fin p) (hi : i.val=0) (x : Reg (bankWidth c p))
    (hx : x (prefixSlot c p i)=false) (hT : 0<leafTotal c p x) :
    RegisteredScanBranch.stepIdeal c p i *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=
      (Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i x false) : ℝ)/
        (leafTotal c p x : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i x false)+
      (Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i x true) : ℝ)/
        (leafTotal c p x : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i x true) := by
  exact RegisteredScanBranch.root_step c p i hi x hx hT

-- Finite coherent families need no normalization, orthogonality or nonzero-parent hypothesis.
example {U : Type} [Fintype U] (c p : ℕ) (i : Fin p)
    (x : U → Reg (bankWidth c p)) (hx : ∀ u, x u (prefixSlot c p i)=false)
    (a : U → ℂ) (total : ℕ) (ht : 0<total) :
    RegisteredScanBranch.stepIdeal c p i *ᵥ
      (∑ u, a u • ((Real.sqrt ((parentMass c p i.castSucc (x u) : ℝ)/(total : ℝ)) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (false,x u)))=
      ∑ u, a u •
        ((Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i (x u) false) : ℝ)/
          (total : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i (x u) false)+
        (Real.sqrt ((parentMass c p i.succ (RegisteredScanBranch.childBank c p i (x u) true) : ℝ)/
          (total : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanBranch.childBank c p i (x u) true)) := by
  exact RegisteredScanBranch.step_family c p i x hx a total ht

-- p=0 is a real two-leaf rotation; no prefix transfer index exists.
example (c : ℕ) (x : Reg (bankWidth c 0)) : parentMass c 0 0 x=leafTotal c 0 x := by
  exact RegisteredScanPrefix.parent_zero c 0 x
example : IsEmpty (Fin 0) := inferInstance

-- Canonical frontiers retain every leaf bit; snoc writes just the next saved MSB.
example (c p s : ℕ) (hs : s ≤ p) (x : Reg (bankWidth c p)) (u : Reg s)
    (r : Fin (slots p)) :
    leafMass c p (RegisteredScanFrontierBank.frameBank c p s hs x u) r=leafMass c p x r := by
  exact RegisteredScanFrontierBank.frameBank_leafMass c p s hs x u r
example (c p s : ℕ) (hs : s < p) (x : Reg (bankWidth c p)) (u : Reg s) (q : Bool) :
    RegisteredScanFrontierBank.frameBank c p (s+1) (by omega) x (Fin.snoc u q)=
      Function.update (RegisteredScanFrontierBank.frameBank c p s (by omega) x u)
        (prefixSlot c p ⟨s,hs⟩) q := by
  exact RegisteredScanFrontierBank.frameBank_snoc c p s hs x u q

-- The actual scan order advances the complete finite prefix family in one step.
example (c p s : ℕ) (hs : s < p) (x : Reg (bankWidth c p))
    (total : ℕ) (ht : 0 < total) :
    RegisteredScanBranch.stepIdeal c p ⟨s,hs⟩ *ᵥ
      RegisteredScanFrontier.frontier c p s (Nat.le_of_lt hs) x total=
      RegisteredScanFrontier.frontier c p (s+1) (Nat.succ_le_of_lt hs) x total := by
  exact RegisteredScanFrontier.frontier_step c p s hs x total ht

-- Literal consumer of the existing complete ideal word, rather than an alternate product.
example (c p : ℕ) (x : Reg (bankWidth c p)) (ht : 0 < leafTotal c p x) :
    RegisteredScanDepth.treeIdeal c p *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanFrontierBank.frameBank c p 0 (Nat.zero_le p) x (fun _ => false))=
      RegisteredScanIdeal.rotation c p (Fin.last p) *ᵥ
        RegisteredScanFrontier.frontier c p p (Nat.le_refl p) x (leafTotal c p x) := by
  exact RegisteredScanFrontier.tree_frontier c p x ht

-- An originally zero prefix uses its original input ket, with no free input decoder.
example (c p : ℕ) (x : Reg (bankWidth c p))
    (hx : ∀ k : Fin p, x (prefixSlot c p k)=false) (ht : 0 < leafTotal c p x) :
    RegisteredScanDepth.treeIdeal c p *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=
      RegisteredScanIdeal.rotation c p (Fin.last p) *ᵥ
        RegisteredScanFrontier.frontier c p p (Nat.le_refl p) x (leafTotal c p x) := by
  have h := RegisteredScanFrontier.tree_frontier c p x ht
  rw [RegisteredScanFrontierBank.frameBank_zero c p x _ hx] at h
  exact h

-- The stored high bits plus the final target bit select the original leaf mass.
example (c p : ℕ) (r : Fin (slots p)) (x : Reg (bankWidth c p)) (q : Bool)
    (hx : ∀ k : Fin p, x (prefixSlot c p k)=slotBit p r k.val)
    (hq : q=slotBit p r p) :
    (if q then rightMass c p (Fin.last p) x
      else parentMass c p (Fin.last p) x-rightMass c p (Fin.last p) x)=leafMass c p x r := by
  exact RegisteredScanLeaf.selected_mass c p r x q hx hq

-- Final amplitude uses the executed chooser's output, including zero-weight leaves.
example (c p : ℕ) (r : Fin (slots p)) (x : Reg (bankWidth c p)) (q : Bool)
    (hx : ∀ k : Fin p, x (prefixSlot c p k)=slotBit p r k.val)
    (hq : q=slotBit p r p) (total : ℕ) (ht : 0 < total) :
    (Real.sqrt ((parentMass c p (Fin.last p) x : ℝ)/total) : ℂ)*
      RegisteredFrame.idealRotation (massWidth c p)
        ((RegisteredScanChooser.choose c p (Fin.last p)).value x) q false=
      (Real.sqrt ((leafMass c p x r : ℝ)/total) : ℂ) := by
  rw [RegisteredScanChooser.choose_value]
  exact RegisteredScanLeaf.rotation_final_split c p r x q hx hq total ht

-- The complete existing ideal word prepares every positive-total leaf amplitude.
example (c p : ℕ) (x : Reg (bankWidth c p)) (ht : 0 < leafTotal c p x) :
    RegisteredScanDepth.treeIdeal c p *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanFrontierBank.frameBank c p 0 (Nat.zero_le p) x (fun _ => false))=
      ∑ r : Fin (slots p),
        (Real.sqrt ((leafMass c p x r : ℝ)/leafTotal c p x) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (slotBit p r p,
            RegisteredScanFrontierBank.frameBank c p p (Nat.le_refl p) x
              (fun k => slotBit p r k.val)) := by
  exact RegisteredScanPreparation.prepared_column c p x ht

-- Zero total gives a unit-ket fallback, not a zero vector or a full-space identity.
example (c p : ℕ) (x : Reg (bankWidth c p)) (ht : leafTotal c p x=0)
    (hx : ∀ i : Fin p, x (prefixSlot c p i)=false) :
    RegisteredScanDepth.treeIdeal c p *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  exact RegisteredScanZero.treeIdeal_zero c p x ht hx

-- One definition covers both branches without any output or positivity certificate.
example (c p : ℕ) (x : Reg (bankWidth c p)) :
    RegisteredScanDepth.treeIdeal c p *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanPreparedError.initialBank c p x)=
      RegisteredScanPreparedError.logicalTarget c p x := by
  exact RegisteredScanPreparedError.tree_column c p x
example (c p : ℕ) (x : Reg (bankWidth c p)) :
    Qatlib.Foundations.PureStateMath.Normalized (RegisteredScanPreparedError.logicalTarget c p x) := by
  exact RegisteredScanPreparedError.target_normalized c p x

-- Every physical failure row remains in this same-word vector error.
example (c p b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (x : Reg (bankWidth c p)) :
    ‖toEuclidean_fromVec
      (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb)
          (RegisteredScanDepth.treeWord c p b hb) *ᵥ
        (RegisteredScanLayer.allInputs c p b hb *ᵥ
          Qatlib.Foundations.PureStateMath.Ket (false,RegisteredScanPreparedError.initialBank c p x))-
        RegisteredScanLayer.allInputs c p b hb *ᵥ RegisteredScanPreparedError.logicalTarget c p x)‖≤
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  exact RegisteredScanPreparedError.prepared_error c p b hb hb2 x

end Qatlib.CouplingCPScanBranchRegression
