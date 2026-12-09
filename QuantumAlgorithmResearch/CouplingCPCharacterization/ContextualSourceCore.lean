import QuantumAlgorithmResearch.CouplingCPCharacterization.PrefixApproximationCore
import QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdgeCore
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedInstrument
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedRelabel
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Complete source-comparison model of the SAME contextual program

This fixes the clean eleven-wire embedding, the literal tagged stationary-ratio
source and the actual observed-program Kraus semantics. No source-equivalence,
cleanup or approximation conclusion is an input field.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
noncomputable section
open scoped BigOperators Kronecker

open FixedWord

abbrev Logical := GibbsEdge.State × Bool

/-- Physical qutrit symbols in the fixed five-configuration ordering. -/
def spin (x : GibbsEdge.State) (site : Bool) : Fin 3 :=
  if site then (if x = 3 then 0 else if x = 4 then 1 else 2)
  else (if x = 1 then 0 else if x = 2 then 1 else 2)

/-- All flag/AND wires start clean; environment bits are explicit, little endian. -/
def encode (x : GibbsEdge.State) (label : Bool) (env : Fin 4) : Reg 11 := fun w =>
  match w.val with
  | 0 => decide ((spin x false).val % 2 = 1)
  | 1 => decide (2 ≤ (spin x false).val)
  | 2 => decide ((spin x true).val % 2 = 1)
  | 3 => decide (2 ≤ (spin x true).val)
  | 4 => label
  | 5 => decide (env.val % 2 = 1)
  | 6 => decide (2 ≤ env.val)
  | _ => false

/-- The actual clean logical-input embedding, not a supplied target state. -/
def embedding : Matrix (Fin 2048) Logical ℂ := fun p x =>
  if p = bitVecEquiv 11 (encode x.1 x.2 0) then 1 else 0

def embed (A : Matrix Logical Logical ℂ) : Operator 2048 :=
  embedding * A * embedding.conjTranspose

/-- Tagged chain law: the site label is uniformly refreshed. -/
def taggedStationary (x : Logical) : ℝ := GibbsEdge.stationary x.1 / 2

/-- Actual tagged pair coupling; source/output labels agree, old labels are ignored. -/
def taggedCoupling (a b x y : Logical) : ℝ :=
  if a.2 = b.2 then GibbsEdge.coupling a.2 a.1 b.1 x.1 y.1 / 2 else 0

/-- Literal Definition-6 source on the ten logical configurations. -/
def taggedWeightedLift (A : Matrix Logical Logical ℂ) : Matrix Logical Logical ℂ :=
  fun x y => ∑ a : Logical, ∑ b : Logical,
    (((Real.sqrt (taggedStationary x) * Real.sqrt (taggedStationary y)) /
      (Real.sqrt (taggedStationary a) * Real.sqrt (taggedStationary b)) *
        taggedCoupling a b x y : ℝ) : ℂ) * A a b

/-- Ideal comparison keeps the SAME input-label and environment measurements. -/
def idealProgram : ObservedCircuit (Reg 11) :=
  .measure 2 (readWire 4) (fun site =>
    .step (.gate (idealPrefix (decide (site ≠ 0)))) eraseEnvironment)

/-- Raw channel derived from all actual observed leaves, with no postselection. -/
def programMap (program : ObservedCircuit (Reg 11)) : Operator 2048 →ₗ[ℂ] Operator 2048 :=
  let p := relabelObserved (bitVecEquiv 11) program
  krausMap (fun i : Fin (observedLeafCount p) => (observedLeaf 1 p i).operator)

/-- Algebraic reference amplification; entries of the spectator are never measured. -/
def withReference {I J : Type*} (T : Matrix I I ℂ → Matrix J J ℂ) (r : ℕ)
    (X : Matrix (I × Fin r) (I × Fin r) ℂ) : Matrix (J × Fin r) (J × Fin r) ℂ :=
  fun x y => T (fun a b => X (a,x.2) (b,y.2)) x.1 y.1

/-- The clean input embedding tensored with an arbitrary finite reference. -/
def embedReference (r : ℕ)
    (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ :=
  (embedding ⊗ₖ (1 : Operator r)) * X *
    (embedding ⊗ₖ (1 : Operator r)).conjTranspose

end
end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
