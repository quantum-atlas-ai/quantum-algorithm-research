module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A genuine three-route producer for the known-pole class. The zero route
stores its actual finite array; the other routes retain their actual results.
All previous producers and contracts are unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- A computable exact source test, not the false test P=0. -/
def boundaryCayleySaturatedTest (p : BoundaryCayleyInput) : Prop :=
  0 < p.denominator ∧ boundaryCayleyDefect p = ⟨0,0,0,0,0⟩

instance (p : BoundaryCayleyInput) : Decidable (boundaryCayleySaturatedTest p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def boundaryCayleyZeroArray : GaussianDyadicArray 2 := ⟨0,#v[(0,0),(0,0),(0,0)]⟩

inductive BoundaryCayleyKnownPoleResult where
  | zero (output : GaussianDyadicArray 2)
  | whole (result : BoundaryCayleyPoleFiniteResult)
  | tail (result : BoundaryCayleyTailResult)
  deriving Repr, DecidableEq

/-- Projection only: the zero route also stores the array returned by execution. -/
def boundaryCayleyKnownPoleOutput (r : BoundaryCayleyKnownPoleResult) : GaussianDyadicArray 2 :=
  match r with
  | .zero output => output
  | .whole result => result.output
  | .tail result => result.output

def boundaryCayleyKnownPoleRun (p : BoundaryCayleyInput) (s : ℕ) :
    Option BoundaryCayleyKnownPoleResult :=
  if boundaryCayleySaturatedTest p then some (.zero boundaryCayleyZeroArray) else
  match boundaryCayleyPoleFiniteRun p s with
  | some r => some (.whole r)
  | none => (boundaryCayleyTailRun p s).map BoundaryCayleyKnownPoleResult.tail

/-- The original mathematical input promise; the executable program does not
ask for this proof or any unknown factor, root or gap. Degree loss is allowed. -/
def boundaryCayleyKnownPoleAdmissible (p : BoundaryCayleyInput) : Prop :=
  0 < p.denominator ∧
  (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) ∧
  ‖(boundaryCayleyInputPolynomial p).eval 1‖ = 1

/-- One exact comparison fixed by p BEFORE all precision targets. This is
mathematical only; no real square root or canonical choice executes. -/
noncomputable def boundaryCayleyKnownPoleReference (p : BoundaryCayleyInput) : Polynomial ℂ :=
  if boundaryCayleySaturatedTest p then 0 else
  match boundaryCayleyPoleRecognize p with
  | some a => boundaryCayleyPoleComplement a
  | none =>
    match boundaryCayleyTailRecognize p with
    | some a => boundaryCayleyTailComplement a
    | none => 0

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
