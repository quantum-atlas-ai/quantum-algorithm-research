module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityTransportModel
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Fixed post-elimination Kraus family

All operators below depend only on fixed scalar parameters and computational
indices, never on the unknown input or its extracted low/high directions.
The entire success family is one event; the optional label `none` is the
single failure operator. Completeness, the grouped physical instrument and
the raw action formula are obligations proved in the companion module.

These definitions implement only the post-elimination `b = nParam = 0`
family. They neither classify arbitrary CP/TNI competitors nor provide a
free circuit, input preparation or G40 resource claim. A zero success mass
is allowed here; conditional normalization needs a separate positive-mass
hypothesis and is not hidden in any definition.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
open Matrix

/-- Two diagonal success Kraus labels, followed by every high/low jump. -/
abbrev LiftSuccessLabel (l m : ℕ) := Fin 2 ⊕ (Fin m × Fin l)

/-- Coherent block-diagonal success operator; signed real c is retained. -/
def liftCoherenceKraus (l m : ℕ) (κ p c : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => ((Real.sqrt p * c / κ : ℝ) : ℂ))
    (fun _ => ((Real.sqrt p : ℝ) : ℂ)))

/-- Remaining low-space diagonal contribution, possibly the zero operator. -/
def liftRemainderKraus (l m : ℕ) (κ p C e c : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun _ => ((Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ : ℝ) : ℂ))
    (fun _ => 0))

/-- A fixed computational-basis jump, not a direction-dependent reset. -/
def liftJumpKraus (l m : ℕ) (κ p e : ℝ) (j : Fin m) (i : Fin l) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.single (Sum.inr j) (Sum.inl i) ((Real.sqrt (p * e) / κ : ℝ) : ℂ)

/-- All success Kraus operators; none of their labels is an independent success flag. -/
def liftSuccessKraus (l m : ℕ) (κ p C e c : ℝ) (s : LiftSuccessLabel l m) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match s with
  | Sum.inl k => if k = 0 then liftCoherenceKraus l m κ p c
      else liftRemainderKraus l m κ p C e c
  | Sum.inr ji => liftJumpKraus l m κ p e ji.1 ji.2

/-- The actual linear success map sums every accepted Kraus conjugation. -/
def liftSuccessMap (l m : ℕ) (κ p C e c : ℝ) :
    MatrixMap (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  MatrixMap.of_kraus (liftSuccessKraus l m κ p C e c)
    (liftSuccessKraus l m κ p C e c)

/-- One diagonal failure operator completes the two spectral effects. -/
def liftFailureKraus (l m : ℕ) (κ p C : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun _ => ((Real.sqrt (1 - p * C / κ ^ 2) : ℝ) : ℂ))
    (fun _ => ((Real.sqrt (1 - p) : ℝ) : ℂ)))

/-- Fine outcomes retain every success label plus one failure label. -/
def liftAllKraus (l m : ℕ) (κ p C e c : ℝ) (o : Option (LiftSuccessLabel l m)) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match o with
  | none => liftFailureKraus l m κ p C
  | some s => liftSuccessKraus l m κ p C e c s

/-- The success flag groups all fine success labels; failure is false. -/
def liftSuccessFlag {l m : ℕ} (o : Option (LiftSuccessLabel l m)) : Bool := o.isSome

/-- Fixed index relabeling into the existing Instrument carrier, with no state preparation. -/
def liftSplitToFin (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  Matrix.reindex (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)) X

/-- Fine Kraus family reindexed for the existing finite-dimensional Instrument. -/
def liftKrausFin (l m : ℕ) (κ p C e c : ℝ) (o : Option (LiftSuccessLabel l m)) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  liftSplitToFin l m (liftAllKraus l m κ p C e c o)

/-- Expected success effect, to be derived from the concrete Kraus family. -/
def liftExpectedEffect (l m : ℕ) (κ p C : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => ((p * C / κ ^ 2 : ℝ) : ℂ))
    (fun _ => (p : ℂ)))

/-- Expected raw action on an arbitrary complex matrix, without normalization. -/
def liftExpectedOutput (l m : ℕ) (κ p C e c : ℝ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (((p * (C - (m : ℝ) * e) / κ ^ 2 : ℝ) : ℂ) • Matrix.toBlocks₁₁ X)
    (((p * c / κ : ℝ) : ℂ) • Matrix.toBlocks₁₂ X)
    (((p * c / κ : ℝ) : ℂ) • Matrix.toBlocks₂₁ X)
    ((p : ℂ) • Matrix.toBlocks₂₂ X +
      ((p * e / κ ^ 2 : ℝ) : ℂ) •
        ((Matrix.trace (Matrix.toBlocks₁₁ X)) • (1 : Matrix (Fin m) (Fin m) ℂ)))

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
