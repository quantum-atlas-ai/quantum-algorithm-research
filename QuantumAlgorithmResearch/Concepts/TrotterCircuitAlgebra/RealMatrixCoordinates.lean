module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-! Shared finite real-matrix coordinates and actual exponential words.
The four definitions retain their original complete types, values and names. -/
set_option autoImplicit false
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev MajoranaIndex (n : ℕ) := Fin n × Bool

abbrev SingleParticle (n : ℕ) := Matrix (MajoranaIndex n) (MajoranaIndex n) ℝ

def IsSkew {n : ℕ} (K : SingleParticle n) : Prop :=
  ∀ p q, K p q = -K q p

def realExpProduct {n : ℕ} (xs : List (SingleParticle n)) (h : ℝ) : SingleParticle n :=
  (xs.map (fun K => NormedSpace.exp (h • K))).prod

end TrotterConnectedIsingResearch
