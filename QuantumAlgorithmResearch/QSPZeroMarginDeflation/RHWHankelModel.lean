module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelProjectionModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Finite-dimensional mathematical RHW preparation, with an explicit realification.
For imaginary Xi=iH the complex block action on (a,i b) is the real action
(a+H b,b-H a). The inverse below is a total mathematical inverse, not an
implemented/charged finite-bit linear solver. The angle is explicitly a finite
Hankel quotient angle, not a definition of the true QSP reference phase. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

abbrev RHWHankelIndex (d k : ℕ) := Fin (d-k+1) ⊕ Fin (d-k+1)
abbrev RHWHankelSpace (d k : ℕ) := EuclideanSpace ℝ (RHWHankelIndex d k)

def rhwHankelMatrix (d k : ℕ) (c : Fin (d+1) → ℝ) :
    Matrix (Fin (d-k+1)) (Fin (d-k+1)) ℝ := fun i j =>
  if h : i.val+j.val+k≤d then c ⟨i.val+j.val+k,by omega⟩ else 0

def rhwHankelBlock (d k : ℕ) (c : Fin (d+1) → ℝ) :
    Matrix (RHWHankelIndex d k) (RHWHankelIndex d k) ℝ :=
  Matrix.fromBlocks 0 (rhwHankelMatrix d k c) (-rhwHankelMatrix d k c) 0

def rhwHankelSystem (d k : ℕ) (c : Fin (d+1) → ℝ) :
    RHWHankelSpace d k →ₗ[ℝ] RHWHankelSpace d k :=
  LinearMap.id+(rhwHankelBlock d k c).toEuclideanLin

def rhwHankelSolve (d k : ℕ) (c : Fin (d+1) → ℝ) (y : RHWHankelSpace d k) : RHWHankelSpace d k :=
  Function.invFun (rhwHankelSystem d k c) y

def rhwHankelUnit (d k : ℕ) : RHWHankelSpace d k :=
  EuclideanSpace.single (Sum.inl ⟨0,by omega⟩) 1

def rhwHankelSolution (d k : ℕ) (c : Fin (d+1) → ℝ) : RHWHankelSpace d k :=
  rhwHankelSolve d k c (rhwHankelUnit d k)

def rhwHankelA (d k : ℕ) (c : Fin (d+1) → ℝ) : ℝ :=
  rhwHankelSolution d k c (Sum.inl ⟨0,by omega⟩)

def rhwHankelB (d k : ℕ) (c : Fin (d+1) → ℝ) : ℝ :=
  rhwHankelSolution d k c (Sum.inr ⟨0,by omega⟩)

def rhwHankelAngle (d k : ℕ) (c : Fin (d+1) → ℝ) : ℝ :=
  Real.arctan (rhwHankelB d k c/rhwHankelA d k c)

def rhwHankelMass (d : ℕ) (c : Fin (d+1) → ℝ) : ℝ := ∑ j, |c j|

def rhwHankelCondition (d : ℕ) (c : Fin (d+1) → ℝ) : ℝ :=
  1+4*((d+1:ℕ):ℝ)^2*rhwHankelMass d c

/-- A conservative real coefficient budget; it is not an original-input phase theorem. -/
def rhwHankelTarget (d u s : ℕ) : ℕ := s+4*u+14*(d+1).size+20

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
