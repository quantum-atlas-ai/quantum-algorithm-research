module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual dyadic whole-block output. Integer sqrt determines one common
positive scale; there is no independent coefficient rounding or real sqrt
in the executable program. No total bit/heap bound is asserted here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure BoundaryCayleySqrtResult where
  precision : ℕ
  quotient : ℕ
  word : ℕ
  deriving Repr, DecidableEq

def boundaryCayleySqrtRun (n d s : ℕ) : BoundaryCayleySqrtResult :=
  let B := s+d.size+4
  let m := (n*2^(2*B))/d
  ⟨B,m,Nat.sqrt m⟩

def boundaryCayleyIntegerWords (b : BoundaryCayleyBlock) : Vector GaussianDyadicScalar 3 :=
  ⟨(boundaryCayleyNormalizedWords b).toArray, by simp [boundaryCayleyNormalizedWords]⟩

def boundaryCayleyWordArray (b : BoundaryCayleyBlock) : GaussianDyadicArray 2 :=
  ⟨0,boundaryCayleyIntegerWords b⟩

def boundaryCayleySqrtNumerator (p : BoundaryCayleyInput) : ℕ :=
  (boundaryCayleyDefect p).c4.toNat

def boundaryCayleySqrtDenominator (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock) : ℕ :=
  16*p.denominator^2*b.u.toNat^2*(boundaryCayleyOriginSq b).toNat

structure BoundaryCayleyFiniteResult where
  block : BoundaryCayleyBlock
  root : BoundaryCayleySqrtResult
  output : GaussianDyadicArray 2
  deriving Repr, DecidableEq

def boundaryCayleyFiniteBuild (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock)
    (s : ℕ) : BoundaryCayleyFiniteResult :=
  let root := boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
    (boundaryCayleySqrtDenominator p b) s
  let words := (boundaryCayleyIntegerWords b).map
    (fun w => ((root.word : ℤ)*w.1,(root.word : ℤ)*w.2))
  ⟨b,root,⟨root.precision,words⟩⟩

def boundaryCayleyFiniteRun (p : BoundaryCayleyInput) (s : ℕ) : Option BoundaryCayleyFiniteResult :=
  match boundaryCayleyRecognize p with
  | none => none
  | some b => some (boundaryCayleyFiniteBuild p b s)

noncomputable def boundaryCayleySqrtValue (r : BoundaryCayleySqrtResult) : ℝ :=
  (r.word : ℝ)/(2:ℝ)^r.precision

noncomputable def boundaryCayleyArrayPolynomial (a : GaussianDyadicArray 2) : Polynomial ℂ :=
  generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))

noncomputable def boundaryCayleyWordPolynomial (b : BoundaryCayleyBlock) : Polynomial ℂ :=
  boundaryCayleyArrayPolynomial (boundaryCayleyWordArray b)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
