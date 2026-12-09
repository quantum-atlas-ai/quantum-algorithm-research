module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointModel
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact finite reinsertion of supplied rational roots. All coefficient updates
execute in integers. Roots are explicit inputs, not discovered here; the model
counts integer arithmetic only, not bit time, reads, copies or allocation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

structure BoundaryReinsertionPacket where
  denominator : ℕ
  coefficients : List GaussianDyadicScalar
  deriving Repr, DecidableEq

structure BoundaryReinsertionRun where
  output : BoundaryReinsertionPacket
  multiplications : ℕ
  additions : ℕ
  deriving Repr, DecidableEq

def boundaryReinsertionHeadAdd (c : GaussianDyadicScalar) : List GaussianDyadicScalar → List GaussianDyadicScalar
  | [] => [c]
  | x :: xs => gaussianScalarAdd c x :: xs

/-- Integer coefficients of (D X - a) times the supplied coefficient list.
The zero tail is retained, so every root raises nominal length by one. -/
def boundaryReinsertionLinear (r : GaussianIntegerFraction) : List GaussianDyadicScalar → List GaussianDyadicScalar
  | [] => [(0,0)]
  | c :: cs =>
    let ac := gaussianIntegerMul r.numerator c
    let dc := gaussianIntegerScale r.denominator c
    (-ac.1,-ac.2) :: boundaryReinsertionHeadAdd dc (boundaryReinsertionLinear r cs)

/-- Each root step consumes the actual preceding integer output. Six integer
products and six signed additions/negations per old coefficient, plus one
common-denominator product; counters themselves are not a bit-cost model. -/
def boundaryReinsertionRun (a : BoundaryReinsertionPacket) : List GaussianIntegerFraction → BoundaryReinsertionRun
  | [] => ⟨a,0,0⟩
  | r :: rs =>
    let prev := boundaryReinsertionRun a rs
    let n := prev.output.coefficients.length
    ⟨⟨r.denominator * prev.output.denominator,
      boundaryReinsertionLinear r prev.output.coefficients⟩,
      prev.multiplications + 6*n + 1, prev.additions + 6*n⟩

def boundaryReinsertionInput {d : ℕ} (a : GaussianDyadicArray d) : BoundaryReinsertionPacket :=
  ⟨2^a.precision,List.ofFn (fun i : Fin (d+1) => a.coefficients[i.val])⟩

def boundaryReinsertionOutput {d : ℕ} (a : GaussianDyadicArray d) (rs : List GaussianIntegerFraction) :
    BoundaryReinsertionRun := boundaryReinsertionRun (boundaryReinsertionInput a) rs

noncomputable def boundaryReinsertionCoefficients : List GaussianDyadicScalar → Polynomial ℂ
  | [] => 0
  | c :: cs => C (gaussianScalarDecode 0 c) + X * boundaryReinsertionCoefficients cs

noncomputable def boundaryReinsertionPolynomial (a : BoundaryReinsertionPacket) : Polynomial ℂ :=
  C ((a.denominator : ℂ)⁻¹) * boundaryReinsertionCoefficients a.coefficients

noncomputable def boundaryRootProduct : List ℂ → Polynomial ℂ
  | [] => 1
  | r :: rs => (X-C r) * boundaryRootProduct rs

noncomputable def boundaryRootDistance (ts ss : List ℂ) : ℝ :=
  (List.zipWith (fun t s => ‖s-t‖) ts ss).sum

noncomputable def boundaryRootCount (rs : List GaussianIntegerFraction) (z : ℂ) : ℕ := by
  classical
  exact (rs.map gaussianPointValue).count z

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
