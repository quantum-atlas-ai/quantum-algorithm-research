module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceData
public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeightData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Gaussian arithmetic built from the executed rational source interfaces

The fixed outer tariffs are 8 for addition, 4 for conjugation and 16 for
multiplication. They extend the explicit source model, not a machine model.
Cells count only cumulative fresh Bool cons cells in the rational children;
Gaussian records, shared rational fields and live memory are not counted.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianStructural


/-- Two executed rational additions, followed by coordinate assembly. -/
def add (x y : GaussianRational) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  let re := BinomialStructural.ratAdd x.re y.re
  let im := BinomialStructural.ratAdd x.im y.im
  ⟨⟨re.value,im.value⟩,re.work+im.work+8,re.cells+im.cells⟩

/-- Conjugation executes signed rational subtraction for its imaginary part. -/
def conj (x : GaussianRational) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  let im := BinomialStructural.ratSub 0 x.im
  ⟨⟨x.re,im.value⟩,im.work+4,im.cells⟩

/-- The final adder/subtractor consume the actual four product results. -/
def mul (x y : GaussianRational) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  let ac := BinomialStructural.ratMul x.re y.re
  let bd := BinomialStructural.ratMul x.im y.im
  let ad := BinomialStructural.ratMul x.re y.im
  let bc := BinomialStructural.ratMul x.im y.re
  let re := BinomialStructural.ratSub ac.value bd.value
  let im := BinomialStructural.ratAdd ad.value bc.value
  ⟨⟨re.value,im.value⟩,
    ac.work+bd.work+ad.work+bc.work+re.work+im.work+16,
    ac.cells+bd.cells+ad.cells+bc.cells+re.cells+im.cells⟩

def workCap (w : ℕ) : ℕ := 100000000000*(w+1)^4

def SourceBound (r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational) (w : ℕ) : Prop :=
  r.cells ≤ r.work ∧ r.work ≤ workCap w

end QuantumAlgorithmResearch.MultivarNorm.GaussianStructural
