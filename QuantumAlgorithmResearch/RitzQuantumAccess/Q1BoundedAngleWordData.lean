import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWordData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! A fixed three-bit magnitude shift of the actual original angle word.
For valid grid labels at the common Ritz precision, the original finite-pi
range reduction is exactly this shift. The raw circuit is total on every word;
its all-raw value and its valid-label interpretation are separate contracts. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1AngleWordProgram

def q1BoundedAngleWordWidth (N n q : ℕ) : ℕ := q1AngleWordDivWidth N n q q+5
def q1BoundedAngleWordProgram (N n q : ℕ) : BooleanDAGWord n (q1BoundedAngleWordWidth N n q+1) :=
  let P := q1AngleWordProgram N n q q
  ⟨P.nodes,P.graph,booleanSignedWordShift (q1AngleWordDivWidth N n q q+2) 3 P.zero P.output,P.zero⟩
def q1BoundedAngleWordResult (N n q : ℕ) (x : Reg n) : Reg (q1BoundedAngleWordWidth N n q+1) :=
  let P := q1BoundedAngleWordProgram N n q
  fun j => booleanDAGValue P.graph x (P.output j)
def q1BoundedAngleWordValue (N n q : ℕ) (x : Reg n) : ℤ :=
  let U := q1BoundedAngleWordWidth N n q
  booleanWordSignedValue U (fun j => q1BoundedAngleWordResult N n q x j.castSucc)
    (q1BoundedAngleWordResult N n q x (Fin.last U))
def q1BoundedAngleWidthBound (N n q : ℕ) : ℕ :=
  2*(16*(q+8)^2+N.size+n+1)+q+5
def q1BoundedAngleNodeBound (N n q : ℕ) : ℕ := q1AngleWordNodeBound N n q q

end QuantumAlgorithmResearch.RitzQuantumAccess
