import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Native shifted-Schur integer-weight producer, with exact graph costs.

The original two literal frequency words run through actual cosine producers.
No caller supplies tau, matrix entries, weights or a correct numerical graph.
The same graph computes delta=R+2Y with its physical sign retained, then the
chosen integer weight. It copies both complete signed output words. Original
frequency/alias bits are unchanged inputs and are the next actual-phase API.

For the two-dimensional aligned material stage the source convention is
cos(pi*k/N), not cos(2*pi*k/N). The program squares the longitudinal
half-angle: Xnum=2*A^2-D^2. The fine transverse full cosine is obtained from
the actual alias bit e and primitive B: Ynum=D*(1-2*e)*B. Both have scale
D^2. All primitive labels remain legal Fin N inputs; no doubled raw index
is silently inserted into an error theorem restricted to Fin N.

Put R=D^2. For tau=6*(R-Ynum)/(2*R+Ynum), the actual common denominator
of the three squared row weights is R*(2*R+Ynum)*(4*R-Ynum). The weights
below are W0=W1=3*R*(R-Ynum)*(5*R+Ynum) and
W2=(R+2*Ynum)^2*(R-Xnum). The denominator must also be retained when
constructing the reference symbol and diagonal inverse-root mean.

This candidate certifies no full V phase, tree rotation, root precision,
material mask, inverse word or complete TM factory. In particular endpoint
phases must remain (1,z), and the difference phase includes i*exp(i*theta)
with positive sqrt(s1). Delta is retained for nonsquared beta uses. Correct probabilities and isometry alone do not
prove the original energy corner. Tau=0 remains a literal separate branch.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenEntryPrefix

/-- Longitudinal full cosine numerator at scale 2^(2*q), formed from the
actual half-angle cosine. -/
def q1ShiftedSchurFullXExpr (q : ℕ) : Q1NodalGreenExpr :=
  .add (.shift (.mul (.input 0) (.input 0)) 1) (.neg (.pow2 (2*q)))

/-- Fine transverse cosine numerator at the same scale; slot 3 is the
actual transverse alias bit, not a supplied sign or phase oracle. -/
def q1ShiftedSchurFullYExpr (q : ℕ) : Q1NodalGreenExpr :=
  .mul (.pow2 q) (.mul (.add (.pow2 0) (.neg (.shift (.input 3) 1))) (.input 1))

/-- Signed beta numerator; the positive denominator is 2R+Ynum. -/
def q1ShiftedSchurDeltaExpr (q : ℕ) : Q1NodalGreenExpr :=
  .add (.pow2 (2*q)) (.shift (q1ShiftedSchurFullYExpr q) 1)

/-- Common integer weights, after canceling the same positive denominator.
Slot 0 is either endpoint (both equal); slot 1 is the difference channel. -/
def q1ShiftedSchurWeightExpr (q : ℕ) (slot : Fin 2) : Q1NodalGreenExpr :=
  let D : Q1NodalGreenExpr := .pow2 (2*q)
  let X : Q1NodalGreenExpr := q1ShiftedSchurFullXExpr q
  let Y : Q1NodalGreenExpr := q1ShiftedSchurFullYExpr q
  let three : Q1NodalGreenExpr := .add (.pow2 0) (.pow2 1)
  let fiveD : Q1NodalGreenExpr := .add (.shift D 2) D
  if slot = 0 then
    .mul (.mul three D) (.mul (.add D (.neg Y)) (.add fiveD Y))
  else
    .mul (.mul (q1ShiftedSchurDeltaExpr q) (q1ShiftedSchurDeltaExpr q))
      (.add D (.neg X))

def q1ShiftedSchurDeltaWidth (q : ℕ) : ℕ :=
  booleanSignedExprWidth (q+1) (q1ShiftedSchurDeltaExpr q)

def q1ShiftedSchurWeightWidth (q : ℕ) (slot : Fin 2) : ℕ :=
  booleanSignedExprWidth (q+1) (q1ShiftedSchurWeightExpr q slot)

def q1ShiftedSchurDeltaPrefix (N n q : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth n) (q1ShiftedSchurDeltaWidth q+1) :=
  booleanDAGAppendWord (q1NodalGreenEntryPrefix N n q).graph
    (q1NodalGreenEntryExprSource N n q)
    (booleanSignedExprProgram (q+1) (q1ShiftedSchurDeltaExpr q))

attribute [local irreducible] q1ShiftedSchurDeltaPrefix

/-- Original cosine/alias selectors transported into the same graph after
delta. The weight expressions use actual cosine slots 0/1 and the actual
transverse alias bit in slot 3. No numerical entry is an input. -/
def q1ShiftedSchurWeightSource (N n q : ℕ) :
    Fin (6*(q+2)) →
      Fin (q1NodalGreenInputWidth n+(q1ShiftedSchurDeltaPrefix N n q).nodes) :=
  fun j => Fin.castLE (by
    unfold q1ShiftedSchurDeltaPrefix
    change q1NodalGreenInputWidth n+(q1NodalGreenEntryPrefix N n q).nodes ≤
      q1NodalGreenInputWidth n+((q1NodalGreenEntryPrefix N n q).nodes+
        (booleanSignedExprProgram (q+1) (q1ShiftedSchurDeltaExpr q)).nodes)
    omega) (q1NodalGreenEntryExprSource N n q j)

def q1ShiftedSchurWeightPrefix (N n q : ℕ) (slot : Fin 2) :
    BooleanDAGWord (q1NodalGreenInputWidth n) (q1ShiftedSchurWeightWidth q slot+1) :=
  booleanDAGAppendWord (q1ShiftedSchurDeltaPrefix N n q).graph
    (q1ShiftedSchurWeightSource N n q)
    (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q slot))

attribute [local irreducible] q1ShiftedSchurWeightPrefix

/-- One actual graph copies both full signed words: weight then delta.
The latter is retained for nonsquared beta uses, including tau>6. -/
def q1ShiftedSchurWeightProgram (N n q : ℕ) (slot : Fin 2) :
    BooleanDAGWord (q1NodalGreenInputWidth n)
      ((q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1)) :=
  let P := q1ShiftedSchurWeightPrefix N n q slot
  let B := q1ShiftedSchurDeltaPrefix N n q
  let W := q1ShiftedSchurWeightWidth q slot+1
  ⟨P.nodes,P.graph,(fun j =>
    if hj : j.val < W then P.output ⟨j.val,hj⟩
    else Fin.castLE (by
      dsimp only [P]
      unfold q1ShiftedSchurWeightPrefix
      change q1NodalGreenInputWidth n+B.nodes ≤
        q1NodalGreenInputWidth n+(B.nodes+
          (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q slot)).nodes)
      omega) (B.output ⟨j.val-W,by have := j.isLt; dsimp only [W]; omega⟩)),P.zero⟩

def q1ShiftedSchurWeightResult (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) :
    Reg ((q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1)) :=
  let P := q1ShiftedSchurWeightProgram N n q slot
  fun j => booleanDAGValue P.graph x (P.output j)

/-- Actual legal primitive labels: k and the original transverse alias
decomposition nu=e*N+l. The unused longitudinal alias is literal zero. -/
def q1ShiftedSchurInput (n : ℕ) (k : Fin (2^n)) (nu : Fin (2*(2^n))) :
    Reg (q1NodalGreenInputWidth (2^n).size) :=
  q1NodalGreenInput (2^n) k
    ⟨nu.val % (2^n),Nat.mod_lt _ (by positivity)⟩
    (0,if nu.val < 2^n then 0 else 1)

/-- The actual local word charges every graph node, output copy and inverse.
This exact native ledger does not count an entire matrix macro as one gate. -/
theorem q1_shifted_schur_weight_native_resources (N n q : ℕ) (slot : Fin 2) :
    let P := q1ShiftedSchurWeightProgram N n q slot
    let O := (q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1)
    let gs := booleanDAGSteps P.graph P.output
    reflectionLegal gs ∧ gs.length ≤ 30*P.nodes+O ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length :=
  boolean_dag_resources _ _

/-- Exact polynomial semantics of the expression compiler. The graph above
feeds these variables from the actual native cosine prefix; the bit-level source-to-cosine readback is proved in Q1ShiftedSchurWeight. -/
theorem q1_shifted_schur_weight_expr_value (q : ℕ) (slot : Fin 2)
    (v : Fin 6 → ℤ) :
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*(v 0)^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*v 3)*v 1
    booleanSignedExprEval v (q1ShiftedSchurWeightExpr q slot) =
      if slot = 0 then 3*R*(R-Y)*(5*R+Y)
      else (R+2*Y)^2*(R-X) := by
  fin_cases slot <;>
    simp [q1ShiftedSchurWeightExpr,q1ShiftedSchurDeltaExpr,
      q1ShiftedSchurFullXExpr,q1ShiftedSchurFullYExpr,booleanSignedExprEval]
  all_goals ring

end QuantumAlgorithmResearch.RitzQuantumAccess
