import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeight
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
set_option autoImplicit false

private theorem expected_source :
    ∀ (N : ℕ) [NeZero N] (k l : Fin N) (e : Fin 2) (q : ℕ),
    let x := q1NodalGreenInput N k l (0,e)
    let src := fun j => booleanDAGValue (q1NodalGreenEntryPrefix N N.size q).graph x
      (q1NodalGreenEntryExprSource N N.size q j)
    let v := booleanSignedExprInputValue (q+1) src
    v 0 = q1AngleCosineNumerator N k q q q ∧
    v 1 = q1AngleCosineNumerator N l q q q ∧
    v 3 = if e=1 then 1 else 0 := q1_nodal_green_literal_source_values

private theorem expected_native_resources :
    ∀ (N n q : ℕ) (slot : Fin 2),
    let P := q1ShiftedSchurWeightProgram N n q slot
    let O := (q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1)
    let gs := booleanDAGSteps P.graph P.output
    reflectionLegal gs ∧ gs.length ≤ 30*P.nodes+O ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := q1_shifted_schur_weight_native_resources

private theorem expected_expr :
    ∀ (q : ℕ) (slot : Fin 2) (v : Fin 6 → ℤ),
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*(v 0)^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*v 3)*v 1
    booleanSignedExprEval v (q1ShiftedSchurWeightExpr q slot) =
      if slot = 0 then 3*R*(R-Y)*(5*R+Y)
      else (R+2*Y)^2*(R-X) := q1_shifted_schur_weight_expr_value

private theorem expected_literal_values :
    ∀ (N : ℕ) [NeZero N] (k l : Fin N) (e : Fin 2) (q : ℕ) (slot : Fin 2),
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    let x := q1NodalGreenInput N k l (0,e)
    q1ShiftedSchurProducedWeight N N.size q slot x =
      (if slot=0 then 3*R*(R-Y)*(5*R+Y) else (R+2*Y)^2*(R-X)) ∧
    q1ShiftedSchurProducedDelta N N.size q slot x = R+2*Y :=
  q1_shifted_schur_produced_literal_values

private theorem expected_full_cosine_error :
    ∀ (N : ℕ) [NeZero N] (k l : Fin N) (e : Fin 2) (q : ℕ),
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let d : ℝ := (2:ℝ)^q
    let x : ℝ := (2*(A:ℝ)^2-d^2)/d^2
    let y : ℝ := d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ)/d^2
    let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧
      |x-q1PeriodicCos N k| ≤ 4*eps ∧
      |y-q1PeriodicCos (2*N) (q1AliasIndex N e l)| ≤ eps :=
  q1_shifted_schur_full_cosine_error

private theorem expected_precision_margin : ∀ Q : ℕ,
    4*(2/(2:ℝ)^(Q+4)+1/(2:ℝ)^(Q+4)+1/(2:ℝ)^((Q+4)+2)) ≤
      1/(2:ℝ)^Q := q1_shifted_schur_full_cosine_precision_margin

-- The semantic result above is consumed by the actual reversible word,
-- with all source bits retained and output XOR/carry scratch returned.
example (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg ((q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1))) :
    let P := q1ShiftedSchurWeightProgram N n q slot
    let M := q1NodalGreenInputWidth n
    let O := (q1ShiftedSchurWeightWidth q slot+1)+(q1ShiftedSchurDeltaWidth q+1)
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x
      (fun j => y j ^^ q1ShiftedSchurWeightResult N n q slot x j)) :=
  boolean_dag_basis _ _ _ _

-- A one-cell longitudinal coarse constant remains in the positive transverse
-- Nyquist branch. Endpoint weight is positive and the actual beta sign negative.
example : q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1)) = 24 ∧
    q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,1)) = -1 := by
  have h := q1_shifted_schur_produced_literal_values 1 0 0 1 0 0
  exact h

-- The same actual graph's difference weight vanishes at k=0, while retaining
-- the negative delta sideband for the nonsquared harmonic coefficient.
example : q1ShiftedSchurProducedWeight 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1)) = 0 ∧
    q1ShiftedSchurProducedDelta 1 1 0 1 (q1NodalGreenInput 1 0 0 (0,1)) = -1 := by
  have h := q1_shifted_schur_produced_literal_values 1 0 0 1 0 1
  exact h

-- At literal transverse zero all S weights vanish on the longitudinal zero.
-- This is the separate singular branch, not a normalized positive column.
example : q1ShiftedSchurProducedWeight 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0)) = 0 ∧
    q1ShiftedSchurProducedDelta 1 1 0 0 (q1NodalGreenInput 1 0 0 (0,0)) = 3 := by
  have h := q1_shifted_schur_produced_literal_values 1 0 0 0 0 0
  exact h

-- Minimal representation countercheck: the primitive half-angle and original
-- full cosine at this legal label differ. A direct raw-cosine substitution fails.
example : q1AliasCos 4 (2 : Fin 4) = 0 ∧ q1PeriodicCos 4 (2 : Fin 4) = -1 := by
  change Real.cos (Real.pi*2/4) = 0 ∧ Real.cos (2*Real.pi*2/4) = -1
  rw [show Real.pi*(2:ℝ)/4 = Real.pi/2 by ring,
    show (2:ℝ)*Real.pi*2/4 = Real.pi by ring,Real.cos_pi_div_two,Real.cos_pi]
  exact ⟨rfl,rfl⟩

#print axioms q1_nodal_green_literal_source_values
#print axioms q1_shifted_schur_weight_native_resources
#print axioms q1_shifted_schur_weight_expr_value
#print axioms q1_shifted_schur_produced_literal_values
#print axioms q1_shifted_schur_full_cosine_error
#print axioms q1_shifted_schur_full_cosine_precision_margin

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
