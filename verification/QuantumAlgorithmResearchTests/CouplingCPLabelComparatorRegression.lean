import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelLayout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Exact growing-register threshold consumer, with physical syntax and bit order. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPLabelComparator
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) :
    finiteWordLegal N (labelComparator label flag work n) = true ∧
      QueryCount (finiteCodeCircuit N (labelComparator label flag work n)) = 0 ∧
      GateCount (finiteCodeCircuit N (labelComparator label flag work n)) = labelComparatorCost label n ∧
      ∀ x : Reg N, (∀ w ∈ work, x w = false) →
        Run 1 (finiteCodeCircuit N (labelComparator label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x < n))) :=
  label_comparator_endpoint label hinj flag work hd hw n hn

-- Consume the actual graph compiler layout and ceil-log label width. No
-- comparison matrix, wire-disjointness oracle or free AND gate is supplied.
example (n degree : ℕ) (hn : 0 < n) :
    let q := (n - 1).size
    let label := compilerLabelWire n q degree
    let flag := compilerFlag n q degree
    let work := compilerWork n q degree
    finiteWordLegal (compilerQubits n q degree) (compilerComparator n degree) = true ∧
      QueryCount (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) = 0 ∧
      GateCount (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) =
        labelComparatorCost label n ∧
      ∀ x : Reg (compilerQubits n q degree), (∀ w ∈ work, x w = false) →
        Run 1 (finiteCodeCircuit (compilerQubits n q degree) (compilerComparator n degree)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x < n))) :=
  compiler_label_comparator_endpoint n degree hn

-- Exact twenty-instruction output of the separately executed Python emitter
-- for n=3, label=[13,14], flag=9, work=[10,11,12]. This data check connects
-- the typed model to actual finite syntax, independently of the matrix proof.
example : compilerComparator 3 2 =
    [.x 13, .h 9, .cx 14 9, .tdg 9, .cx 13 9, .t 9, .cx 14 9, .tdg 9,
      .cx 13 9, .t 14, .t 9, .h 9, .cx 13 14, .t 13, .tdg 14, .cx 13 14,
      .x 13, .x 14, .cx 14 9, .x 14] := by decide +kernel

-- The physical label's low wire is its least significant bit.
example : labelValue (compilerLabelWire 3 2 2) (fun w => decide (w.val = 13)) = 1 := by decide
example : labelValue (compilerLabelWire 3 2 2) (fun w => decide (w.val = 14)) = 2 := by decide
example : compilerQubits 1 (labelBits 1) 0 = 9 := by decide

example (n degree : ℕ) :
    GateCount (finiteCodeCircuit (compilerQubits n (labelBits n) degree)
      (compilerComparator n degree)) ≤ 1 + labelBits n * (32 * labelBits n + 1) :=
  compilerComparator_gate_bound n degree

#print axioms compilerComparator_gate_bound
#print axioms label_comparator_endpoint
#print axioms compiler_label_comparator_endpoint
#print axioms label_control_prefix_endpoint

end Tests.CouplingCPLabelComparator
