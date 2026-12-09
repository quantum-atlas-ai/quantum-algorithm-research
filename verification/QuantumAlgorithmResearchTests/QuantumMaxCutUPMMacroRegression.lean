import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState WholeGraphMatchingEnergy BlockProductPure ActualPureHybridTarget
open UPMMacroPreparation GeneralGraphStateRounding ConservativeMatchingRounding

-- Nonreal relative phase: the CNOT must put eta, not its conjugate, on 11.
example : ApplyGate pairCnot (TensorState (schmidtSpinor Complex.I) (Qatlib.Foundations.PureStateMath.Ket 0)) (1, 1) =
    Complex.I / (Real.sqrt 50 : ℂ) := by
  rw [cnot_schmidt]
  simp [canonicalPairState]

example (a b : Fin 3 → ℝ) (η : ℂ) :
    Run 1 (pairCircuit a b η) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)) = framedPairState a b η :=
  run_pairCircuit a b η

example (a b : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1) :
    IsUnitaryCircuit (matchedCircuit a b) ∧ QueryCount (matchedCircuit a b) = 0 ∧
      GateCount (matchedCircuit a b) = 4 := matchedCircuit_unitary_and_counts a b ha hb

example (η : ℂ) (hη : ‖η‖ = 1) (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) :
    Matrix.det (schmidtGate η) = 1 ∧ Matrix.det (spinorFrame a) = 1 :=
  ⟨schmidtGate_det η hη, spinorFrame_det a ha⟩

-- Both labels preserve the actual chart amplitudes, rather than silently
-- identifying the antipodal spinor with the second column of the first frame.
example (a : Fin 3 → ℝ) : ApplyGate (singletonGate a 1) (Qatlib.Foundations.PureStateMath.Ket 0) =
    cartesianSpinor (fun k => -a k) := singletonGate_zero a 1

example (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (label : Fin 2) :
    singletonGate a label ∈ Matrix.unitaryGroup (Fin 2) ℂ := singletonGate_unitary a ha label

-- Actual positive-integer filtering supplies validity and pure matched blocks.
example {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (vb : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vb v k ^ 2 = 1)
    (upper : E → ℚ) (omega : ℚ) (homega : 0 < omega)
    (hupper : ∀ e, blochInner (vb (src e)) (vb (dst e)) ≤ (upper e : ℝ))
    (jSolver : GraphMatchingIndex src dst) (d : ℕ) (single : Reg (n * d)) :
    let M := graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)
    MatchedSingletonPreparation.matchedPath vb M d single =
      outerProduct (blockVector
        (fun v => ApplyGate (singletonGate (vb v)
          (DyadicSingletonPreparation.labels n d single v)) (Qatlib.Foundations.PureStateMath.Ket 0))
        (fun p => Run 1 (matchedCircuit (vb p.1) (vb p.2)) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0))) M) :=
  selected_matchedPath_eq_executed_blocks src dst hne vb hv upper omega homega hupper jSolver d single

-- Projective macro approximations contribute their three errors. The phase
-- product is certified unit modulus; the exact CNOT adds no error term.
example (S A B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3 → ℝ) (cs ca cb : ℂ)
    (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1)
    (hcs : ‖cs‖ = 1) (hca : ‖ca‖ = 1) (hcb : ‖cb‖ = 1)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let η := alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b))
    IsUnitaryCircuit (pairCircuit a b η) ∧ ‖ca * cb * cs‖ = 1 ∧
      ‖pairOperator S A B - (ca * cb * cs) •
        pairOperator (schmidtGate η) (spinorFrame a) (spinorFrame b)‖ ≤
      ‖S - cs • schmidtGate η‖ + ‖A - ca • spinorFrame a‖ + ‖B - cb • spinorFrame b‖ :=
  pairOperator_projective_error S A B a b _ cs ca cb ha hb (alignedPhase_norm _) hcs hca hcb hA hB
