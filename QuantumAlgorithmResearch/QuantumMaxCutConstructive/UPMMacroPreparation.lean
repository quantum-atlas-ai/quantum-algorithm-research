import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualPureHybridTarget
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Concepts.OperatorErrors.Robustness
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownQubitEuler
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Exact local macro circuits for the actual UPM pure blocks

Three determinant-one one-qubit macros and the original CNOT prepare the
exact phase-aligned matched pair. Singleton macros preserve the actual
antipodal chart choice, including its phase. These are exact real-valued
macro circuits, not words in the fixed finite alphabet or a paid compiler.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open PhysicalGlobalState BlockProductPure ActualPureHybridTarget
open WholeGraphMatchingEnergy
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem frameFromSpinor_unitary_of_trace (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (htrace : Matrix.trace (outerProduct ψ) = 1) :
    frameFromSpinor ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsum : ψ 0 * star (ψ 0) + ψ 1 * star (ψ 1) = 1 := by
    simpa only [Matrix.trace_fin_two, outerProduct_apply, Complex.star_def] using htrace
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [frameFromSpinor, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    first | simpa only [Complex.star_def, mul_comm, add_comm] using hsum | ring

theorem frameFromSpinor_det_of_trace (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (htrace : Matrix.trace (outerProduct ψ) = 1) :
    Matrix.det (frameFromSpinor ψ) = 1 := by
  simpa [Matrix.det_fin_two, frameFromSpinor, Matrix.trace_fin_two,
    outerProduct_apply, sub_neg_eq_add, mul_comm] using htrace

/-- The same normalized amplitudes as canonicalPairState, before the CNOT. -/
def schmidtSpinor (η : ℂ) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(7 : ℂ) / (Real.sqrt 50 : ℂ), η / (Real.sqrt 50 : ℂ)]

/-- S_eta has entries [[7,-conj eta],[eta,7]]/sqrt 50. -/
def schmidtGate (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  frameFromSpinor (schmidtSpinor η)

theorem schmidtSpinor_trace (η : ℂ) (hη : ‖η‖ = 1) :
    Matrix.trace (outerProduct (schmidtSpinor η)) = 1 := by
  rw [Matrix.trace_fin_two]
  change (7 / (Real.sqrt 50 : ℂ)) * (starRingEnd ℂ) (7 / (Real.sqrt 50 : ℂ)) +
    (η / (Real.sqrt 50 : ℂ)) * (starRingEnd ℂ) (η / (Real.sqrt 50 : ℂ)) = 1
  rw [canonicalPairAmplitude_mul_conj, canonicalPairAmplitude_mul_conj, hη]
  norm_num

theorem schmidtGate_unitary (η : ℂ) (hη : ‖η‖ = 1) :
    schmidtGate η ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  frameFromSpinor_unitary_of_trace _ (schmidtSpinor_trace η hη)

theorem schmidtGate_det (η : ℂ) (hη : ‖η‖ = 1) : Matrix.det (schmidtGate η) = 1 :=
  frameFromSpinor_det_of_trace _ (schmidtSpinor_trace η hη)

theorem spinorFrame_det (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) :
    Matrix.det (spinorFrame a) = 1 := by
  apply frameFromSpinor_det_of_trace
  exact DyadicSingletonPreparation.blochCoinSpinor_trace a ha 0

/-- Original Bool CNOT, transported without exchanging its control and target. -/
def pairCnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  relabelGate (Equiv.prodCongr boolEquivFin2 boolEquivFin2) CNOT

theorem pairCnot_unitary : pairCnot ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  (relabelGate_mem_unitaryGroup _ CNOT).mpr cnot_unitary

theorem schmidtGate_zero (η : ℂ) : ApplyGate (schmidtGate η) (Qatlib.Foundations.PureStateMath.Ket 0) = schmidtSpinor η := by
  ext i
  fin_cases i <;> simp [ApplyGate, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket, schmidtGate, frameFromSpinor, schmidtSpinor]

theorem cnot_schmidt (η : ℂ) :
    ApplyGate pairCnot (TensorState (schmidtSpinor η) (Qatlib.Foundations.PureStateMath.Ket 0)) = canonicalPairState η := by
  ext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, pairCnot, relabelGate, CNOT, permMatrix, cnotFlip,
      boolEquivFin2, TensorState, schmidtSpinor, Qatlib.Foundations.PureStateMath.Ket, canonicalPairState]

/-- Head-first execution: S_eta on the control, CNOT, left frame, right frame. -/
def pairCircuit (a b : Fin 3 → ℝ) (η : ℂ) : Circuit (Fin 2 × Fin 2) :=
  [.gate (TensorGate (schmidtGate η) 1), .gate pairCnot,
   .gate (TensorGate (spinorFrame a) 1), .gate (TensorGate 1 (spinorFrame b))]

theorem pairCircuit_unitary (a b : Fin 3 → ℝ) (η : ℂ)
    (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1) (hη : ‖η‖ = 1) :
    IsUnitaryCircuit (pairCircuit a b η) := by
  simp only [pairCircuit, isUnitaryCircuit_gate, isUnitaryCircuit_nil, and_true]
  exact ⟨tensorGate_unitary (schmidtGate_unitary η hη) (Submonoid.one_mem _),
    pairCnot_unitary, tensorGate_unitary (spinorFrame_correct a ha).1 (Submonoid.one_mem _),
    tensorGate_unitary (Submonoid.one_mem _) (spinorFrame_correct b hb).1⟩

theorem pairCircuit_counts (a b : Fin 3 → ℝ) (η : ℂ) :
    QueryCount (pairCircuit a b η) = 0 ∧ GateCount (pairCircuit a b η) = 4 := by
  exact ⟨rfl, rfl⟩

theorem run_pairCircuit (a b : Fin 3 → ℝ) (η : ℂ) :
    Run 1 (pairCircuit a b η) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)) = framedPairState a b η := by
  simp only [pairCircuit, run_gate, run_nil]
  rw [applyGate_tensorGate, schmidtGate_zero, applyGate_one, cnot_schmidt]
  rw [← applyGate_mul, tensorGate_mul, Matrix.one_mul, Matrix.mul_one]
  rfl

def matchedCircuit (a b : Fin 3 → ℝ) : Circuit (Fin 2 × Fin 2) :=
  pairCircuit a b (alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b)))

theorem run_matchedCircuit (a b : Fin 3 → ℝ) :
    Run 1 (matchedCircuit a b) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)) = matchedPairState a b :=
  run_pairCircuit a b _

theorem matchedCircuit_unitary_and_counts (a b : Fin 3 → ℝ)
    (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1) :
    IsUnitaryCircuit (matchedCircuit a b) ∧ QueryCount (matchedCircuit a b) = 0 ∧
      GateCount (matchedCircuit a b) = 4 :=
  ⟨pairCircuit_unitary a b _ ha hb (alignedPhase_norm _), pairCircuit_counts a b _⟩

/-- Choosing the signed chart gives the literal singleton amplitude, with no
unproved identification of antipodal spinor phases. -/
def singletonGate (a : Fin 3 → ℝ) (label : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinorFrame (if label = 0 then a else fun k => -a k)

theorem singletonGate_zero (a : Fin 3 → ℝ) (label : Fin 2) :
    ApplyGate (singletonGate a label) (Qatlib.Foundations.PureStateMath.Ket 0) = blochCoinSpinor a label := by
  ext i
  fin_cases i
  all_goals simp only [singletonGate, blochCoinSpinor]
  all_goals split_ifs <;>
    simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket,
      spinorFrame, frameFromSpinor]

theorem singletonGate_unitary (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (label : Fin 2) :
    singletonGate a label ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply (spinorFrame_correct _ ?_).1
  split_ifs
  · exact ha
  · simpa only [neg_sq] using ha

/-- The exact UPM block product now uses executed local macro blocks on
the same actual singleton labels. This is not yet a fixed-word compiler. -/
theorem upmVector_eq_executed_blocks {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (M : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) :
    upmVector vb M d single =
      blockVector (fun v => ApplyGate (singletonGate (vb v)
        (DyadicSingletonPreparation.labels n d single v)) (Qatlib.Foundations.PureStateMath.Ket 0))
        (fun p => Run 1 (matchedCircuit (vb p.1) (vb p.2)) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0))) M := by
  simp only [singletonGate_zero, run_matchedCircuit]
  rfl

/-- The retained actual positive-integer matching is assembled from the
executed blocks. Validity and pair purity are derived from the selector. -/
theorem selected_matchedPath_eq_executed_blocks {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (vb : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vb v k ^ 2 = 1)
    (upper : E → ℚ) (omega : ℚ) (homega : 0 < omega)
    (hupper : ∀ e, blochInner (vb (src e)) (vb (dst e)) ≤ (upper e : ℝ))
    (jSolver : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (d : ℕ) (single : Reg (n * d)) :
    let M := GeneralGraphStateRounding.graphMatchingCandidate src dst
      (ConservativeMatchingRounding.positiveIntegerMatching src dst upper omega jSolver)
    MatchedSingletonPreparation.matchedPath vb M d single =
      outerProduct (blockVector
        (fun v => ApplyGate (singletonGate (vb v)
          (DyadicSingletonPreparation.labels n d single v)) (Qatlib.Foundations.PureStateMath.Ket 0))
        (fun p => Run 1 (matchedCircuit (vb p.1) (vb p.2)) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0))) M) := by
  dsimp only
  rw [← upmVector_eq_executed_blocks]
  exact matchedPath_eq_outerProduct vb hv _
    (GeneralGraphStateRounding.graphMatchingCandidate_isValid src dst hne _)
    (fun p hp => selected_filteredPair_pure src dst vb upper omega homega hupper jSolver p hp)
    d single

/-- Matrix of the same three macros and exact CNOT, in execution order. -/
def pairOperator (S A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  TensorGate A B * (pairCnot * TensorGate S 1)

theorem pairOperator_apply (a b : Fin 3 → ℝ) (η : ℂ) :
    ApplyGate (pairOperator (schmidtGate η) (spinorFrame a) (spinorFrame b))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)) = framedPairState a b η := by
  simp only [pairOperator, applyGate_mul]
  rw [applyGate_tensorGate, schmidtGate_zero, applyGate_one, cnot_schmidt]
  rfl

/-- Three unitary macro errors add, with no ambient-dimension factor and
no charge for the unchanged CNOT. -/
theorem pairOperator_error (S A B T C D : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖pairOperator S A B - pairOperator T C D‖ ≤ ‖S - T‖ + ‖A - C‖ + ‖B - D‖ := by
  have htail : ‖pairCnot * TensorGate S 1 - pairCnot * TensorGate T 1‖ ≤ ‖S - T‖ := by
    have h := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error pairCnot (TensorGate S 1)
      pairCnot (TensorGate T 1) (Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one pairCnot_unitary)
      (Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one (tensorGate_unitary hT (Submonoid.one_mem _)))
    simpa only [(l2_tensor_ancilla_error (J := Fin 2) S T).1, sub_self, norm_zero,
      add_zero] using h
  have hframes : ‖TensorGate A B - TensorGate C D‖ ≤ ‖A - C‖ + ‖B - D‖ := by
    refine (l2_kronecker_two_factor_error A C B D).trans ?_
    rw [l2_norm_unitary_eq_one hB, l2_norm_unitary_eq_one hC, mul_one, one_mul]
  have h := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error (TensorGate A B)
    (pairCnot * TensorGate S 1) (TensorGate C D) (pairCnot * TensorGate T 1)
    (Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one (tensorGate_unitary hA hB))
    (Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one
      (mul_mem pairCnot_unitary (tensorGate_unitary hT (Submonoid.one_mem _))))
  exact h.trans ((add_le_add htail hframes).trans_eq (by ring))

theorem pairOperator_smul (S A B : Matrix (Fin 2) (Fin 2) ℂ) (cs ca cb : ℂ) :
    pairOperator (cs • S) (ca • A) (cb • B) = (ca * cb * cs) • pairOperator S A B := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  simp only [pairOperator, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨k₁, k₂⟩ _
  apply Finset.sum_congr rfl
  rintro ⟨l₁, l₂⟩ _
  simp only [tensorGate_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The exact phase chosen for each macro propagates to a harmless overall
phase of the complete pair. No controlled arbitrary phase macro is used. -/
theorem pairOperator_projective_error (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 3 → ℝ) (η cs ca cb : ℂ)
    (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1)
    (hη : ‖η‖ = 1) (hcs : ‖cs‖ = 1) (hca : ‖ca‖ = 1) (hcb : ‖cb‖ = 1)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    IsUnitaryCircuit (pairCircuit a b η) ∧ ‖ca * cb * cs‖ = 1 ∧
    ‖pairOperator S A B - (ca * cb * cs) •
        pairOperator (schmidtGate η) (spinorFrame a) (spinorFrame b)‖ ≤
      ‖S - cs • schmidtGate η‖ + ‖A - ca • spinorFrame a‖ + ‖B - cb • spinorFrame b‖ := by
  refine ⟨pairCircuit_unitary a b η ha hb hη, by simp [hca, hcb, hcs], ?_⟩
  rw [← pairOperator_smul]
  exact pairOperator_error S A B _ _ _ hA hB
    (smul_mem_unitaryGroup hcs (schmidtGate_unitary η hη))
    (smul_mem_unitaryGroup hca (spinorFrame_correct a ha).1)

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
