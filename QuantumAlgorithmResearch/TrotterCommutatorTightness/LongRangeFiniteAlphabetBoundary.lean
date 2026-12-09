import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePhysicalProviderStep
import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A consumer of the Frozen full-phase finite-alphabet obstruction. A legal
traceful onsite Hamiltonian already prevents an arbitrary-accuracy instantiation
of the paid provider contract by the specified H/X/T/Tdg/CX alphabet alone.
This is neither a new determinant proof nor an obstruction to every alphabet. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open scoped Classical BigOperators Matrix.Norms.L2Operator

def finiteAlphabetAngle : ℝ := 2*Real.arctan (1/2)

theorem finiteAlphabetAngle_bounds : 0 < finiteAlphabetAngle ∧ finiteAlphabetAngle < 1 := by
  have hp : 0 < Real.arctan (1/2) := Real.arctan_pos.mpr (by norm_num)
  have ht := Real.lt_tan hp (Real.arctan_lt_pi_div_two (1/2))
  rw [Real.tan_arctan] at ht
  constructor <;> unfold finiteAlphabetAngle <;> linarith

def finiteAlphabetHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  (-finiteAlphabetAngle) • 1

theorem finiteAlphabetHamiltonian_isHermitian : finiteAlphabetHamiltonian.IsHermitian := by
  exact Matrix.isHermitian_one.smul (show IsSelfAdjoint (-finiteAlphabetAngle) from rfl)

theorem finiteAlphabetHamiltonian_norm_le_one : ‖finiteAlphabetHamiltonian‖ ≤ 1 := by
  simp only [finiteAlphabetHamiltonian,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_neg]
  rw [abs_of_pos finiteAlphabetAngle_bounds.1]
  exact finiteAlphabetAngle_bounds.2.le

private theorem finiteAlphabet_scalar_phase :
    Complex.exp ((finiteAlphabetAngle : ℂ)*Complex.I)=finiteGaussianScalar := by
  have h := (rational_cayley_unit_phase_and_angle (1/2)).2
  norm_num [gaussianRatComplex,cayleyRat] at h
  unfold finiteAlphabetAngle
  push_cast
  rw [← h]
  unfold finiteGaussianScalar
  ring

/-- The actual provider target at the positive rational time one is the exact
Gaussian scalar unitary used by the existing Frozen gap theorem. -/
theorem finiteAlphabetHamiltonian_exp :
    NormedSpace.exp ((1 : ℝ) • ((-Complex.I) • finiteAlphabetHamiltonian))=
      finiteGaussianScalar • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs : (1 : ℝ) • ((-Complex.I) • finiteAlphabetHamiltonian)=
      ((finiteAlphabetAngle : ℂ)*Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [one_smul,finiteAlphabetHamiltonian,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  have he := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ)
    (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) ((finiteAlphabetAngle : ℂ)*Complex.I)
  simp only [Algebra.algebraMap_eq_smul_one] at he
  rw [← Complex.exp_eq_exp_ℂ,finiteAlphabet_scalar_phase] at he
  rw [hs]
  exact he.symm

def finiteAlphabetBasis : Reg 1 ≃ Fin 2 := bitVecEquiv 1

/-- Every actual code instruction is retained. Reversal converts Frozen's
head-first execution to the local provider's List.prod convention. -/
def finiteAlphabetLocalWord (gs : List FiniteGateCode) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  gs.reverse.map (fun g => relabelGate finiteAlphabetBasis (finiteCodeMatrix 1 g))

theorem finiteAlphabetLocalWord_length (gs : List FiniteGateCode) :
    (finiteAlphabetLocalWord gs).length=gs.length := by
  simp only [finiteAlphabetLocalWord,List.length_map,List.length_reverse]

theorem finiteAlphabetLocalWord_prod (gs : List FiniteGateCode) :
    (finiteAlphabetLocalWord gs).prod=relabelGate finiteAlphabetBasis (finiteCodeWordMatrix 1 gs) := by
  induction gs with
  | nil =>
    simp only [finiteAlphabetLocalWord,List.reverse_nil,List.map_nil,List.prod_nil,finiteCodeWordMatrix,
      List.foldl_nil,CircuitRelabel.relabelGate_one]
  | cons g gs ih =>
    simp only [finiteAlphabetLocalWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one] at *
    rw [ih,finite_phase_word_cons,CircuitRelabel.relabelGate_mul]

theorem finiteAlphabetLocalWord_factors_unitary (gs : List FiniteGateCode)
    (hg : finiteWordLegal 1 gs=true) :
    ∀ U ∈ finiteAlphabetLocalWord gs, U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro U hU
  obtain ⟨g,hgmem,rfl⟩ := List.mem_map.mp hU
  apply (relabelGate_mem_unitaryGroup _ _).mpr
  exact finiteCodeMatrix_unitary 1 g ((List.all_eq_true.mp hg) g (List.mem_reverse.mp hgmem))

/-- Existing Frozen determinant separation, transported through the actual
Bool-register/Fin-2 equivalence and the genuine local exponential target. -/
theorem finiteAlphabetLocalWord_gap (gs : List FiniteGateCode) (hg : finiteWordLegal 1 gs=true) :
    (1/32 : ℝ) ≤ ‖(finiteAlphabetLocalWord gs).prod-
      NormedSpace.exp ((1 : ℝ) • ((-Complex.I) • finiteAlphabetHamiltonian))‖ := by
  have hscalar : relabelGate finiteAlphabetBasis finiteGaussianScalarGate=
      finiteGaussianScalar • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (Matrix.reindexAlgEquiv ℂ ℂ finiteAlphabetBasis)
      (finiteGaussianScalar • (1 : Matrix (Reg 1) (Reg 1) ℂ))=_
    rw [map_smul,map_one]
  rw [finiteAlphabetLocalWord_prod,finiteAlphabetHamiltonian_exp,← hscalar,l2_norm_relabelGate_sub]
  exact (finite_gaussian_scalar_obstruction.2.2 gs hg).1

/-- This paid contract cannot be implemented by legal words of this particular
alphabet for all positive rational times at an error strictly below 1/32.
Only its q=1 instance is used; no obligation is imposed on unvisited pairs. -/
theorem finiteAlphabet_no_physicalProviderContract
    (codes : ℚ → List FiniteGateCode)
    (hlegal : ∀ q : ℚ, 0 < q → finiteWordLegal 1 (codes q)=true)
    (B : Fin 1 × Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (pair : Fin 1 × Fin 1 → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (eta : ℝ) (heta : eta < 1/32) :
    ¬ PhysicalProviderContract (fun _ : Fin 1 => finiteAlphabetHamiltonian) B
      (fun _ : Fin 1 => fun q => finiteAlphabetLocalWord (codes q)) pair (.inl 0) eta := by
  intro h
  have herr := h.2.2 (1 : ℚ) (by norm_num)
  have hgap := finiteAlphabetLocalWord_gap (codes 1) (hlegal 1 (by norm_num))
  norm_num only [Rat.cast_one] at herr
  linarith

#print axioms finiteAlphabetAngle
#print axioms finiteAlphabetAngle_bounds
#print axioms finiteAlphabetHamiltonian
#print axioms finiteAlphabetHamiltonian_isHermitian
#print axioms finiteAlphabetHamiltonian_norm_le_one
#print axioms finiteAlphabetHamiltonian_exp
#print axioms finiteAlphabetBasis
#print axioms finiteAlphabetLocalWord
#print axioms finiteAlphabetLocalWord_length
#print axioms finiteAlphabetLocalWord_prod
#print axioms finiteAlphabetLocalWord_factors_unitary
#print axioms finiteAlphabetLocalWord_gap
#print axioms finiteAlphabet_no_physicalProviderContract
end TrotterLongRangeResearch
