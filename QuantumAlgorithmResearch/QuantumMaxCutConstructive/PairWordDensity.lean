import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! Density estimates for the actual reciprocal-precision opcode lists.
The local result starts in the two-qubit zero state. The ambient-register
result compares the actual decoded gate list with the original ideal four-gate
sequence on the same arbitrary normalized input, including entanglement with
other register wires. The ideal output of an arbitrary input is not asserted
to be the fixed matched-pair state. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordDensity
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
noncomputable section

abbrev Vec := VectorNormRadiusData.Vec

def direction (x : Vec) : Fin 3 → ℝ :=
  RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)

def schmidtMatrix (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  LocalMacroCompiler.oneWordMatrix (SchmidtReciprocalData.codes N rho x y)

def frameMatrix (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  LocalMacroCompiler.oneWordMatrix (ReciprocalFrameData.codes N rho x)

/-- The matrices named in this assertion are exactly those of the original
reciprocal Schmidt and frame opcode lists, with the same N and input data. -/
theorem local_pair_quality (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (direction x) (direction y)))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    let output := UPMDensityError.pairOutput (schmidtMatrix N rho x y)
      (frameMatrix N rho x) (frameMatrix N rho y)
    output.PosSemidef ∧ Matrix.trace output = 1 ∧
      (output - outerProduct (matchedPairState (direction x) (direction y))).traceNorm ≤ 6 * ζ := by
  have hs := SchmidtReciprocalData.compile_schmidt N rho x y hN hρ hx hy hg
  have hf := PairFrameJoinData.frame_guarantees N rho x y hN hρ hx hy
  have he := PairFrameJoinData.frame_errors_lt_tolerance N rho x y ζ hN hρ hx hy hζ
  have hS := LocalMacroCompiler.oneWordMatrix_unitary (SchmidtReciprocalData.codes N rho x y)
  have hA := LocalMacroCompiler.oneWordMatrix_unitary (ReciprocalFrameData.codes N rho x)
  have hB := LocalMacroCompiler.oneWordMatrix_unitary (ReciprocalFrameData.codes N rho y)
  have ha := RationalDirectionIntervals.exactDirection_unit (VectorNormRadiusData.values x)
  have hb := RationalDirectionIntervals.exactDirection_unit (VectorNormRadiusData.values y)
  have herrorS : ‖schmidtMatrix N rho x y - SchmidtReciprocalData.phase N rho x y •
      UPMMacroPreparation.schmidtGate (alignedPhase
        (spinorWedge (cartesianSpinor (direction x)) (cartesianSpinor (direction y))))‖ ≤ ζ := by
    have h := (lt_of_lt_of_le hs.2.1 hζ).le
    simpa only [schmidtMatrix, direction, RationalSchmidtCoordinates.targetPhase,
      RationalSchmidtCoordinates.wedge] using h
  have herrorA : ‖frameMatrix N rho x - ReciprocalFrameData.phase N rho x •
      spinorFrame (direction x)‖ ≤ ζ := he.1.le
  have herrorB : ‖frameMatrix N rho y - ReciprocalFrameData.phase N rho y •
      spinorFrame (direction y)‖ ≤ ζ := he.2.le
  exact UPMDensityError.pairOutput_traceNorm_le_six _ _ _ hS hA hB _ _ ha hb
    _ _ _ hs.1 hf.1.1 hf.2.1 ζ herrorS herrorA herrorB

open LocalMacroCompiler FixedGateExecution MatchingAugmentedSDP

/-- Operator accumulation gives a full trace-norm estimate on the same
arbitrary input; only the phase-product identity is reused from the
zero-input state theorem. -/
theorem program_traceNorm_input {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1)
    (ψ : QState (Fin n → Fin 2)) (hψ : Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (program steps)) ψ) -
      outerProduct (Run 1 (targetCircuit steps) ψ)).traceNorm ≤
        2 * (steps.map error).sum := by
  rw [run_program, run_targetCircuit]
  have h := UPMDensityError.projective_output_traceNorm
    (operation compiledMatrix steps) (operation targetMatrix steps)
    (operation_unitary compiledMatrix steps (fun m _ => compiledMatrix_unitary m))
    (operation_unitary targetMatrix steps (fun m hm => targetMatrix_unitary m (hlegal m hm)))
    (steps.map phase).prod (program_state_error steps hlegal hphase).1 ψ hψ
  exact h.trans (mul_le_mul_of_nonneg_left (program_operator_error steps hlegal hphase) (by norm_num))

/-- The original ideal pair gate sequence is independent of precision,
radius, selected opcode lists and projective phases. -/
def idealCircuit {d : ℕ} (u v : Fin d) (hne : u ≠ v) (x y : Vec) :
    Circuit (Fin d → Fin 2) :=
  [.gate (embedOneQubit u (UPMMacroPreparation.schmidtGate
      (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))),
   .gate (localMatrix (.inr ⟨(u,v),hne⟩)),
   .gate (embedOneQubit u (spinorFrame (direction x))),
   .gate (embedOneQubit v (spinorFrame (direction y)))]

/-- Proof-side macros carry exactly the three produced opcode lists and
their original projective phases. No oracle selects these lists. -/
def macroSteps {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : List (Macro d) :=
  [.inl ⟨u, UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
      (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)),
      SchmidtReciprocalData.codes N rho x y, SchmidtReciprocalData.phase N rho x y⟩,
   .inr ⟨(u,v),hne⟩,
   .inl ⟨u, spinorFrame (direction x),
      ReciprocalFrameData.codes N rho x, ReciprocalFrameData.phase N rho x⟩,
   .inl ⟨v, spinorFrame (direction y),
      ReciprocalFrameData.codes N rho y, ReciprocalFrameData.phase N rho y⟩]

theorem program_macroSteps {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    program (macroSteps u v hne N rho x y) = PairWordData.gates u v hne N rho x y := by
  simp [program, macroSteps, compiledWord, PairWordData.gates, PairWordData.schmidtGates,
    CnotFrameSuffixData.gates, CnotFrameSuffixData.cnotGates, PairFrameJoinData.gates,
    PairFrameJoinData.leftGates, PairFrameJoinData.rightGates]

theorem targetCircuit_macroSteps {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    targetCircuit (macroSteps u v hne N rho x y) = idealCircuit u v hne x y := rfl

/-- The target is definitionally the original UPM pair target, independently
of the external proof-side code and phase functions used to describe it. -/
theorem idealCircuit_original {d : ℕ} (u v : Fin d) (hne : u ≠ v) (x y : Vec)
    (codes : UPMMacroAssembly.Codes d) (phases : UPMMacroAssembly.Phases d) :
    idealCircuit u v hne x y =
      targetCircuit (UPMMacroAssembly.pairSteps codes phases (direction x) (direction y) u v hne) := rfl

theorem macroSteps_legal {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    ∀ m ∈ macroSteps u v hne N rho x y, Legal m := by
  intro m hm
  simp only [macroSteps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact UPMMacroPreparation.schmidtGate_unitary _ (alignedPhase_norm _)
  · trivial
  · exact (spinorFrame_correct _ (RationalDirectionIntervals.exactDirection_unit _)).1
  · exact (spinorFrame_correct _ (RationalDirectionIntervals.exactDirection_unit _)).1

/-- All actual pair codes act on the ambient register. No tensor-product
condition is imposed on its normalized input, so spectator entanglement is
allowed. The reference is the original ideal circuit on that same input. -/
theorem global_pair_error {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (direction x) (direction y)))
    (hζ : 1/(N:ℝ) ≤ ζ) (ψ : QState (Fin d → Fin 2)) (hψ : Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (PairWordData.gates u v hne N rho x y)) ψ) -
      outerProduct (Run 1 (idealCircuit u v hne x y) ψ)).traceNorm ≤ 6*ζ := by
  have he := PairWordData.three_frame_errors N rho x y ζ hN hρ hx hy hg hζ
  have hp : ∀ m ∈ macroSteps u v hne N rho x y, ‖phase m‖ = 1 := by
    intro m hm
    simp only [macroSteps,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact he.1
    · simp [phase]
    · exact he.2.2.1
    · exact he.2.2.2.2.1
  have herr : ((macroSteps u v hne N rho x y).map error).sum ≤ 3*ζ := by
    simp only [macroSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,error,direction]
    linarith [he.2.1,he.2.2.2.1,he.2.2.2.2.2]
  have h := program_traceNorm_input (macroSteps u v hne N rho x y)
    (macroSteps_legal u v hne N rho x y) hp ψ hψ
  rw [program_macroSteps,targetCircuit_macroSteps] at h
  linarith

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordDensity
