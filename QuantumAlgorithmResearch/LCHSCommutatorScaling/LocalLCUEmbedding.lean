import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalEmbedding
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalPauliSelect
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual local SELECT and numerical PREPARE sandwich intertwine the
original three-label LCU word on every embedded coherent state. No coefficient
mass, approximation budget, or anticommutation premise is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical

/-- Each SELECT instruction is its actual unitary finite table, lifted to the
same clean workspace. -/
theorem localPhysicalSelectWord_wellFormed (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) :
    WellFormedAdjointCircuit (localPhysicalSelectWord n p q c h d) := by
  intro V hV
  change Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate V ∈ (localPauliSelectCodes n p q c h d).reverse.map
    (fun g => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (localPhysicalLift n (localSelectMatrix g))) at hV
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hV
  have he : localPhysicalLift n (localSelectMatrix g) = V := Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate.inj hg
  rw [← he]
  exact localPhysicalLift_unitary n _ (localSelectMatrix_unitary g)

/-- Reversing the chronological SELECT list supplies the exact product-order
word, including all phases and the coherent label embedding. -/
theorem localPhysicalSelectWord_intertwine (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    evaluate O (localPhysicalSelectWord n p q c h d) *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n
        (select (phaseAbsorbed (rationalRescaledCoefficients c h d)
          (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q))) *ᵥ ψ) := by
  let codes := localPauliSelectCodes n p q c h d
  let actualO := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
    (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
  have hbase : evaluate (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ)
      ((codes.map localSelectMatrix).reverse.map Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate) =
        localSelectWordMatrix codes := by
    apply Matrix.ext_iff_mulVec.mpr
    intro φ
    rw [local_reverse_gates_apply]
    simpa only [List.map_map, Function.comp_def, localSelectCircuit] using
      localSelectCircuit_run codes φ
  have heval : evaluate O (localPhysicalSelectWord n p q c h d) =
      localPhysicalLift n (localSelectWordMatrix codes) := by
    have hh := localPhysicalLift_fixedWord n O (codes.map localSelectMatrix)
    rw [hbase] at hh
    simpa only [localPhysicalSelectWord, codes, List.map_reverse, List.map_map,
      Function.comp_def] using hh
  obtain ⟨_, _, _, _, _, _, _, hselect, _⟩ := local_pauli_select_actual n p q c h d
  have hpadding : localSelectWordMatrix codes * localLabelDataPadding n =
      localLabelDataPadding n * actualO := by
    apply Matrix.ext_iff_mulVec.mpr
    intro φ
    have hh := hselect φ
    rw [localSelectCircuit_run] at hh
    simpa only [Matrix.mulVec_mulVec] using hh
  rw [heval]
  exact localPhysicalEmbed_intertwine n _ _ hpadding ψ

/-- Local gatewise validity includes both actual numerical PREPARE directions. -/
theorem localPhysicalLCUWord_wellFormed (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ) :
    WellFormedAdjointCircuit (localPhysicalLCUWord n p q c h d b) := by
  have hp := localPhysicalPrepareWord_wellFormed n c h d b
  have hs := localPhysicalSelectWord_wellFormed n p q c h d
  simp only [localPhysicalLCUWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.append_iff,
    hp.adjointCircuit, hs, hp, and_self]

/-- The complete local sandwich implements the same rational numerical LCU
word, with its own actual adjoint PREPARE and arbitrary coherent input. -/
theorem localPhysicalLCUWord_intertwine (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    evaluate O (localPhysicalLCUWord n p q c h d b) *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n
        (evaluate (select (phaseAbsorbed (rationalRescaledCoefficients c h d)
          (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q))))
          (rationalWeightLCUWord (Reg n) (rationalRescaledWeights c h d) b) *ᵥ ψ) := by
  let w := rationalRescaledWeights c h d
  let P := evaluate O (localPhysicalPrepareWord n c h d b)
  let V := TensorGate (rationalWeightPrepare w b) (1 : Matrix (Reg n) (Reg n) ℂ)
  let actualO := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
    (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
  have hP : P ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ :=
    (localPhysicalPrepareWord_wellFormed n c h d b).evaluate_unitary hO
  have hprepare : rationalWeightPrepare w b ∈ Matrix.unitaryGroup (Option (Fin 2)) ℂ :=
    (rationalWeightWord_wellFormed w b).evaluate_unitary (by simp)
  have hV : V ∈ Matrix.unitaryGroup (Option (Fin 2) × Reg n) ℂ :=
    tensorGate_unitary hprepare (by simp)
  have hp : ∀ φ, P *ᵥ localPhysicalEmbed n φ = localPhysicalEmbed n (V *ᵥ φ) :=
    localPhysicalPrepareWord_intertwine n c h d b O
  have hpadj := local_adjoint_intertwine (localPhysicalEmbed n) P V hP hV hp
  rw [localPhysicalLCUWord, evaluate_append, evaluate_append, evaluate_adjointCircuit,
    rationalLCUWord_evaluate]
  change (Pᴴ * evaluate O (localPhysicalSelectWord n p q c h d) * P) *ᵥ
      localPhysicalEmbed n ψ = localPhysicalEmbed n ((Vᴴ * actualO * V) *ᵥ ψ)
  simp only [← Matrix.mulVec_mulVec]
  rw [hp, localPhysicalSelectWord_intertwine, hpadj]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
