import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLCUEmbedding
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordBoundary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordCounts
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The entire expanded local algorithm has the original numerical word's
coherent semantics, including both inverse calls and restored clean workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical

private theorem originalSelect_unitary (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q))) ∈
        Matrix.unitaryGroup (Option (Fin 2) × Reg n) ℂ := by
  apply select_unitary
  apply phaseAbsorbed_unitary
  intro j
  cases j with
  | none => simp [rationalRescaledUnitaries]
  | some j =>
    fin_cases j
    · exact regPauliString_unitary n p
    · exact regPauliString_unitary n q

private theorem originalLCU_unitary (n : ℕ) (p q : Fin n → Fin 4)
    (c h d : ℚ) (b : ℕ) :
    evaluate (select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q))))
      (rationalWeightLCUWord (Reg n) (rationalRescaledWeights c h d) b) ∈
        Matrix.unitaryGroup (Option (Fin 2) × Reg n) ℂ := by
  have hp := rationalWeightLiftWord_wellFormed (Reg n) (rationalRescaledWeights c h d) b
  have hw : WellFormedAdjointCircuit
      (rationalWeightLCUWord (Reg n) (rationalRescaledWeights c h d) b) :=
    (hp.adjointCircuit.append (by simp [WellFormedAdjointCircuit])).append hp
  exact hw.evaluate_unitary (originalSelect_unitary n p q c h d)

private theorem local_wf_repeat {I : Type} [Fintype I] [DecidableEq I]
    (word : List (AdjointStep I)) (hw : WellFormedAdjointCircuit word) (r : ℕ) :
    WellFormedAdjointCircuit (List.replicate r word).flatten := by
  induction r with
  | zero => simp
  | succ r ih => simpa only [List.replicate_succ, List.flatten_cons] using hw.append ih

/-- G41: the same numerical amplification word, now expanded into local finite
tables and clean source reflections, with the actual input calls and gate ledger. -/
theorem local_physical_word_actual :
  ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
    (c h d : ℚ) (b : ℕ) (i₀ : Reg n) (r : ℕ),
    B ∈ Matrix.unitaryGroup (Reg n) ℂ →
    let word := localPhysicalAAWord n p q c h d b i₀ r
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let source := localSourceSteps (2 + n)
      (localDataJoin n (explicitThreeLabelCode none, i₀))
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word = 2 * r + 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word =
      (2 * r + 1) * (2 * n + 5) + r * (source.length + 1) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word ≤ r * (38 * n + 83) + 2 * n + 5 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n),
      Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate (localPhysicalInput n B) word *ᵥ localPhysicalEmbed n ψ =
        localPhysicalEmbed n
          (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T
            (rationalRescaledAAWord (Reg n) c h d b i₀ r) *ᵥ ψ)) := by
  intro n p q B c h d b i₀ r hB
  let U := localPhysicalInput n B
  let E := localPhysicalEmbed n
  let W := localPhysicalLCUWord n p q c h d b
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
    (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
  let oldW := rationalWeightLCUWord (Reg n) (rationalRescaledWeights c h d) b
  let A := evaluate U W
  let V := evaluate O oldW
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let R := evaluate U (localPhysicalSourceWord n i₀)
  let oldR := ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀)))
  let M := evaluate U (localPhysicalMarkWord n)
  let oldM := preparedMark (Finset.univ.filter
    (fun x : Option (Fin 2) × Reg n => x.1 = none))
  have hU : U ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ := localPhysicalInput_unitary n B hB
  have hW : WellFormedAdjointCircuit W := localPhysicalLCUWord_wellFormed n p q c h d b
  have hA : ∀ ψ, A *ᵥ E ψ = E (V *ᵥ ψ) :=
    localPhysicalLCUWord_intertwine n p q c h d b U hU
  have hAi : ∀ ψ, Aᴴ *ᵥ E ψ = E (Vᴴ *ᵥ ψ) :=
    local_adjoint_intertwine E A V (hW.evaluate_unitary hU)
      (originalLCU_unitary n p q c h d b) hA
  have hT : ∀ ψ, U *ᵥ E ψ = E (T *ᵥ ψ) := localPhysicalInput_intertwine n B
  have hTi : ∀ ψ, Uᴴ *ᵥ E ψ = E (Tᴴ *ᵥ ψ) := localPhysicalInput_adjoint_intertwine n B
  have hR : ∀ ψ, R *ᵥ E ψ = E (oldR *ᵥ ψ) := localPhysicalSourceWord_intertwine n i₀ U
  have hM : ∀ ψ, M *ᵥ E ψ = E (oldM *ᵥ ψ) := localPhysicalMarkWord_intertwine n U
  have h1 := local_intertwine_mul E A U V T hA hT
  have h2 := local_intertwine_mul E (A * U) R (V * T) oldR h1 hR
  have h3 := local_intertwine_mul E (A * U * R) Uᴴ (V * T * oldR) Tᴴ h2 hTi
  have h4 := local_intertwine_mul E (A * U * R * Uᴴ) Aᴴ (V * T * oldR * Tᴴ) Vᴴ h3 hAi
  have h5 := local_intertwine_mul E (A * U * R * Uᴴ * Aᴴ) M
    (V * T * oldR * Tᴴ * Vᴴ) oldM h4 hM
  have hpow := local_intertwine_pow E _ _ h5 r
  have hfinal := local_intertwine_mul E _ (A * U) _ (V * T) hpow h1
  let round := W ++ [.forward] ++ localPhysicalSourceWord n i₀ ++ [.backward] ++
    adjointCircuit W ++ localPhysicalMarkWord n
  have hr : WellFormedAdjointCircuit round :=
    (((hW.append (by simp)).append (localPhysicalSourceWord_wellFormed n i₀)).append
      (by simp)).append hW.adjointCircuit |>.append (localPhysicalMarkWord_wellFormed n)
  have hwf : WellFormedAdjointCircuit (localPhysicalAAWord n p q c h d b i₀ r) :=
    ((local_wf_repeat round hr r).append hW).append (by simp)
  have hc := localPhysicalAAWord_counts n p q c h d b i₀ r
  have hsource := (local_source_reflection_actual (2 + n)
    (localDataJoin n (explicitThreeLabelCode none, i₀))).2.1
  have hbound : adjointGateCount (localPhysicalAAWord n p q c h d b i₀ r) ≤
      r * (38 * n + 83) + 2 * n + 5 := by
    rw [hc.2]
    have hh := Nat.mul_le_mul_left r hsource
    nlinarith only [hh]
  refine ⟨hwf, hc.1, hc.2, hbound, ?_⟩
  intro ψ
  have hnew : evaluate U (localPhysicalAAWord n p q c h d b i₀ r) =
      (A * U * R * Uᴴ * Aᴴ * M)^r * (A * U) := by
    simp only [localPhysicalAAWord, local_evaluate_replicate, evaluate_append,
      evaluate_adjointCircuit, evaluate, instructionMatrix, Matrix.mul_one, Matrix.mul_assoc]
    rfl
  have hold : evaluatePrepared O T (rationalRescaledAAWord (Reg n) c h d b i₀ r) =
      (V * T * oldR * Tᴴ * Vᴴ * oldM)^r * (V * T) := by
    simp only [rationalRescaledAAWord, local_evaluatePrepared_replicate,
      evaluatePrepared_append, evaluatePrepared_map, evaluate_adjointCircuit,
      evaluatePrepared, preparedInstruction, Matrix.mul_one, Matrix.mul_assoc]
    rfl
  change evaluate U (localPhysicalAAWord n p q c h d b i₀ r) *ᵥ E ψ =
    E (evaluatePrepared O T (rationalRescaledAAWord (Reg n) c h d b i₀ r) *ᵥ ψ)
  rw [hnew, hold]
  exact hfinal ψ

end QuantumAlgorithmResearch.LCHSCommutatorScaling
