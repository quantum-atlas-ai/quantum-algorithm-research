import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalCircuit
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Paid expansion of amplification with the numerical preparation

Each forward or backward preparation expands to the actual rational LCU word
or its adjoint. Input preparation retains its separate access ledger. Marking
the coefficient label and reflecting about the source are counted fixed macros.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

private theorem rationalWord_map_valid {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) :
    PreparedCircuitValid (cs.map preparedOfAdjoint) := by
  intro g hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
  cases d with
  | gate V => exact hcs V hd
  | forward => trivial
  | backward => trivial

private theorem rationalWord_append_valid {H : Type} [Fintype H] [DecidableEq H]
    {cs ds : List (PreparedStep H)}
    (hc : PreparedCircuitValid cs) (hd : PreparedCircuitValid ds) :
    PreparedCircuitValid (cs ++ ds) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hc g hg
  · exact hd g hg

private theorem rationalWord_repeat_valid {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (PreparedStep H)) (hcs : PreparedCircuitValid cs) (r : ℕ) :
    PreparedCircuitValid (List.replicate r cs).flatten := by
  intro g hg
  obtain ⟨ds, hds, hg⟩ := List.mem_flatten.mp hg
  have he : ds = cs := (List.mem_replicate.mp hds).2
  subst ds
  exact hcs g hg

private theorem rationalWord_map_counts {H : Type} (cs : List (AdjointStep H)) :
    preparedDataQueries (cs.map preparedOfAdjoint) = adjointQueryCount cs ∧
    preparedInputQueries (cs.map preparedOfAdjoint) = 0 ∧
    preparedFixedGates (cs.map preparedOfAdjoint) = adjointGateCount cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    cases c <;> simp [preparedOfAdjoint, preparedDataQueries, preparedInputQueries,
      preparedFixedGates, adjointQueryCount, adjointGateCount, ih.1, ih.2.1, ih.2.2]

private theorem rationalWord_data_append {H : Type} (cs ds : List (PreparedStep H)) :
    preparedDataQueries (cs ++ ds) = preparedDataQueries cs + preparedDataQueries ds :=
  (preparedCounts_append cs ds).1

private theorem rationalWord_input_append {H : Type} (cs ds : List (PreparedStep H)) :
    preparedInputQueries (cs ++ ds) = preparedInputQueries cs + preparedInputQueries ds :=
  (preparedCounts_append cs ds).2.1

private theorem rationalWord_fixed_append {H : Type} (cs ds : List (PreparedStep H)) :
    preparedFixedGates (cs ++ ds) = preparedFixedGates cs + preparedFixedGates ds :=
  (preparedCounts_append cs ds).2.2

private theorem rationalWord_repeat_counts {H : Type} (cs : List (PreparedStep H)) (r : ℕ) :
    preparedDataQueries (List.replicate r cs).flatten = r * preparedDataQueries cs ∧
    preparedInputQueries (List.replicate r cs).flatten = r * preparedInputQueries cs ∧
    preparedFixedGates (List.replicate r cs).flatten = r * preparedFixedGates cs := by
  induction r with
  | zero => simp [preparedDataQueries, preparedInputQueries, preparedFixedGates]
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, rationalWord_data_append,
      rationalWord_input_append, rationalWord_fixed_append, ih.1, ih.2.1, ih.2.2]
    exact ⟨by ring, by ring, by ring⟩

private theorem rationalWord_repeat_evaluate {H : Type} [Fintype H] [DecidableEq H]
    (O T : Matrix H H ℂ) (cs : List (PreparedStep H)) (r : ℕ) :
    evaluatePrepared O T (List.replicate r cs).flatten = (evaluatePrepared O T cs) ^ r := by
  induction r with
  | zero => simp [evaluatePrepared]
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, evaluatePrepared_append, ih,
      pow_succ']

/-- G20: the expanded numerical word implements the very same prepared AA
run, with no free SELECT inverses, input inverses, or numerical preparation macros. -/
theorem rational_rescaled_expanded_amplification
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (c h d : ℚ) (b : ℕ) (i₀ : I) (r : ℕ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    let w := rationalRescaledWeights c h d
    0 < rationalWeightMass w →
    let V := phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries P Q)
    let O := select V
    let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
    let A := Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O (rationalWeightLCUWord I w b)
    let C := A * T
    let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
    let word := rationalRescaledAAWord I c h d b i₀ r
    Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedCircuitValid word ∧
    Qatlib.Concepts.LchsSimulation.StaticLchs.preparedDataQueries word = 2 * r + 1 ∧
    Qatlib.Concepts.LchsSimulation.StaticLchs.preparedInputQueries word = 2 * r + 1 ∧
    Qatlib.Concepts.LchsSimulation.StaticLchs.preparedFixedGates word = 10 * r + 4 ∧
    Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T word =
      (preparedAAIterate C (none, i₀) S) ^ r * C ∧
    ApplyGate (Qatlib.Concepts.LchsSimulation.StaticLchs.evaluatePrepared O T word) (Qatlib.Foundations.PureStateMath.Ket (none, i₀)) =
      Run (preparedMark S) (preparedAACircuit C (none, i₀) r) (Qatlib.Foundations.PureStateMath.Ket (none, i₀)) := by
  dsimp only
  intro hmass
  let w := rationalRescaledWeights c h d
  let V := phaseAbsorbed (rationalRescaledCoefficients c h d)
    (rationalRescaledUnitaries P Q)
  let O := select V
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  let W := rationalWeightLCUWord I w b
  let A := evaluate O W
  let C := A * T
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  let fw := W.map preparedOfAdjoint
  let bw := (adjointCircuit W).map preparedOfAdjoint
  let mid : List (PreparedStep (Option (Fin 2) × I)) :=
    [.prepareForward, .gate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (none, i₀)))),
      .prepareBackward]
  let mark : List (PreparedStep (Option (Fin 2) × I)) := [.gate (preparedMark S)]
  let round := fw ++ mid ++ bw ++ mark
  let word := rationalRescaledAAWord I c h d b i₀ r
  have hword : word = (List.replicate r round).flatten ++ fw ++ [.prepareForward] := rfl
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    cases j with
    | none => exact abs_nonneg c
    | some j =>
      fin_cases j
      · exact abs_nonneg h
      · exact abs_nonneg d
  have hV : ∀ j, V j ∈ Matrix.unitaryGroup I ℂ :=
    phaseAbsorbed_unitary _ _ (rational_rescaled_unitaries_unitary I P Q hP hQ)
  obtain ⟨hwf, hA, hqueries, hgates, _, _⟩ :=
    rational_weight_actual_lcu_error_and_accesses 2 b I w V hw hmass hV
  have hT : T ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    tensorGate_unitary (Matrix.unitaryGroup (Option (Fin 2)) ℂ).one_mem hB
  have hC : C ∈ Matrix.unitaryGroup (Option (Fin 2) × I) ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem hA hT
  have hfw : PreparedCircuitValid fw := rationalWord_map_valid W hwf
  have hbw : PreparedCircuitValid bw := rationalWord_map_valid (adjointCircuit W) hwf.adjointCircuit
  have hmid : PreparedCircuitValid mid := by
    intro g hg
    simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · trivial
    · exact outerProduct_reflection_unitary (normalized_ket (none, i₀))
    · trivial
  have hmark : PreparedCircuitValid mark := by
    intro g hg
    have he : g = .gate (preparedMark S) := List.mem_singleton.mp hg
    subst g
    exact (prepared_aa_reflection_and_access C (none, i₀) S hC).1
  have hround : PreparedCircuitValid round :=
    rationalWord_append_valid
      (rationalWord_append_valid (rationalWord_append_valid hfw hmid) hbw) hmark
  have hlast : PreparedCircuitValid ([.prepareForward] : List (PreparedStep (Option (Fin 2) × I))) := by
    intro g hg
    have he : g = .prepareForward := List.mem_singleton.mp hg
    subst g
    trivial
  have hfcounts : preparedDataQueries fw = 1 ∧ preparedInputQueries fw = 0 ∧
      preparedFixedGates fw = 4 := by
    simpa only [fw, W, hqueries, hgates, show 2 * 2 = 4 by omega] using rationalWord_map_counts W
  have hbcounts : preparedDataQueries bw = 1 ∧ preparedInputQueries bw = 0 ∧
      preparedFixedGates bw = 4 := by
    simpa only [bw, W, adjointQueryCount_adjointCircuit, adjointGateCount_adjointCircuit,
      hqueries, hgates, show 2 * 2 = 4 by omega] using rationalWord_map_counts (adjointCircuit W)
  have hrcounts : preparedDataQueries round = 2 ∧ preparedInputQueries round = 2 ∧
      preparedFixedGates round = 10 := by
    simp only [round, mid, mark, rationalWord_data_append, rationalWord_input_append,
      rationalWord_fixed_append, hfcounts.1, hfcounts.2.1, hfcounts.2.2,
      hbcounts.1, hbcounts.2.1, hbcounts.2.2,
      preparedDataQueries, preparedInputQueries, preparedFixedGates]
    norm_num
  have hrepeat := rationalWord_repeat_counts round r
  have hroundEval : evaluatePrepared O T round = preparedAAIterate C (none, i₀) S := by
    simp [round, mid, mark, fw, bw, evaluatePrepared_append, evaluatePrepared_map,
      evaluate_adjointCircuit, evaluatePrepared, preparedInstruction,
      preparedAAIterate, C, A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have heval : evaluatePrepared O T word = (preparedAAIterate C (none, i₀) S) ^ r * C := by
    rw [hword, evaluatePrepared_append, evaluatePrepared_append,
      rationalWord_repeat_evaluate, hroundEval]
    simp only [fw, evaluatePrepared_map, evaluatePrepared, preparedInstruction, Matrix.mul_one]
    change (preparedAAIterate C (none, i₀) S) ^ r * A * T =
      (preparedAAIterate C (none, i₀) S) ^ r * (A * T)
    rw [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, heval, ?_⟩
  · change PreparedCircuitValid word
    rw [hword]
    exact rationalWord_append_valid
      (rationalWord_append_valid (rationalWord_repeat_valid round hround r) hfw) hlast
  · change preparedDataQueries word = 2 * r + 1
    rw [hword]
    simp only [rationalWord_data_append, hrepeat.1, hrcounts.1, hfcounts.1,
      preparedDataQueries]
    omega
  · change preparedInputQueries word = 2 * r + 1
    rw [hword]
    simp only [rationalWord_input_append, hrepeat.2.1, hrcounts.2.1, hfcounts.2.1,
      preparedInputQueries]
    omega
  · change preparedFixedGates word = 10 * r + 4
    rw [hword]
    simp only [rationalWord_fixed_append, hrepeat.2.2, hrcounts.2.2, hfcounts.2.2,
      preparedFixedGates]
    omega
  · rw [heval, (prepared_aa_actual_circuit C (none, i₀) S r hC).2.2.2, applyGate_mul]
    rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling
