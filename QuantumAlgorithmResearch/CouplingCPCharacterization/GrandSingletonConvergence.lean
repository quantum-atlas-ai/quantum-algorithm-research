import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSourceMixing
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceConvergence
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Iterated execution and convergence of the singleton coupling source

This module extends `GrandSingletonWord` to `t`-step repeated execution of the
height-zero source word. Because the singleton source word is exact on the
encoded source bank with clean work wires, iterating the single-step channel or
executing the `t`-times concatenated gate word `repeatedWord` intertwines with
the `t`-th power of `weightedMap S π` (and its reference amplification
`tensorLeft (weightedMap S π)`) with zero circuit approximation error.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonWord
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {n m L : ℕ} {S : CouplingSource (Fin n)}
variable (image : GrandDAGBlock (m+0) (Fin m)) (pre : Preimage m 0 0)
variable (e : GrandDAGWord.Wires m 0 0 pre.nodes (block image pre).nodes ↪ Fin L)

/-- Physical encoding of a system operator in the clean auxiliary frame. -/
noncomputable def embed (bg : Reg L) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2^L)) (Fin (2^L)) ℂ :=
  inputFrame (n:=n) image pre e bg * X * (inputFrame (n:=n) image pre e bg).conjTranspose

/-- Physical encoding of a system-plus-reference operator in the clean auxiliary frame. -/
noncomputable def embedReference (bg : Reg L) {q : ℕ}
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    Matrix (Fin (2^L) × Fin q) (Fin (2^L) × Fin q) ℂ :=
  let E := inputFrame (n:=n) image pre e bg ⊗ₖ (1 : Operator q)
  E * X * E.conjTranspose

/-- Single-step observed program for the singleton source word. -/
noncomputable def stepProgram : ObservedCircuit (Reg L) :=
  labelPrepend (N:=L) (word image pre e) (.halt false)

/-- Single-step physical quantum map on `Operator (2^L)`. -/
noncomputable def stepMap : Operator (2^L) →ₗ[ℂ] Operator (2^L) :=
  labelQuantumMap (stepProgram image pre e)

/-- Single-step CPTP quantum channel on `2^L`. -/
noncomputable def stepChannel : QuantumChannel (2^L) (2^L) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv L) (stepProgram image pre e))
    (relabelObserved_wellFormed _ _ (program_wellFormed image pre e))

@[simp] theorem stepChannel_map :
    (stepChannel image pre e).map = stepMap image pre e := rfl

theorem stepMap_eq_conjBranch :
    stepMap image pre e =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch
        (relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e))) := by
  apply LinearMap.ext
  intro A
  simp only [stepMap, stepProgram, labelQuantumMap_prepend, labelQuantumMap_halt,
    conjBranch_apply]

/-- The `t`-times concatenated gate code for repeated singleton execution. -/
def repeatedWord (t : ℕ) : List FiniteGateCode :=
  (List.replicate t (word image pre e)).flatten

@[simp] theorem repeatedWord_zero :
    repeatedWord image pre e 0 = [] := rfl

theorem repeatedWord_succ (t : ℕ) :
    repeatedWord image pre e (t + 1) =
      word image pre e ++ repeatedWord image pre e t := rfl

@[simp] theorem repeatedWord_length (t : ℕ) :
    (repeatedWord image pre e t).length = t * (word image pre e).length := by
  simp [repeatedWord, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem repeatedWord_legal (t : ℕ) :
    finiteWordLegal L (repeatedWord image pre e t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [repeatedWord_succ]
    simpa only [finiteWordLegal, List.all_append, Bool.and_eq_true] using
      ⟨(resources image pre e).1, ih⟩

/-- Resource ledger for the `t`-times concatenated singleton gate code. -/
theorem repeatedWord_resources (t : ℕ) :
    finiteWordLegal L (repeatedWord image pre e t) = true ∧
      QueryCount (finiteCodeCircuit L (repeatedWord image pre e t)) = 0 ∧
      GateCount (finiteCodeCircuit L (repeatedWord image pre e t)) =
        t * (word image pre e).length ∧
      (repeatedWord image pre e t).length ≤
        t * (30 * (pre.nodes + (block image pre).nodes) + 5 * m) := by
  refine ⟨repeatedWord_legal image pre e t,
    (finiteCodeCircuit_counts L _).1,
    (finiteCodeCircuit_counts L _).2.trans (repeatedWord_length image pre e t),
    ?_⟩
  rw [repeatedWord_length]
  exact Nat.mul_le_mul_left t (resources image pre e).2.2.2

/-- Observed program for the `t`-step concatenated singleton gate word. -/
noncomputable def repeatedProgram (t : ℕ) : ObservedCircuit (Reg L) :=
  labelPrepend (N:=L) (repeatedWord image pre e t) (.halt false)

theorem repeatedProgram_wellFormed (t : ℕ) :
    observedWellFormed (repeatedProgram image pre e t) :=
  labelPrepend_wellFormed _ _ (repeatedWord_legal image pre e t) True.intro

theorem repeatedProgram_path_resources (t : ℕ) :
    ∀ ψ tr, tr ∈ observedTraces 1 (repeatedProgram image pre e t) ψ →
      tr.queries = 0 ∧
      tr.gates = t * (word image pre e).length ∧
      tr.gates ≤ t * (30 * (pre.nodes + (block image pre).nodes) + 5 * m) ∧
      tr.measurements = 0 := by
  intro ψ tr htr
  rw [repeatedProgram, labelPrepend_traces] at htr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htr
  simp only [observedTraces, List.mem_singleton] at hs
  subst s
  simp only [Nat.zero_add, repeatedWord_length, true_and, and_true]
  exact Nat.mul_le_mul_left t (resources image pre e).2.2.2

/-- CPTP channel of the `t`-step concatenated singleton gate word. -/
noncomputable def repeatedChannel (t : ℕ) : QuantumChannel (2^L) (2^L) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv L) (repeatedProgram image pre e t))
    (relabelObserved_wellFormed _ _ (repeatedProgram_wellFormed image pre e t))

@[simp] theorem repeatedChannel_map (t : ℕ) :
    (repeatedChannel image pre e t).map =
      labelQuantumMap (repeatedProgram image pre e t) := rfl

private theorem labelPrepend_append {N : ℕ} (w1 w2 : List FiniteGateCode)
    (next : ObservedCircuit (Reg N)) :
    labelPrepend (w1 ++ w2) next = labelPrepend w1 (labelPrepend w2 next) := by
  unfold labelPrepend
  exact List.foldr_append

theorem repeatedProgram_succ (t : ℕ) :
    repeatedProgram image pre e (t + 1) =
      labelPrepend (N:=L) (word image pre e) (repeatedProgram image pre e t) := by
  simp only [repeatedProgram, repeatedWord_succ, labelPrepend_append]

theorem repeatedProgram_quantumMap_eq_iterate (t : ℕ) (A : Operator (2^L)) :
    labelQuantumMap (repeatedProgram image pre e t) A =
      ((stepMap image pre e : Operator (2^L) → Operator (2^L))^[t]) A := by
  induction t generalizing A with
  | zero =>
    simp [repeatedProgram, repeatedWord_zero, labelPrepend]
  | succ t ih =>
    rw [repeatedProgram_succ, labelQuantumMap_prepend, Function.iterate_succ_apply]
    have hstep : stepMap image pre e A =
        relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e)) * A *
          (relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e))).conjTranspose := by
      simp [stepMap, stepProgram, labelQuantumMap_prepend, labelQuantumMap_halt]
    rw [← hstep]
    exact ih (stepMap image pre e A)

theorem repeatedProgram_tensorLeft_eq_iterate (t q : ℕ)
    (X : Matrix (Fin (2^L) × Fin q) (Fin (2^L) × Fin q) ℂ) :
    tensorLeft (labelQuantumMap (repeatedProgram image pre e t)) X =
      ((fun Y => tensorLeft (stepMap image pre e) Y)^[t]) X := by
  induction t generalizing X with
  | zero =>
    have hz : labelQuantumMap (repeatedProgram image pre e 0) = LinearMap.id := by
      apply LinearMap.ext
      intro A
      exact repeatedProgram_quantumMap_eq_iterate image pre e 0 A
    simp [hz, tensorLeft_id]
  | succ t ih =>
    have hcomp : labelQuantumMap (repeatedProgram image pre e (t + 1)) =
        (labelQuantumMap (repeatedProgram image pre e t)).comp (stepMap image pre e) := by
      apply LinearMap.ext
      intro A
      rw [LinearMap.comp_apply, repeatedProgram_quantumMap_eq_iterate,
        repeatedProgram_quantumMap_eq_iterate, Function.iterate_succ_apply]
    rw [hcomp, tensorLeft_comp, Function.iterate_succ_apply]
    exact ih (tensorLeft (stepMap image pre e) X)

theorem subsingleton_survival_zero (hn : n ≤ 1) (t : ℕ) (x y : Fin n) :
    SourcePair.survival S t x y = 0 := by
  have hxy : x = y := Fin.ext (by omega)
  subst hxy
  exact SourcePair.survival_diagonal S t x

theorem subsingleton_prob_eq_one (π : StationaryLaw S) (hn : n ≤ 1) (x : Fin n) :
    π.prob x = 1 := by
  have h1 : n = 1 := by have := x.isLt; omega
  subst h1
  have hx0 : x = 0 := Subsingleton.elim x 0
  subst hx0
  simpa only [Fin.sum_univ_one] using π.normalized

private theorem embed_traceNorm (bg : Reg L) (hN : n ≤ 2^m) (X : Operator n) :
    Matrix.traceNorm (embed image pre e bg X) = Matrix.traceNorm X := by
  have hI := inputFrame_gram (n:=n) image pre e bg hN
  unfold embed
  rw [Matrix.traceNorm_isometry_right (u := inputFrame (n:=n) image pre e bg) (by
    unfold Matrix.Isometry
    convert hI using 1; ext i j; simp [Matrix.one_apply])]
  exact Matrix.traceNorm_isometry_left (u := inputFrame (n:=n) image pre e bg) (by
    unfold Matrix.Isometry
    convert hI using 1; ext i j; simp [Matrix.one_apply])

private theorem embed_density (bg : Reg L) (hN : n ≤ 2^m)
    (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    IsDensityOperator (embed image pre e bg ρ) := by
  have hI := inputFrame_gram (n:=n) image pre e bg hN
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  unfold embed
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hI, Matrix.one_mul, hρ.2]

variable (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
variable (hMatch : MatchesLookup G P.lookup image pre)
include hMatch

theorem step_intertwine (π : StationaryLaw S) (bg : Reg L)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    stepMap image pre e (embed image pre e bg X) =
      embed image pre e bg (weightedMap S π X) := by
  let V := relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (word image pre e))
  let I := inputFrame (n:=n) image pre e bg
  let U := seedKraus G π 0
  have hint : V * I = I * U := intertwine image pre e G P hMatch π bg
  have hstep : stepMap image pre e (embed image pre e bg X) =
      V * (I * X * I.conjTranspose) * V.conjTranspose := by
    simp [stepMap, stepProgram, embed, I, V, labelQuantumMap_prepend, labelQuantumMap_halt]
  rw [hstep, embed, GrandSingletonSource.weightedMap_conjugate G π X]
  calc
    V * (I * X * I.conjTranspose) * V.conjTranspose
      = (V * I) * X * (V * I).conjTranspose := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (I * U) * X * (I * U).conjTranspose := by rw [hint]
    _ = I * (U * X * U.conjTranspose) * I.conjTranspose := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- `t`-step channel intertwining: iterating the physical singleton channel on an
encoded system matrix equals encoding the `t`-step iterated weighted map. -/
theorem iterated_intertwine (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ((stepMap image pre e : Operator (2^L) → Operator (2^L))^[t])
      (embed image pre e bg X) =
      embed image pre e bg (((weightedMap S π : Operator n → Operator n)^[t]) X) := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact step_intertwine image pre e G P hMatch π bg _

theorem repeatedProgram_intertwine (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    labelQuantumMap (repeatedProgram image pre e t) (embed image pre e bg X) =
      embed image pre e bg (((weightedMap S π : Operator n → Operator n)^[t]) X) := by
  rw [repeatedProgram_quantumMap_eq_iterate]
  exact iterated_intertwine image pre e G P hMatch π bg t X

/-- `t`-step reference channel intertwining on arbitrary raw complex matrices
with reference dimension `q`. -/
theorem iterated_raw_reference (π : StationaryLaw S) (bg : Reg L) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    ((fun Y => tensorLeft (stepMap image pre e) Y)^[t])
      (embedReference image pre e bg X) =
      embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact raw_reference image pre e G P hMatch π bg q _

theorem repeatedProgram_raw_reference (π : StationaryLaw S) (bg : Reg L) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    tensorLeft (labelQuantumMap (repeatedProgram image pre e t))
      (embedReference image pre e bg X) =
      embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) := by
  rw [repeatedProgram_tensorLeft_eq_iterate]
  exact iterated_raw_reference image pre e G P hMatch π bg t q X

/-- Exact physical execution of the `t`-step singleton program has zero circuit
approximation error; its distance to the encoded qsample target is bounded
purely by classical pair survival via `SourceMixing.density_trace_distance_uniform`. -/
theorem singleton_density_convergence (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    let Y := (repeatedChannel image pre e t).map (embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * u) ∧
      observedWellFormed (repeatedProgram image pre e t) ∧
      ∀ ψ tr, tr ∈ observedTraces 1 (repeatedProgram image pre e t) ψ →
        tr.queries = 0 ∧
        tr.gates ≤ t * (30 * (pre.nodes + (block image pre).nodes) + 5 * m) ∧
        tr.measurements = 0 := by
  dsimp only
  have hN := hMatch.state_capacity
  refine ⟨(repeatedChannel image pre e t).preservesDensity
    (embed_density image pre e bg hN ρ hρ), ?_,
    repeatedProgram_wellFormed image pre e t,
    fun ψ tr htr => by
      obtain ⟨hq, _, hg, hm⟩ := repeatedProgram_path_resources image pre e t ψ tr htr
      exact ⟨hq, hg, hm⟩⟩
  rw [repeatedChannel_map, repeatedProgram_intertwine image pre e G P hMatch π bg t ρ]
  have hsub : embed image pre e bg (((weightedMap S π : Operator n → Operator n)^[t]) ρ) -
      embed image pre e bg (sourceTarget π) =
      embed image pre e bg ((((weightedLift S π)^[t]) ρ) - sourceTarget π) := by
    simp only [embed, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rfl
  rw [hsub, embed_traceNorm image pre e bg hN]
  exact SourceMixing.density_trace_distance_uniform π
    (grand_channel_endpoint G π).2.2.1 t ρ hρ.1 hρ.2 c hc hmass u hsurv

/-- When `n ≤ 1`, classical pair survival is identically zero and the `t`-step
singleton program prepares the exact encoded qsample target. -/
theorem singleton_one_density_exact (π : StationaryLaw S) (bg : Reg L)
    (hn : n ≤ 1) (t : ℕ) (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let Y := (repeatedChannel image pre e t).map (embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - embed image pre e bg (sourceTarget π)) = 0 := by
  dsimp only
  have hconv := singleton_density_convergence image pre e G P hMatch π bg t ρ hρ
    1 0 (by norm_num)
    (fun x => by rw [subsingleton_prob_eq_one π hn x]; norm_num)
    (fun x y => by rw [subsingleton_survival_zero (S:=S) hn t x y])
  dsimp only at hconv
  refine ⟨hconv.1, ?_⟩
  have hle : Matrix.traceNorm
      ((repeatedChannel image pre e t).map (embed image pre e bg ρ) -
        embed image pre e bg (sourceTarget π)) / 2 ≤ 0 := by
    simpa using hconv.2.1
  have hnn := Matrix.traceNorm_nonneg
    ((repeatedChannel image pre e t).map (embed image pre e bg ρ) -
      embed image pre e bg (sourceTarget π))
  linarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonWord

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonWord
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonWord
  (embed embedReference stepProgram stepMap stepChannel stepChannel_map
   stepMap_eq_conjBranch repeatedWord repeatedWord_zero repeatedWord_succ
   repeatedWord_length repeatedWord_legal repeatedWord_resources
   repeatedProgram repeatedProgram_wellFormed repeatedProgram_path_resources
   repeatedChannel repeatedChannel_map repeatedProgram_succ
   repeatedProgram_quantumMap_eq_iterate repeatedProgram_tensorLeft_eq_iterate
   subsingleton_survival_zero subsingleton_prob_eq_one
   step_intertwine iterated_intertwine repeatedProgram_intertwine
   iterated_raw_reference repeatedProgram_raw_reference
   singleton_density_convergence singleton_one_density_exact)
end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonWord
