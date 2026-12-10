module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetTensorMoment
public import Qatlib.Concepts.Execution.WorkspaceCP.InstrumentIsometryPadding
import Lean.Elab.Tactic.Omega

/-!

# Isometric transport of a compiled instrument twirl

The forward and inverse circuits act on a larger carrier. Each circuit
intertwines the same code, so padding transports every original outcome
and gives zero weight to the complement on the encoded joint input.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Clifford3Des15.MainResults
open scoped BigOperators Kronecker

/-- Encode the active data in coordinates four through seven and the
dark coordinate in coordinate zero of the three-qubit carrier. -/
@[expose] public def selectorCodeIndex (i : Fin 5) : Fin 8 :=
  if hi : i.val < 4 then ⟨4 + i.val, by omega⟩ else 0

private theorem selectorCodeIndex_injective : Function.Injective selectorCodeIndex := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun t : Fin 8 => t.val) h
  have hiBound := i.isLt
  have hjBound := j.isLt
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;>
    simp [selectorCodeIndex, hi, hj] at hv <;> omega

/-- The rectangular isometry for the selector-and-two-data-wire code. -/
@[expose] public def selectorCode : Matrix (Fin 8) (Fin 5) ℂ :=
  Matrix.of fun j i => if j = selectorCodeIndex i then 1 else 0

/-- The selector code has orthonormal columns. -/
public theorem selectorCode_isometry : IsIsometry selectorCode := by
  change selectorCodeᴴ * selectorCode = 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectorCode, Matrix.of_apply]
  rw [Finset.sum_eq_single (selectorCodeIndex j)]
  · by_cases hij : i = j
    · subst j
      simp
    · have hji : selectorCodeIndex j ≠ selectorCodeIndex i :=
        fun h => hij (selectorCodeIndex_injective h.symm)
      simp [hji, Matrix.one_apply, hij]
  · intro k _ hk
    simp [hk]
  · simp

/-- Encode only the system coordinate of a matrix with a finite reference. -/
@[expose] public noncomputable def encodeTwirlJoint {r d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) :
    Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ :=
  MatrixMap.conj ((1 : Operator r) ⊗ₖ V)

private theorem joint_code_isometry {r d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V) :
    ((1 : Operator r) ⊗ₖ V)ᴴ * ((1 : Operator r) ⊗ₖ V) = 1 := by
  have h : Vᴴ * V = 1 := hV
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, h, Matrix.one_kronecker_one]

/-- The joint encoding preserves the complex raw trace of every branch. -/
public theorem encodeTwirlJoint_trace {r d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (A : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    Matrix.trace (encodeTwirlJoint V A) = Matrix.trace A := by
  let W := (1 : Operator r) ⊗ₖ V
  change Matrix.trace (W * A * Wᴴ) = _
  rw [Matrix.trace_mul_cycle, joint_code_isometry V hV, Matrix.one_mul]

/-- The joint encoding preserves the trace norm of every raw matrix. -/
public theorem encodeTwirlJoint_traceNorm {r d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (A : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    Matrix.traceNorm (encodeTwirlJoint V A) = Matrix.traceNorm A := by
  let W := (1 : Operator r) ⊗ₖ V
  change Matrix.traceNorm (W * A * Wᴴ) = _
  have hGram : Wᴴ * W = 1 := joint_code_isometry V hV
  let : DecidableEq (Fin r × Fin d) := Classical.decEq _
  have hW : W.Isometry := by
    change Wᴴ * W = 1
    convert! hGram using 1
    ext i j
    simp [Matrix.one_apply]
  rw [Matrix.traceNorm_isometry_right hW, Matrix.traceNorm_isometry_left hW]

/-- Positive-trace conditioning and its zero convention commute with
encoding the joint output. -/
public theorem encodeTwirlJoint_normalized {r d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (A : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    normalizedPositiveBranch (encodeTwirlJoint V A) =
      encodeTwirlJoint V (normalizedPositiveBranch A) := by
  unfold normalizedPositiveBranch
  rw [encodeTwirlJoint_trace V hV]
  split
  · rw [map_smul]
  · rw [map_zero]

private theorem inverse_intertwine {d n : ℕ} (U : Operator d) (W : Operator n)
    (V : Matrix (Fin n) (Fin d) ℂ)
    (hU : IsUnitaryMatrix U) (hW : IsUnitaryMatrix W) (h : W * V = V * U) :
    Wᴴ * V = V * Uᴴ := by
  calc
    Wᴴ * V = Wᴴ * (V * (U * Uᴴ)) := by rw [hU.2, Matrix.mul_one]
    _ = Wᴴ * ((W * V) * Uᴴ) := by rw [h, Matrix.mul_assoc]
    _ = V * Uᴴ := by
      rw [Matrix.mul_assoc W V Uᴴ, ← Matrix.mul_assoc Wᴴ W, hW.1, Matrix.one_mul]

private theorem conjugation_intertwine {d n : ℕ} (U : Operator d) (W : Operator n)
    (V : Matrix (Fin n) (Fin d) ℂ) (h : W * V = V * U) (A : Operator d) :
    conjBranch W (conjBranch V A) = conjBranch V (conjBranch U A) := by
  change ((conjBranch W).comp (conjBranch V)) A = ((conjBranch V).comp (conjBranch U)) A
  rw [conjBranch_comp, conjBranch_comp, h]

private theorem amplification_comp {d e n : ℕ}
    (S : Operator e →ₗ[ℂ] Operator n) (T : Operator d →ₗ[ℂ] Operator e)
    (r : ℕ) (A : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    ChannelAmplification (S.comp T) r A =
      ChannelAmplification S r (ChannelAmplification T r A) := rfl

/-- For the same seed law and a code-intertwining implementation, each
physical padded twirl branch is the encoded original joint branch.
The additional padding outcome vanishes for every encoded input. -/
public theorem encoded_ensemble_twirl_flags {J O : Type} [Fintype J] [Fintype O]
    [DecidableEq O] {d n r : ℕ} (L : Ensemble J d) (P : Ensemble J n)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (hw : ∀ j, P.wt j = L.wt j) (hcode : ∀ j, P.op j * V = V * L.op j)
    (I : Instrument O d d) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    let IL := ensembleSandwichInstrument L I
    let IP := ensembleSandwichInstrument P (isometryPad I V hV V hV)
    (∀ o : O, ChannelAmplification (IP.branch (some o)) r (encodeTwirlJoint V X) =
      encodeTwirlJoint V (ChannelAmplification (IL.branch o) r X)) ∧
      ChannelAmplification (IP.branch none) r (encodeTwirlJoint V X) = 0 := by
  intro IL IP
  have hflag (o : O) :
      (IP.branch (some o)).comp (conjBranch V) = (conjBranch V).comp (IL.branch o) := by
    apply LinearMap.ext
    intro A
    change ((ensembleSandwichInstrument P (isometryPad I V hV V hV)).branch (some o))
      (conjBranch V A) = conjBranch V (((ensembleSandwichInstrument L I).branch o) A)
    rw [ensemble_sandwich_instrument_branch, ensemble_sandwich_instrument_branch]
    simp only [ensembleSandwichTwirl, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j]
    congr 1
    simp only [ensembleSandwichBranch, LinearMap.comp_apply]
    rw [conjugation_intertwine _ _ V (hcode j),
      isometryPad_some_onEmbedding,
      conjugation_intertwine _ _ V
        (inverse_intertwine _ _ V (L.op_unitary j) (P.op_unitary j) (hcode j))]
  have hnone : (IP.branch none).comp (conjBranch V) = 0 := by
    apply LinearMap.ext
    intro A
    change ((ensembleSandwichInstrument P (isometryPad I V hV V hV)).branch none)
      (conjBranch V A) = 0
    rw [ensemble_sandwich_instrument_branch]
    simp only [ensembleSandwichTwirl, LinearMap.sum_apply, LinearMap.smul_apply,
      ensembleSandwichBranch, LinearMap.comp_apply]
    calc
      _ = ∑ _j : J, (0 : Operator n) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [conjugation_intertwine _ _ V (hcode j), isometryPad_none_onEmbedding,
          map_zero, smul_zero]
      _ = 0 := by simp
  refine ⟨?_, ?_⟩
  · intro o
    have h := congrArg (fun T => ChannelAmplification T r X) (hflag o)
    simpa only [amplification_comp, channelAmplification_conjBranch, encodeTwirlJoint] using h
  · have h := congrArg (fun T => ChannelAmplification T r X) hnone
    have hz : ChannelAmplification (0 : Operator d →ₗ[ℂ] Operator n) r X = 0 := by
      ext i j
      change ((0 : Operator d →ₗ[ℂ] Operator n) (fun a b => X (i.1, a) (j.1, b))) i.2 j.2 = 0
      rfl
    simpa only [amplification_comp, channelAmplification_conjBranch, encodeTwirlJoint, hz] using h

/-- The Gram of the leaked columns is exactly the unitary compression's
defect from preserving the identity on the logical carrier. -/
public theorem padded_leakage_gram {d n : ℕ} (W : Operator n) (hW : IsUnitaryMatrix W)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V) :
    let D := (1 - rangeProjector V) * W * V
    let C := compress V W V
    Dᴴ * D = 1 - Cᴴ * C := by
  let G := rangeProjector V
  let Q : Operator n := 1 - G
  change (Q * W * V)ᴴ * (Q * W * V) = 1 - (compress V W V)ᴴ * compress V W V
  have hQadj : Qᴴ = Q := by simp [Q, G, rangeProjector]
  have hQQ : Q * Q = Q := (rangeProjector_isOrthogonalProjector hV).one_sub.1
  have hVGram : Vᴴ * V = 1 := hV
  have hCode : Vᴴ * Wᴴ * G * W * V = (compress V W V)ᴴ * compress V W V := by
    rw [compress_adjoint]
    simp only [G, compress, rangeProjector, Matrix.mul_assoc]
  calc
    _ = Vᴴ * Wᴴ * (Q * Q) * W * V := by
      simp only [Matrix.conjTranspose_mul, hQadj, Matrix.mul_assoc]
    _ = Vᴴ * Wᴴ * (1 - G) * W * V := by rw [hQQ]
    _ = Vᴴ * Wᴴ * W * V - Vᴴ * Wᴴ * G * W * V := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = _ := by rw [hCode, Matrix.mul_assoc Vᴴ Wᴴ W, hW.1, Matrix.mul_one, hVGram]

/-- The retained physical flag takes a logical input, embeds it, runs the
same-seed sandwich, and accepts only the final code range. -/
@[expose] public noncomputable def guardedPaddedFlag {J O : Type}
    [Fintype J] [Fintype O] [DecidableEq O] {d n : ℕ} (P : Ensemble J n)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (I : Instrument O d d) (o : O) : Operator d →ₗ[ℂ] Operator n :=
  (conjBranch (rangeProjector V)).comp
    (((ensembleSandwichInstrument P (isometryPad I V hV V hV)).branch (some o)).comp
      (conjBranch V))

/-- The logical operation computed from the actual compressed unitary
for each seed. The compressed operators may be strict contractions. -/
@[expose] public noncomputable def compressedPaddedTwirl {J : Type} [Fintype J] {d n : ℕ}
    (P : Ensemble J n) (V : Matrix (Fin n) (Fin d) ℂ)
    (T : Operator d →ₗ[ℂ] Operator d) : Operator d →ₗ[ℂ] Operator d :=
  ∑ j : J, (P.wt j : ℂ) • ensembleSandwichBranch (compress V (P.op j) V) T

private theorem guarded_padded_word {O : Type} [Fintype O] {d n : ℕ}
    (W : Operator n) (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (I : Instrument O d d) (o : O) (A : Operator d) :
    conjBranch (rangeProjector V)
      (ensembleSandwichBranch W ((isometryPad I V hV V hV).branch (some o)) (conjBranch V A)) =
      conjBranch V (ensembleSandwichBranch (compress V W V) (I.branch o) A) := by
  have hIn : conjBranch Vᴴ (conjBranch W (conjBranch V A)) =
      conjBranch (compress V W V) A := by
    change ((conjBranch Vᴴ).comp ((conjBranch W).comp (conjBranch V))) A = _
    simp only [conjBranch_comp, compress, Matrix.mul_assoc]
  have hOut (B : Operator d) :
      conjBranch (rangeProjector V) (conjBranch Wᴴ (conjBranch V B)) =
        conjBranch V (conjBranch (compress V W V)ᴴ B) := by
    change ((conjBranch (rangeProjector V)).comp ((conjBranch Wᴴ).comp (conjBranch V))) B =
      ((conjBranch V).comp (conjBranch (compress V W V)ᴴ)) B
    rw [compress_adjoint]
    simp only [conjBranch_comp, compress, rangeProjector, Matrix.mul_assoc]
  simp only [ensembleSandwichBranch, LinearMap.comp_apply]
  rw [isometryPad_some, hIn, hOut]

/-- The final code test factors the kept flag through the compressed
forward word and its adjoint, even when the word leaks out of the code. -/
public theorem guarded_padded_flag_factorization {J O : Type}
    [Fintype J] [Fintype O] [DecidableEq O] {d n : ℕ} (P : Ensemble J n)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (I : Instrument O d d) (o : O) :
    guardedPaddedFlag P V hV I o = (conjBranch V).comp (compressedPaddedTwirl P V (I.branch o)) := by
  apply LinearMap.ext
  intro A
  simp only [guardedPaddedFlag, LinearMap.comp_apply, ensemble_sandwich_instrument_branch,
    ensembleSandwichTwirl, compressedPaddedTwirl, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun B : Operator n => (P.wt j : ℂ) • B)
      (guarded_padded_word (P.op j) V hV I o A)

/-- The accepted physical output on every finite joint input is the
encoding of the compressed model's unnormalized output for the same flag. -/
public theorem guarded_padded_flag_reference {J O : Type}
    [Fintype J] [Fintype O] [DecidableEq O] {d n r : ℕ} (P : Ensemble J n)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (I : Instrument O d d) (o : O)
    (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    ChannelAmplification (guardedPaddedFlag P V hV I o) r X =
      encodeTwirlJoint V (ChannelAmplification (compressedPaddedTwirl P V (I.branch o)) r X) := by
  rw [guarded_padded_flag_factorization, amplification_comp, channelAmplification_conjBranch] <;> rfl

private theorem range_guard_tni {d n : ℕ}
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V) :
    TraceNonIncreasing (conjBranch (rangeProjector V)) := by
  let K : Unit → Operator d := fun _ => 1
  have hK : (∑ k, (K k)ᴴ * K k) = 1 := by simp [K]
  let I := Instrument.ofKraus K hK
  let G := isometryPad I V hV V hV
  have hG : G.branch (some ()) = conjBranch (rangeProjector V) := by
    apply LinearMap.ext
    intro A
    change (isometryPad (Instrument.ofKraus K hK) V hV V hV).branch (some ()) A = _
    rw [isometryPad_some, Instrument.ofKraus_branch]
    simp only [K, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change ((conjBranch V).comp (conjBranch Vᴴ)) A = _
    rw [conjBranch_comp] <;> rfl
  rw [← hG]
  exact G.tni (some ())

/-- Code acceptance is a completely positive, trace-nonincreasing
physical operation, for each retained flag and every finite reference. -/
public theorem guarded_padded_flag_cp_tni {J O : Type}
    [Fintype J] [Fintype O] [DecidableEq O] {d n : ℕ} (P : Ensemble J n)
    (V : Matrix (Fin n) (Fin d) ℂ) (hV : IsIsometry V)
    (I : Instrument O d d) (o : O) :
    CompletelyPositive (guardedPaddedFlag P V hV I o) ∧
      TraceNonIncreasing (guardedPaddedFlag P V hV I o) := by
  let Padded := ensembleSandwichInstrument P (isometryPad I V hV V hV)
  refine ⟨(completelyPositive_conjBranch (rangeProjector V)).comp
    ((Padded.cp (some o)).comp (completelyPositive_conjBranch V)), ?_⟩
  intro A hA
  have hin := (completelyPositive_conjBranch V).positive hA
  have hout := (Padded.cp (some o)).positive hin
  have htrace : Matrix.trace (conjBranch V A) = Matrix.trace A := by
    have hGram : Vᴴ * V = 1 := hV
    rw [conjBranch_apply, Matrix.trace_mul_cycle, hGram, Matrix.one_mul]
  change (Matrix.trace (conjBranch (rangeProjector V)
    (Padded.branch (some o) (conjBranch V A)))).re ≤ _
  exact ((range_guard_tni V hV) hout).trans
    ((Padded.tni (some o) hin).trans (le_of_eq (congrArg Complex.re htrace)))

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
