import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
import Qatlib.Concepts.MixedFidelity.FidelityMetric.RankOneTraceNormBound
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Full density errors from the actual UPM macro approximations

Projective operator errors imply full trace-norm errors, not half trace
distance. Pair errors are at most six times the single-macro tolerance;
singleton errors are at most twice that tolerance. The reference extension
allows an arbitrary entangled input and has no dimension factor. Numerical
word generation and global accumulation are separate obligations.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Qatlib Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMDensityError
open UPMMacroPreparation PhysicalGlobalState TriangleSpectralBound

noncomputable section

theorem phase_outerProduct {I : Type*} [Fintype I] [DecidableEq I]
    (c : ℂ) (hc : ‖c‖ = 1) (ψ : Qatlib.Foundations.PureStateMath.QState I) : outerProduct (c • ψ) = outerProduct ψ := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  ext i j
  change (c * ψ i) * star (c * ψ j) = ψ i * star (ψ j)
  rw [star_mul]
  calc
    _ = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = _ := by rw [hcc, one_mul]

theorem normalized_phase {I : Type*} [Fintype I]
    (c : ℂ) (hc : ‖c‖ = 1) (ψ : Qatlib.Foundations.PureStateMath.QState I) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.Normalized (c • ψ) := by
  simpa only [Qatlib.Foundations.PureStateMath.Normalized, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    hc, one_pow, one_mul] using hψ

/-- The norm is the wrapped Hilbert norm, not the sup norm of bare functions. -/
theorem pure_traceNorm_le_two_l2 {I : Type*} [Fintype I] [DecidableEq I]
    (u v : Qatlib.Foundations.PureStateMath.QState I) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    (outerProduct u - outerProduct v).traceNorm ≤ 2 * ‖toEuclidean_fromVec (u - v)‖ := by
  have huN : (∑ i, Complex.normSq (u i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Qatlib.Foundations.PureStateMath.Normalized] using hu
  have hvN : (∑ i, Complex.normSq (v i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Qatlib.Foundations.PureStateMath.Normalized] using hv
  have hmass : Real.sqrt (∑ i, Complex.normSq ((u - v) i)) =
      ‖toEuclidean_fromVec (u - v)‖ := by
    simp only [Complex.normSq_eq_norm_sq]
    rw [← norm_toEuclidean_fromVec_sq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have heq : outerProduct u - outerProduct v =
      Matrix.vecMulVec (u - v) (star u) + Matrix.vecMulVec v (star (u - v)) := by
    ext i j
    simp only [outerProduct_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.star_apply, star_sub, Complex.star_def]
    ring
  have hfirst := traceNorm_rankOne_le (u - v) u
  have hsecond := traceNorm_rankOne_le v (u - v)
  rw [huN, mul_one, hmass] at hfirst
  rw [hvN, one_mul, hmass] at hsecond
  rw [heq]
  exact (Matrix.traceNorm_add_le _ _).trans (by linarith)

/-- Complete output density error from the same actual unitary operator.
An individual macro's global phase disappears only after taking its outer product. -/
theorem projective_output_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : Qatlib.Foundations.PureStateMath.QState I) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (ApplyGate U ψ) - outerProduct (ApplyGate V ψ)).traceNorm ≤
      2 * ‖U - c • V‖ := by
  have hu := normalized_applyGate hU hψ
  have hv := normalized_phase c hc _ (normalized_applyGate hV hψ)
  have h := pure_traceNorm_le_two_l2 (ApplyGate U ψ) (c • ApplyGate V ψ) hu hv
  rw [phase_outerProduct c hc] at h
  have he : ApplyGate U ψ - c • ApplyGate V ψ = (U - c • V) *ᵥ ψ := by
    simp only [ApplyGate, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hn := l2_norm_mulVec_fromVec_le (U - c • V) ψ
  rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one] at hn
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hn (by norm_num))

/-- Tensoring with an untouched reference does not change the error bound,
even when the input is entangled with that reference. -/
theorem projective_output_traceNorm_reference {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (U V : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : Qatlib.Foundations.PureStateMath.QState (I × J)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (ApplyGate (TensorGate U 1) ψ) -
      outerProduct (ApplyGate (TensorGate V 1) ψ)).traceNorm ≤ 2 * ‖U - c • V‖ := by
  have h := projective_output_traceNorm (TensorGate U (1 : Matrix J J ℂ)) (TensorGate V 1)
    (tensorGate_unitary hU (Submonoid.one_mem _))
    (tensorGate_unitary hV (Submonoid.one_mem _)) c hc ψ hψ
  have he : c • TensorGate V (1 : Matrix J J ℂ) = TensorGate (c • V) 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [tensorGate_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [he, (l2_tensor_ancilla_error (J := J) U (c • V)).1] at h

theorem pairOperator_unitary (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    pairOperator S A B ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (tensorGate_unitary hA hB)
    (mul_mem pairCnot_unitary (tensorGate_unitary hS (Submonoid.one_mem _)))

def pairOutput (S A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  outerProduct (ApplyGate (pairOperator S A B) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)))

theorem pairOutput_physical (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (pairOutput S A B).PosSemidef ∧ Matrix.trace (pairOutput S A B) = 1 := by
  refine ⟨outerProduct_posSemidef _, ?_⟩
  rw [pairOutput, trace_outerProduct]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (normalized_applyGate (pairOperator_unitary S A B hS hA hB)
      (normalized_tensorState (normalized_ket 0) (normalized_ket 0)))

/-- Actual pair output versus the existing matched-pair target. Both use the
same CNOT and the phase derived from the same Cartesian spinors. -/
theorem pairOutput_traceNorm (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (a b : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1)
    (cs ca cb : ℂ) (hcs : ‖cs‖ = 1) (hca : ‖ca‖ = 1) (hcb : ‖cb‖ = 1) :
    let η := alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b))
    (pairOutput S A B - outerProduct (matchedPairState a b)).traceNorm ≤
      2 * (‖S - cs • schmidtGate η‖ + ‖A - ca • spinorFrame a‖ + ‖B - cb • spinorFrame b‖) := by
  intro η
  have hp := pairOperator_projective_error S A B a b η cs ca cb ha hb
    (alignedPhase_norm _) hcs hca hcb hA hB
  have h := projective_output_traceNorm (pairOperator S A B)
    (pairOperator (schmidtGate η) (spinorFrame a) (spinorFrame b))
    (pairOperator_unitary S A B hS hA hB)
    (pairOperator_unitary _ _ _ (schmidtGate_unitary η (alignedPhase_norm _))
      (spinorFrame_correct a ha).1 (spinorFrame_correct b hb).1)
    (ca * cb * cs) hp.2.1 (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0))
    (normalized_tensorState (normalized_ket 0) (normalized_ket 0))
  rw [pairOperator_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hp.2.2 (by norm_num))

theorem pairOutput_traceNorm_le_six (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (a b : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1)
    (cs ca cb : ℂ) (hcs : ‖cs‖ = 1) (hca : ‖ca‖ = 1) (hcb : ‖cb‖ = 1)
    (ζ : ℝ)
    (hεS : ‖S - cs • schmidtGate (alignedPhase
      (spinorWedge (cartesianSpinor a) (cartesianSpinor b)))‖ ≤ ζ)
    (hεA : ‖A - ca • spinorFrame a‖ ≤ ζ) (hεB : ‖B - cb • spinorFrame b‖ ≤ ζ) :
    (pairOutput S A B).PosSemidef ∧ Matrix.trace (pairOutput S A B) = 1 ∧
      (pairOutput S A B - outerProduct (matchedPairState a b)).traceNorm ≤ 6 * ζ := by
  have h := pairOutput_traceNorm S A B hS hA hB a b ha hb cs ca cb hcs hca hcb
  exact ⟨(pairOutput_physical S A B hS hA hB).1,
    (pairOutput_physical S A B hS hA hB).2, by dsimp only at h; linarith⟩

theorem singleton_output_traceNorm (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a : Fin 3 → ℝ)
    (ha : ∑ k, a k ^ 2 = 1) (label : Fin 2) (c : ℂ) (hc : ‖c‖ = 1) :
    (outerProduct (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket 0)) - outerProduct (blochCoinSpinor a label)).traceNorm ≤
      2 * ‖U - c • singletonGate a label‖ := by
  have h := projective_output_traceNorm U (singletonGate a label) hU
    (singletonGate_unitary a ha label) c hc (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0)
  rwa [singletonGate_zero] at h

/-- The statement Hamiltonian has norm at most the total nonnegative edge weight.
No simplicity or matching certificate is used in this coarse stability bound. -/
theorem graphHamiltonian_norm_le_weight {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (src dst : E → V) (hne : ∀ e, src e ≠ dst e) :
    ‖globalGraphHamiltonian w src dst‖ ≤ ∑ e, w e := by
  unfold globalGraphHamiltonian
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hp := TriangleSpectralBound.embedTwoQubit_qmcEdgeTerm_isHermitian (src e) (dst e) (hne e)
  have hi := TriangleSpectralBound.embedTwoQubit_qmcEdgeTerm_idem (src e) (dst e) (hne e)
  have hn : ‖embedTwoQubit (src e) (dst e) qmcEdgeTerm‖ ≤ 1 := by
    have he : ‖embedTwoQubit (src e) (dst e) qmcEdgeTerm‖ ^ 2 =
        ‖embedTwoQubit (src e) (dst e) qmcEdgeTerm‖ := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hp.eq, hi]
    nlinarith [norm_nonneg (embedTwoQubit (src e) (dst e) qmcEdgeTerm)]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw e)]
  exact (mul_le_mul_of_nonneg_left hn (hw e)).trans_eq (mul_one _)

theorem graph_energy_traceNorm_error {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (ρ σ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    |(Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re -
      (Matrix.trace (globalGraphHamiltonian w src dst * σ)).re| ≤
        (∑ e, w e) * (ρ - σ).traceNorm := by
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  calc
    _ ≤ ‖Matrix.trace (globalGraphHamiltonian w src dst * (ρ - σ))‖ := Complex.abs_re_le_norm _
    _ ≤ (globalGraphHamiltonian w src dst * (ρ - σ)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖globalGraphHamiltonian w src dst‖ * (ρ - σ).traceNorm :=
      Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (graphHamiltonian_norm_le_weight w hw src dst hne)
      (Matrix.traceNorm_nonneg _)

/-- Actual fixed words supply normalization and density; only the unresolved
compiler's projective amplitude error is an input to this stage consumer. -/
theorem fixed_word_traceNorm {n : ℕ} (word : List (FixedGateExecution.LocalGate n))
    (target : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (htarget : Qatlib.Foundations.PureStateMath.Normalized target)
    (c : ℂ) (hc : ‖c‖ = 1) :
    (FixedGateExecution.executeDensity word - outerProduct target).traceNorm ≤
      2 * ‖toEuclidean_fromVec (FixedGateExecution.executeState word - c • target)‖ := by
  have h := pure_traceNorm_le_two_l2 _ _ (FixedGateExecution.executeState_normalized word)
    (normalized_phase c hc target htarget)
  rwa [phase_outerProduct c hc] at h

/-- A literal mean over the same complete fair-bit tape. This transports a
compiler error; it does not construct that compiler or certify its cost. -/
theorem fixed_words_fair_mean_energy {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (b : ℕ) (program : Reg b → List (FixedGateExecution.LocalGate n))
    (target : Reg b → Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (htarget : ∀ bits, Qatlib.Foundations.PureStateMath.Normalized (target bits))
    (phase : Reg b → ℂ) (hphase : ∀ bits, ‖phase bits‖ = 1)
    (ε : ℝ) (hε : ∀ bits,
      ‖toEuclidean_fromVec (FixedGateExecution.executeState (program bits) -
        phase bits • target bits)‖ ≤ ε) :
    (∀ bits, (FixedGateExecution.executeDensity (program bits)).PosSemidef ∧
      Matrix.trace (FixedGateExecution.executeDensity (program bits)) = 1 ∧
      QueryCount (FixedGateExecution.fixedCircuit (program bits)) = 0 ∧
      GateCount (FixedGateExecution.fixedCircuit (program bits)) = (program bits).length) ∧
    (2 ^ b : ℝ)⁻¹ * ∑ bits : Reg b,
        (Matrix.trace (globalGraphHamiltonian w src dst * outerProduct (target bits))).re -
      2 * ε * (∑ e, w e) ≤
    (2 ^ b : ℝ)⁻¹ * ∑ bits : Reg b,
      (Matrix.trace (globalGraphHamiltonian w src dst *
        FixedGateExecution.executeDensity (program bits))).re := by
  refine ⟨?_, ?_⟩
  · intro bits
    exact ⟨(FixedGateExecution.executeDensity_physical _).1,
      (FixedGateExecution.executeDensity_physical _).2,
      (FixedGateExecution.fixedCircuit_counts _).1, (FixedGateExecution.fixedCircuit_counts _).2.1⟩
  · have hlocal (bits : Reg b) :
        (Matrix.trace (globalGraphHamiltonian w src dst * outerProduct (target bits))).re -
          2 * ε * (∑ e, w e) ≤
        (Matrix.trace (globalGraphHamiltonian w src dst *
          FixedGateExecution.executeDensity (program bits))).re := by
      have hd := (fixed_word_traceNorm (program bits) (target bits) (htarget bits)
        (phase bits) (hphase bits)).trans (mul_le_mul_of_nonneg_left (hε bits) (by norm_num))
      have he := graph_energy_traceNorm_error w hw src dst hne
        (FixedGateExecution.executeDensity (program bits)) (outerProduct (target bits))
      have hW : 0 ≤ ∑ e, w e := Finset.sum_nonneg fun e _ => hw e
      have hb' := (neg_le_abs _).trans (he.trans (mul_le_mul_of_nonneg_left hd hW))
      linarith
    calc
      _ = (2 ^ b : ℝ)⁻¹ * ∑ bits : Reg b,
          ((Matrix.trace (globalGraphHamiltonian w src dst * outerProduct (target bits))).re -
            2 * ε * (∑ e, w e)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bits _ => hlocal bits)
        (by positivity)

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMDensityError
