import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreWord
import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# The same hard-core update with an unconditional mixed environment

The environment is a density matrix produced before it touches the system.
This module defines prepare/swap/discard on the full physical register and
compares its output with the existing pure-environment source. No neighborhood
predicate is measured, and no legal-support restriction is imposed on input.
The native measured factory and the explicit right-reference reordering are
consumed separately by NativeGraph and NativeReference.
-/

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Append an explicitly supplied environment density, without measuring data. -/
def hcAppendMixedEnvironment (η : Matrix (Fin 2) (Fin 2) ℂ) :
    MatrixMap (Reg n) (Reg n × Fin 2) ℂ where
  toFun X := X ⊗ₖ η
  map_add' X Y := Matrix.add_kronecker X Y η
  map_smul' a X := by simp only [Matrix.smul_kronecker, RingHom.id_apply]

/-- Actual full-space conditional SWAP followed by ordinary discard. -/
noncomputable def hcMixedEnvironmentStep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  traceRightRegisterLM'.comp
    ((MatrixMap.conj (hcFullSwap G v)).comp (hcAppendMixedEnvironment η))

theorem hcMixedEnvironmentStep_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcMixedEnvironmentStep G v η X =
      Matrix.traceRight (hcFullSwap G v * (X ⊗ₖ η) * (hcFullSwap G v)ᴴ) := by
  simp [hcMixedEnvironmentStep, hcAppendMixedEnvironment, MatrixMap.conj,
    traceRightRegisterLM'_apply]

theorem hcMixedEnvironmentStep_cp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.PosSemidef) :
    (hcMixedEnvironmentStep G v η).IsCompletelyPositive := by
  have ha : (hcAppendMixedEnvironment (n := n) η).IsCompletelyPositive :=
    MatrixMap.kron_kronecker_const (A := Reg n) (d := Fin 2) hη
  have hu : (MatrixMap.conj (hcFullSwap G v)).IsCompletelyPositive :=
    MatrixMap.conj_isCompletelyPositive _
  exact (ha.comp hu).comp (CPTPMap.traceRight (d₁ := Reg n) (d₂ := Fin 2)).cp

theorem hcMixedEnvironmentStep_tp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : Matrix.trace η = 1) :
    (hcMixedEnvironmentStep G v η).IsTracePreserving := by
  intro X
  have hU : (hcFullSwap G v)ᴴ * hcFullSwap G v = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (hcFullSwap_unitary G v)
  rw [hcMixedEnvironmentStep_apply, Matrix.traceRight_trace, Matrix.trace_mul_cycle]
  rw [hU, Matrix.one_mul, Matrix.trace_kronecker, hη, mul_one]

noncomputable def hcMixedEnvironmentChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η.PosSemidef) (htη : Matrix.trace η = 1) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcMixedEnvironmentStep G v η
  cp := hcMixedEnvironmentStep_cp G v η hη
  TP := hcMixedEnvironmentStep_tp G v η htη

/-- The pure preparation already used by the source is exactly tensor append. -/
theorem hcFullPrepare_outer_conj (q : Fin 2 → ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcFullPrepare (n := n) q * X * (hcFullPrepare (n := n) q)ᴴ = X ⊗ₖ outerProduct q := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [hcFullPrepare, Matrix.mul_apply, Matrix.conjTranspose_apply,
    outerProduct, Matrix.kroneckerMap_apply, mul_comm, mul_left_comm, mul_assoc,
    apply_ite]

/-- All complex operators, including illegal-sector coherences, use the same source. -/
theorem hcMixedEnvironmentStep_pure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) :
    hcMixedEnvironmentStep G v (outerProduct q) = hcFullStep G v q := by
  apply LinearMap.ext
  intro X
  rw [hcMixedEnvironmentStep_apply, hcFullStep_apply, hcFullDilation,
    Matrix.conjTranspose_mul, ← hcFullPrepare_outer_conj]
  simp only [Matrix.mul_assoc]

/-- The literal existing finite control word consumes the same pure special case. -/
theorem hcMixedEnvironmentStep_pure_word (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (v : Fin n) (q : Fin 2 → ℂ) :
    hcMixedEnvironmentStep G v (outerProduct q) = hcWordStep v (L v) q := by
  rw [hcMixedEnvironmentStep_pure]
  apply LinearMap.ext
  intro X
  exact (hcWordStep_eq_full G v (L v) (hmem v) q X).symm

section EnvironmentError

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Fix the actual joint input, and vary only its fresh environment. -/
def hcAttachToInput (X : Matrix I I ℂ) : MatrixMap (Fin 2) (I × Fin 2) ℂ where
  toFun η := X ⊗ₖ η
  map_add' η ζ := Matrix.kronecker_add X η ζ
  map_smul' a η := by simp only [Matrix.kronecker_smul, RingHom.id_apply]

noncomputable def hcEnvironmentResponse (X : Matrix I I ℂ)
    (U : Matrix (I × Fin 2) (I × Fin 2) ℂ) : MatrixMap (Fin 2) I ℂ :=
  traceRightRegisterLM'.comp ((MatrixMap.conj U).comp (hcAttachToInput X))

theorem hcEnvironmentResponse_apply (X : Matrix I I ℂ)
    (U : Matrix (I × Fin 2) (I × Fin 2) ℂ) (η : Matrix (Fin 2) (Fin 2) ℂ) :
    hcEnvironmentResponse X U η = Matrix.traceRight (U * (X ⊗ₖ η) * Uᴴ) := by
  simp [hcEnvironmentResponse, hcAttachToInput, MatrixMap.conj,
    traceRightRegisterLM'_apply]

theorem hcEnvironmentResponse_pos (X : Matrix I I ℂ) (hX : X.PosSemidef)
    (U : Matrix (I × Fin 2) (I × Fin 2) ℂ) :
    (hcEnvironmentResponse X U).IsPositive := by
  intro η hη
  rw [hcEnvironmentResponse_apply]
  exact ((hX.PosSemidef_kronecker hη).mul_mul_conjTranspose_same U).traceRight

theorem hcEnvironmentResponse_tp (X : Matrix I I ℂ) (hX : Matrix.trace X = 1)
    (U : Matrix (I × Fin 2) (I × Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (hcEnvironmentResponse X U).IsTracePreserving := by
  intro η
  rw [hcEnvironmentResponse_apply, Matrix.traceRight_trace, Matrix.trace_mul_cycle,
    hU, Matrix.one_mul, Matrix.trace_kronecker, hX, one_mul]

/-- No dimension factor, pure-input assumption, or legal-support premise.
Take I to include an arbitrary external reference. -/
theorem hcEnvironmentResponse_error (X : Matrix I I ℂ) (hX : X.PosSemidef)
    (htX : Matrix.trace X = 1) (U : Matrix (I × Fin 2) (I × Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (η ζ : Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η.IsHermitian) (hζ : ζ.IsHermitian) :
    Matrix.traceNorm (hcEnvironmentResponse X U η - hcEnvironmentResponse X U ζ) / 2 ≤
      Matrix.traceNorm (η - ζ) / 2 := by
  have h := positive_trace_preserving_hermitian_trace_contraction
    (hcEnvironmentResponse X U) (hcEnvironmentResponse_pos X hX U)
    (hcEnvironmentResponse_tp X htX U hU) (hη.sub hζ)
  rw [map_sub] at h
  linarith

end EnvironmentError

/-- Concrete consumer: the actual mixed environment perturbs the same source. -/
theorem hcMixedEnvironmentStep_error (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian)
    (q : Fin 2 → ℂ) (X : Matrix (Reg n) (Reg n) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    Matrix.traceNorm (hcMixedEnvironmentStep G v η X - hcFullStep G v q X) / 2 ≤
      Matrix.traceNorm (η - outerProduct q) / 2 := by
  have h := hcEnvironmentResponse_error X hX htX (hcFullSwap G v)
    (Matrix.mem_unitaryGroup_iff'.mp (hcFullSwap_unitary G v))
    η (outerProduct q) hη (outerProduct_posSemidef q).isHermitian
  simpa only [hcEnvironmentResponse_apply, ← hcMixedEnvironmentStep_apply,
    hcMixedEnvironmentStep_pure] using h

end QuantumAlgorithmResearch.CouplingWarmStart
