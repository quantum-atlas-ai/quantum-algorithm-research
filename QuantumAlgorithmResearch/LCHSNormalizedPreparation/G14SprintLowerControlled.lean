module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerAdaptive
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerMachineTarget

/-! # The same physical lower bound for coherent identity, forward, and inverse calls -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.MatrixGeometry.BranchUnitary
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-- The three modes of the stronger oracle are identity, ordinary, and adjoint. -/
def g14QueryMode {n : ℕ} (U : Operator n) (control : Fin 3) : Operator n :=
  if control = 0 then 1 else if control = 1 then U else Uᴴ

/-- The data output discards both the ancillary workspace and the query-mode register. -/
def g14ThreeWayLayout {n a d : ℕ} (e : (Fin n × Fin a) × Fin 3 ≃ Fin d) :
    Fin n × Fin (a * 3) ≃ Fin d :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc (Fin n) (Fin a) (Fin 3)).symm.trans e)

/-- Each stronger call is one unitary acting coherently in its three mode sectors. -/
noncomputable def g14ThreeWayAccess {n a d : ℕ} (e : (Fin n × Fin a) × Fin 3 ≃ Fin d)
    (U : Operator n) : Operator d :=
  relabelGate e (controlled fun mode : Fin 3 => TensorGate (g14QueryMode U mode) (1 : Operator a))

/-- The physical stronger oracle is unitary for every legal completion. -/
theorem g14ThreeWayAccess_unitary {n a d : ℕ} (e : (Fin n × Fin a) × Fin 3 ≃ Fin d)
    (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    g14ThreeWayAccess e U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  apply (relabelGate_mem_unitaryGroup e _).2
  apply controlled_unitary
  intro mode
  apply tensorGate_unitary _ (Submonoid.one_mem _)
  unfold g14QueryMode
  split
  · exact Submonoid.one_mem _
  split
  · exact hU
  · exact Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup hU

/-- A coherent selector does not increase the hard pair's distance. The identity block is
exactly common to the two oracles. -/
theorem g14ThreeWayAccess_distance {n a d : ℕ} (e : (Fin n × Fin a) × Fin 3 ≃ Fin d)
    (U V : Operator n) : ‖g14ThreeWayAccess e U - g14ThreeWayAccess e V‖ ≤ ‖U - V‖ := by
  let F (W : Operator n) (mode : Fin 3) := TensorGate (g14QueryMode W mode) (1 : Operator a)
  have hsub : controlled (F U) - controlled (F V) =
      controlled (fun mode : Fin 3 => F U mode - F V mode) := by
    ext ⟨i, c⟩ ⟨j, b⟩
    by_cases h : c = b
    · simp [controlled, blockDiagonal_apply, h]
    · simp [controlled, blockDiagonal_apply, h]
  change ‖relabelGate e (controlled (F U)) - relabelGate e (controlled (F V))‖ ≤ _
  rw [l2_norm_relabelGate_sub, hsub]
  apply g14Controlled_norm_le _ (norm_nonneg _)
  intro mode
  change ‖TensorGate (g14QueryMode U mode) (1 : Operator a) -
    TensorGate (g14QueryMode V mode) (1 : Operator a)‖ ≤ ‖U-V‖
  rw [TensorGate, TensorGate, kronecker_sub_left, l2_norm_kronecker]
  apply (mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le).trans
  unfold g14QueryMode
  by_cases h₀ : mode = 0
  · simp [h₀]
  by_cases h₁ : mode = 1
  · simp [h₁]
  · simp [h₀, h₁, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]

/-- A measured adaptive controller with arbitrary stopping and a coherent mode query has the
same physical conditioning lower bound. Each such query is charged one even when the
control selects the identity. -/
theorem g14PropagatorThreeWayExpectedLower {n a d R : ℕ} [Nontrivial (Fin n)]
    (H L : Operator n) (t : ℝ) (source : Fin n)
    (e : (Fin n × Fin a) × Fin 3 ≃ Fin d) (S : ℝ → Fin R)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {ζ ε Q : ℝ} (hζ : ζ < 1) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData (g14ThreeWayLayout e) code pc
          (prepQueryChannel (g14ThreeWayAccess e U) (g14ThreeWayAccess_unitary e U hU)) S ρ)
        (g14TargetDensity (g14ExactPropagator H L t) U source) (1-ζ) ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : ℕ),
      machinePrefixQueries code pc k
        (prepQueryChannel (g14ThreeWayAccess e U) (g14ThreeWayAccess_unitary e U hU)) S ρ ≤ Q) :
    ((1-ζ) * (1-ε)) ^ 2 * g14Condition (g14ExactPropagator H L t) / 8 ≤ Q :=
  g14PhysicalMachineExpectedLower_lift _ (g14ExactPropagator_isUnit H L t) source
    (g14ThreeWayLayout e) (g14ThreeWayAccess e) (g14ThreeWayAccess_unitary e)
    (g14ThreeWayAccess_distance e) S code pc ρ hρ htrace (sub_pos.mpr hζ) hε hcorrect hbudget

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
