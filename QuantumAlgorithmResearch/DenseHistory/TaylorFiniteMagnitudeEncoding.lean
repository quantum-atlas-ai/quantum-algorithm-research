import QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeData
import QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeApproximation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-!
The actual finite enclosure packet feeds the actual Taylor table and word.
The constructor consumes only rational L,U,tau and natural precision data.
The real normalization alpha occurs solely in the semantic enclosure and
original single-slot block-access assumptions. No equality p/Q=alpha*|tau|,
real-number reading operation, or assumed output correctness law is used.

The first encoding retains the tail at the actual produced magnitude rho.
The second has a completely finite rational error upper bound, using U*|tau|
for that tail and charging enclosure width plus the actual dyadic rounding.
Both have normalization two and the original actual initial frame.

Obtaining the enclosure, its width, and its bit/access costs remain explicit
input obligations. This adapter does not close the original G4/G5 goals.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFiniteMagnitudeEncoding

open Matrix
open TaylorStageAction TaylorRoutedStage TaylorReferenceLCU TaylorPrefixMasses
open scoped Classical Matrix.Norms.L2Operator

/-- Exactly the integer table emitted from the returned finite magnitude data. -/
def table (L U τ : ℚ) (b K : ℕ) : List ℕ :=
  let d := TaylorMagnitudeData.produce L U τ b
  TaylorWeightedPolynomial.lengthTable d.p d.Q K

theorem table_eq_packet (L U τ : ℚ) (b K : ℕ) :
    table L U τ b K=(TaylorMagnitudeData.taylorPacket L U τ b K).weights := rfl

theorem table_spec (L U τ : ℚ) (b K : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true) :
    (table L U τ b K).length=K+3 ∧
      (table L U τ b K).sum=(TaylorMagnitudeData.taylorPacket L U τ b K).denominator ∧
      0<(table L U τ b K).sum :=
  TaylorMagnitudeData.taylorPacket_spec L U τ b K hcheck

/-- Same actual PREPARE/SELECT/literal-inverse constructor, without Q or H. -/
def instructions (L U τ : ℚ) (b K k a n : ℕ) :
    List (TaylorQueryInstructions.Instruction
      (TaylorSelectStage.wireCount (width (table L U τ b K)) K a n)) :=
  TaylorActualLCU.instructions (table L U τ b K) k K a n τ

/-- Tail at the actual rho, plus enclosure-width and dyadic rounding errors. -/
noncomputable def roundedError (L U τ : ℚ) (b K k : ℕ) : ℝ :=
  let d := TaylorMagnitudeData.produce L U τ b
  TaylorMagnitudeApproximation.taylorError d.p d.Q K k+
    (((U:ℝ)-(L:ℝ))*abs (τ:ℝ)+1/(2:ℝ)^b)

/-- A finite rational error expression, with no inaccessible real alpha.
Evaluating and representing this rational is not claimed to have zero cost. -/
def finiteError (L U τ : ℚ) (b K k : ℕ) : ℚ :=
  (4*(1/(2:ℚ)^k)+2*(U*abs τ)^(K+1)/((K+1).factorial:ℚ))+
    ((U-L)*abs τ+1/(2:ℚ)^b)

theorem finiteError_cast (L U τ : ℚ) (b K k : ℕ) :
    (finiteError L U τ b K k:ℝ)=
      (4*(1/(2:ℝ)^k)+2*((U:ℝ)*abs (τ:ℝ))^(K+1)/((K+1).factorial:ℝ))+
        (((U:ℝ)-(L:ℝ))*abs (τ:ℝ)+1/(2:ℝ)^b) := by
  unfold finiteError
  push_cast
  rfl

/-- This is an inequality about the actual output of Nat.div, obtained by
consuming the producer's proved enclosure theorem. -/
theorem totalError_le_roundedError (L U τ : ℚ) (b K k : ℕ) (α : ℝ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true)
    (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ)) :
    TaylorMagnitudeApproximation.totalError
      (TaylorMagnitudeData.produce L U τ b).p (TaylorMagnitudeData.produce L U τ b).Q K k α τ ≤
      roundedError L U τ b K k := by
  obtain ⟨hL,_,hcap⟩ := (TaylorMagnitudeData.inputOK_iff L U τ).mp hcheck
  have hs := TaylorMagnitudeData.produce_enclosure_spec L U τ b α hL hlo hhi hcap
  dsimp only [TaylorMagnitudeApproximation.totalError, roundedError,
    TaylorMagnitudeApproximation.magnitude]
  exact add_le_add le_rfl hs.2.2.2.2

/-- A finite cap on the actual generated rho; no true-alpha comparison is
performed by the constructor or finite input check. -/
theorem produced_magnitude_le_upper (L U τ : ℚ) (b : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true) :
    TaylorMagnitudeApproximation.magnitude
      (TaylorMagnitudeData.produce L U τ b).p (TaylorMagnitudeData.produce L U τ b).Q ≤
      (U:ℝ)*abs (τ:ℝ) := by
  obtain ⟨hL,hLU,_⟩ := (TaylorMagnitudeData.inputOK_iff L U τ).mp hcheck
  have hr := (TaylorMagnitudeData.produce_bracket L U τ b hL).2.1
  have hc := (Rat.cast_le (K := ℝ)).2 hr
  dsimp only [TaylorMagnitudeData.sample] at hc
  push_cast at hc
  have hLUreal : (L:ℝ)≤(U:ℝ) := (Rat.cast_le (K := ℝ)).2 hLU
  exact hc.trans (mul_le_mul_of_nonneg_right hLUreal (abs_nonneg (τ:ℝ)))

theorem roundedError_le_finiteError (L U τ : ℚ) (b K k : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true) :
    roundedError L U τ b K k≤(finiteError L U τ b K k:ℝ) := by
  let d := TaylorMagnitudeData.produce L U τ b
  have hρ := produced_magnitude_le_upper L U τ b hcheck
  have hp := pow_le_pow_left₀ (TaylorMagnitudeApproximation.magnitude_nonneg d.p d.Q) hρ (K+1)
  have ht := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤2 by norm_num))
    (show (0:ℝ)≤((K+1).factorial:ℝ) by positivity)
  rw [finiteError_cast]
  dsimp only [roundedError, TaylorMagnitudeApproximation.taylorError]
  exact add_le_add (add_le_add le_rfl ht) le_rfl

theorem totalError_le_finiteError (L U τ : ℚ) (b K k : ℕ) (α : ℝ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true)
    (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ)) :
    TaylorMagnitudeApproximation.totalError
      (TaylorMagnitudeData.produce L U τ b).p (TaylorMagnitudeData.produce L U τ b).Q K k α τ ≤
      (finiteError L U τ b K k:ℝ) :=
  (totalError_le_roundedError L U τ b K k α hcheck hlo hhi).trans
    (roundedError_le_finiteError L U τ b K k hcheck)

theorem finiteError_nonneg (L U τ : ℚ) (b K k : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true) : 0≤finiteError L U τ b K k := by
  obtain ⟨hL,hLU,_⟩ := (TaylorMagnitudeData.inputOK_iff L U τ).mp hcheck
  have hU : 0≤U := hL.trans hLU
  have hwidth : 0≤U-L := sub_nonneg.mpr hLU
  unfold finiteError
  positivity

theorem instructions_legal (L U τ : ℚ) (b K k a n : ℕ) :
    TaylorQueryInstructions.Legal (instructions L U τ b K k a n) :=
  TaylorActualLCU.instructions_legal _ k K a n τ

/-- Query and known costs belong to this same finite word and same table. -/
theorem compiled_resources (L U τ : ℚ) (b K k a n : ℕ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions L U τ b K k a n))=K ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions L U τ b K k a n)) ≤
        2*(TaylorPreparationPlacement.instructions (table L U τ b K) k K a n).length+
          K*(1200*width (table L U τ b K)+604+6*a)+1200*width (table L U τ b K)+606 :=
  TaylorActualLCU.compiled_resources _ k K a n τ

set_option maxHeartbeats 800000 in
/-- Same actual finite table and word, with actual-rho tail and finite rounding
budget. The physical input normalization alpha may be irrational. The original
paid access condition remains conditional on K>0, hence is vacuous at K=0. -/
theorem actual_scale_two_encoding (L U τ : ℚ) (b K k a n : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0<α) (hHnorm : ‖H‖≤α)
    (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (table L U τ b K)) K a n)
      (Physical (width (table L U τ b K)) K a n) ℂ)
    (hsrc : ∀ hK : 0<K, Qsrc=portOracle (width (table L U τ b K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=(α:ℂ)⁻¹ • H) :
    BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
      (evaluate Qsrc (TaylorQueryInstructions.compile (instructions L U τ b K k a n)))
      (initialFrame (table L U τ b K) K a n seed)
      (initialFrame (table L U τ b K) K a n seed) 2 (roundedError L U τ b K k) := by
  let d := TaylorMagnitudeData.produce L U τ b
  have hd := TaylorMagnitudeData.checked_admissible L U τ b hcheck
  have henc := TaylorMagnitudeApproximation.actual_scale_two_encoding d.p d.Q K k a n
    hd.1 hd.2 τ H hH α hα hHnorm V hV Qsrc hsrc seed hcorner
  exact henc.mono (totalError_le_roundedError L U τ b K k α hcheck hlo hhi)

set_option maxHeartbeats 800000 in
/-- The literal original-H consumer with a finite rational error upper bound.
No exact p/Q equality, alpha-reader, or assumed success/circuit action law is
an input. The enclosure certificate is semantic and its acquisition is charged
separately; inputOK checks only the supplied finite rational data. -/
theorem actual_finite_error_encoding (L U τ : ℚ) (b K k a n : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ=true)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0<α) (hHnorm : ‖H‖≤α)
    (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (table L U τ b K)) K a n)
      (Physical (width (table L U τ b K)) K a n) ℂ)
    (hsrc : ∀ hK : 0<K, Qsrc=portOracle (width (table L U τ b K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=(α:ℂ)⁻¹ • H) :
    BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
      (evaluate Qsrc (TaylorQueryInstructions.compile (instructions L U τ b K k a n)))
      (initialFrame (table L U τ b K) K a n seed)
      (initialFrame (table L U τ b K) K a n seed) 2 (finiteError L U τ b K k:ℝ) := by
  exact (actual_scale_two_encoding L U τ b K k a n hcheck H hH α hα hHnorm hlo hhi
    V hV Qsrc hsrc seed hcorner).mono (roundedError_le_finiteError L U τ b K k hcheck)

end QuantumAlgorithmResearch.DenseHistory.TaylorFiniteMagnitudeEncoding
