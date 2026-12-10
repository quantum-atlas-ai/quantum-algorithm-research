import QuantumAlgorithmResearch.DenseHistory.TaylorFinitePrecision
import QuantumAlgorithmResearch.DenseHistory.TaylorCoherentRepeat
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A finite rational-time, finite-precision consumer of the actual repeated
Taylor word. The enclosure and original controlled source remain explicit
inputs. No per-round reset or successful-output certificate is assumed. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFiniteEvolution

open Matrix
open TaylorPrefixMasses TaylorStageAction TaylorRoutedStage TaylorReferenceLCU
open TaylorFrameReflection TaylorCoherentOAA
open scoped Classical Matrix.Norms.L2Operator

def jointPrecision (s r : ℕ) : ℕ := s+Nat.clog 2 (max 1 r)

def segmentTime (T : ℚ) (r : ℕ) : ℚ := T/(r:ℚ)

def inputOK (L U T : ℚ) (s r : ℕ) : Bool :=
  decide (0<r) && TaylorFinitePrecision.finiteCheck L U (segmentTime T r) (jointPrecision s r)

theorem inputOK_iff (L U T : ℚ) (s r : ℕ) :
    inputOK L U T s r=true ↔ 0<r ∧
      TaylorFinitePrecision.finiteCheck L U (segmentTime T r) (jointPrecision s r)=true := by
  simp [inputOK]

def table (L U T : ℚ) (s r : ℕ) : List ℕ :=
  TaylorFiniteMagnitudeEncoding.table L U (segmentTime T r)
    (TaylorFinitePrecision.magnitudeBits (jointPrecision s r))
    (TaylorFinitePrecision.truncation (jointPrecision s r))

def instructions (L U T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    List (TaylorQueryInstructions.Instruction
      (extendedWidth (width (table L U T s r))
        (TaylorFinitePrecision.truncation (jointPrecision s r)) a n)) :=
  TaylorCoherentRepeat.instructions (table L U T s r)
    (TaylorFinitePrecision.preparationBits (jointPrecision s r))
    (TaylorFinitePrecision.truncation (jointPrecision s r)) a n r (segmentTime T r) seed

theorem instructions_legal (L U T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    TaylorQueryInstructions.Legal (instructions L U T s r a n seed) :=
  TaylorCoherentRepeat.instructions_legal _ _ _ a n r _ seed

theorem direction_counts (L U T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    TaylorQueryInstructions.forwardCount (instructions L U T s r a n seed)=
        2*r*TaylorFinitePrecision.truncation (jointPrecision s r) ∧
      TaylorQueryInstructions.backwardCount (instructions L U T s r a n seed)=
        r*TaylorFinitePrecision.truncation (jointPrecision s r) :=
  TaylorCoherentRepeat.direction_counts _ _ _ a n r _ seed

theorem compiled_resources (L U T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions L U T s r a n seed))=
        3*r*TaylorFinitePrecision.truncation (jointPrecision s r) ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions L U T s r a n seed)) ≤
        r*(3*adjointGateCount (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (table L U T s r)
            (TaylorFinitePrecision.preparationBits (jointPrecision s r))
            (TaylorFinitePrecision.truncation (jointPrecision s r)) a n (segmentTime T r)))+
          4*(2*(TaylorFinitePrecision.truncation (jointPrecision s r)*a)+
            TaylorZeroReflection.cost (auxWidth (width (table L U T s r))
              (TaylorFinitePrecision.truncation (jointPrecision s r)) a))+6) :=
  ⟨(TaylorCoherentRepeat.compiled_counts _ _ _ a n r _ seed).1,
    TaylorCoherentRepeat.compiled_gate_bound _ _ _ a n r _ seed⟩

/-- The finite logarithmic precision surplus pays all r coherent errors. -/
theorem repeated_dyadic_budget (s r : ℕ) :
    (r:ℝ)*(1/(2:ℝ)^jointPrecision s r)≤1/(2:ℝ)^s := by
  let c := Nat.clog 2 (max 1 r)
  have hr : (r:ℝ)≤(2:ℝ)^c := by
    exact_mod_cast (le_max_right 1 r).trans (Nat.le_pow_clog (by omega) (max 1 r))
  have hscaled : (r:ℝ)*(1/(2:ℝ)^c)≤1 := by
    calc
      _ ≤ (2:ℝ)^c*(1/(2:ℝ)^c) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = 1 := by field_simp
  calc
    _ = (1/(2:ℝ)^s)*((r:ℝ)*(1/(2:ℝ)^c)) := by
      dsimp only [jointPrecision,c]
      rw [pow_add]
      ring
    _ ≤ (1/(2:ℝ)^s)*1 := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = _ := mul_one _

/-- Exact time composition, independently of any Taylor approximation. -/
theorem evolution_power {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (τ : ℝ) (r : ℕ) :
    (hamiltonianEvolution H τ)^r=hamiltonianEvolution H ((r:ℝ)*τ) := by
  induction r with
  | zero => simp [hamiltonianEvolution]
  | succ r ih =>
    rw [pow_succ,ih]
    change HamiltonianEvolution H ((r:ℝ)*τ)*HamiltonianEvolution H τ=_
    rw [← hamiltonianEvolution_add]
    congr 1
    push_cast
    ring

theorem segment_evolution_power {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (T : ℚ) (r : ℕ) (hr : 0<r) :
    (hamiltonianEvolution H (segmentTime T r:ℝ))^r=hamiltonianEvolution H (T:ℝ) := by
  rw [evolution_power]
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  congr 1
  simp only [segmentTime,Rat.cast_div,Rat.cast_natCast]
  exact mul_div_cancel₀ (T:ℝ) hr0

set_option maxHeartbeats 800000 in
/-- The emitted finite word meets a requested full-workspace precision for
the original Hamiltonian at the original rational total time. The check reads
only rational data and naturals; acquiring the true enclosure is not free. -/
theorem actual_hamiltonian_consumer (L U T : ℚ) (s r a n : ℕ)
    (hcheck : inputOK L U T s r=true)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0<α) (hHnorm : ‖H‖≤α)
    (hlo : (L:ℝ)≤α) (hhi : α≤(U:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (table L U T s r))
        (TaylorFinitePrecision.truncation (jointPrecision s r)) a n)
      (Physical (width (table L U T s r))
        (TaylorFinitePrecision.truncation (jointPrecision s r)) a n) ℂ)
    (hsrc : ∀ hK : 0<TaylorFinitePrecision.truncation (jointPrecision s r),
      Qsrc=portOracle (width (table L U T s r))
        (TaylorFinitePrecision.truncation (jointPrecision s r)) a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=(α:ℂ)⁻¹ • H)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width (table L U T s r))
          (TaylorFinitePrecision.truncation (jointPrecision s r)) a n Qsrc)
          (TaylorQueryInstructions.compile (instructions L U T s r a n seed)) *ᵥ
          (scratchFrame (width (table L U T s r))
            (TaylorFinitePrecision.truncation (jointPrecision s r)) a n *ᵥ
              (initialFrame (table L U T s r)
                (TaylorFinitePrecision.truncation (jointPrecision s r)) a n seed *ᵥ ψ)) -
        scratchFrame (width (table L U T s r))
          (TaylorFinitePrecision.truncation (jointPrecision s r)) a n *ᵥ
            (initialFrame (table L U T s r)
              (TaylorFinitePrecision.truncation (jointPrecision s r)) a n seed *ᵥ
                (hamiltonianEvolution H (T:ℝ) *ᵥ ψ)))‖ ≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ := by
  obtain ⟨hr,hfinite⟩ := (inputOK_iff L U T s r).mp hcheck
  have hinput := ((TaylorFinitePrecision.finiteCheck_iff L U (segmentTime T r)
    (jointPrecision s r)).mp hfinite).1
  have henc := TaylorFiniteMagnitudeEncoding.actual_finite_error_encoding L U (segmentTime T r)
    (TaylorFinitePrecision.magnitudeBits (jointPrecision s r))
    (TaylorFinitePrecision.truncation (jointPrecision s r))
    (TaylorFinitePrecision.preparationBits (jointPrecision s r)) a n hinput H hH α hα hHnorm
    hlo hhi V hV Qsrc hsrc seed hcorner
  have h := TaylorCoherentRepeat.clean_workspace_error (table L U T s r)
    (TaylorFinitePrecision.preparationBits (jointPrecision s r))
    (TaylorFinitePrecision.truncation (jointPrecision s r)) a n r (segmentTime T r) seed Qsrc
    (hamiltonianEvolution H (segmentTime T r:ℝ))
    (TaylorFinitePrecision.finiteError L U (segmentTime T r) (jointPrecision s r):ℝ)
    (TaylorHamiltonianPolynomial.target_unitary H hH (segmentTime T r)) henc ψ
  rw [segment_evolution_power H T r hr] at h
  have hb := TaylorFinitePrecision.checked_coherent_budget L U (segmentTime T r)
    (jointPrecision s r) hfinite
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (repeated_dyadic_budget s r) (norm_nonneg _)))

end QuantumAlgorithmResearch.DenseHistory.TaylorFiniteEvolution
