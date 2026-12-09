module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.PhaseWindow
public import Qatlib.Concepts.NativeNumerics.NumericalQFT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

The finite-precision inverse Fourier reference circuit preserves the
folded good window on either off-grid eigenphase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped Classical
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.NativeNumerics.NumericalQFT
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

namespace ExplicitQLS.FinitePhaseReadout

/-- Transport the decoder's event to the actual phase-register labels. -/
noncomputable def windowEvent (m : ℕ) (θ : ℝ) : Finset (Reg m) :=
  (Finset.univ.filter (PhaseWindow.good θ)).map (bitVecEquiv m).symm.toEmbedding

/-- The finite numerical inverse Fourier circuit on the phase register. -/
noncomputable def inverseWord (m : ℕ) : Circuit (Reg m) :=
  numericalDyadicCircuit (numericalPhaseBudget m 5) (localProgramAdjoint (localQFT m))

/-- A Born event with error at most (1/32) relative to the ideal Fourier
readout still hits the folded window with probability at least (3/4). -/
theorem window_of_error (actual ideal : ℝ) (hi : 8 / Real.pi ^ 2 ≤ ideal)
    (he : |actual - ideal| ≤ 1 / 32) : 3 / 4 ≤ actual := by
  have hp : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
  have haux : (25 / 32 : ℝ) * Real.pi ^ 2 ≤ 8 := by linarith only [hp]
  have hlo := le_trans ((le_div_iff₀ (pow_pos Real.pi_pos 2)).mpr haux) hi
  have hdist := (abs_le.mp he).1
  linarith only [hlo, hdist]

/-- Running the numerical word on the off-grid phase state hits the actual
decoder event for either Grover eigenphase. -/
theorem inverseWord_window (m : ℕ) (hm : 0 < m) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2) (hφ : φ = θ / Real.pi ∨ φ = -(θ / Real.pi)) :
    3 / 4 ≤ MeasureProb (Run (1 : Matrix (Reg m) (Reg m) ℂ) (inverseWord m)
      (relabelState (bitVecEquiv m).symm (offGridPhase (2 ^ m) φ))) (windowEvent m θ) := by
  let e := (bitVecEquiv m).symm
  let ψ := offGridPhase (2 ^ m) φ
  let S : Finset (Fin (2 ^ m)) := Finset.univ.filter (PhaseWindow.good θ)
  have hM : 2 ≤ 2 ^ m := by
    cases m with
    | zero => omega
    | succ m' =>
      have hp := Nat.two_pow_pos m'
      rw [pow_succ]
      omega
  have hn : Normalized ψ := ((offgrid_phase_kernel_formula (2 ^ m) φ ⟨0, by omega⟩
    (by omega)).2).2
  have he := (numerical_qft_forward_inverse_born_budget m 5 (relabelState e ψ) (S.map e)
    (normalized_relabelState e hn)).2
  change |MeasureProb (Run (1 : Matrix (Reg m) (Reg m) ℂ) (inverseWord m)
      (relabelState e ψ)) (windowEvent m θ) -
      MeasureProb (ApplyGate (relabelGate e (QFTMatrix (2 ^ m)))ᴴ (relabelState e ψ))
        (S.map e)| ≤ ((2 : ℝ) ⁻¹) ^ 5 at he
  rw [relabelGate_conjTranspose, applyGate_relabelGate, measureProb_relabelState] at he
  norm_num at he
  exact window_of_error _ _ (PhaseWindow.decoder_kernel_mass (2 ^ m) hM θ φ hθ0 hθπ hφ) he

/-- The numerical reference uses the actual inverse Fourier list of local
matrices and makes no matrix-oracle call. -/
theorem inverseWord_resources (m : ℕ) :
    Size (inverseWord m) = m + m * (m - 1) / 2 + m / 2 ∧ QueryCount (inverseWord m) = 0 := by
  constructor
  · simp [inverseWord, numericalDyadicCircuit, Size, localProgramAdjoint, localQFT_length]
  · have h (word : List (LocalQFTGate m)) :
        QueryCount (numericalDyadicCircuit (numericalPhaseBudget m 5) word) = 0 := by
      induction word with
      | nil => rfl
      | cons g word ih => simpa only [numericalDyadicCircuit_cons, QueryCount] using ih
    exact h _

end ExplicitQLS.FinitePhaseReadout
