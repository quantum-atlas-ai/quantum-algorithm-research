module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SpectralSampling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteTicketSampling
import Mathlib.Tactic.FieldSimp

/-!

# True probabilities in finite-word spectral resampling
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

@[expose] public section

variable {k : ℕ}

/-- An actual ticket selects one stored edge occurrence and determines its
importance weight. The normalized matrices are proof coordinates for the stored edges. -/
noncomputable def ticketMatrix (weights : List ℕ) (piece : Fin weights.length → FinMatrix k)
    (bound : ℝ) (ticket : Fin weights.sum) : FinMatrix k :=
  (locateTicket weights ticket.val).elim 0 (fun i => (bound * (weights.get i : ℝ))⁻¹ • piece i)

/-- The covariance of the literal tickets is isotropic once the normalized pieces
sum to the identity. The calculation uses the actual ticket multiplicities. -/
theorem ticketMatrix_mean (weights : List ℕ) (piece : Fin weights.length → FinMatrix k)
    (hWeights : ∀ i, 0 < weights.get i) (hPieces : (∑ i, piece i) = 1)
    (bound : ℝ) (hb : 0 < bound) :
    (∑ ticket, ticketMatrix weights piece bound ticket) = bound⁻¹ • (1 : FinMatrix k) := by
  unfold ticketMatrix
  rw [ticket_sum_nsmul, ← hPieces, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hi : 0 < (weights.get i : ℝ) := by exact_mod_cast hWeights i
  field_simp

/-- Spectral concentration for the actual discrete resampling distribution.
The envelope is a bound on each normalized edge divided by its real ticket mass. -/
theorem ticketSpectral_failure (hk : 0 < k) (weights : List ℕ) (hTotal : 0 < weights.sum)
    (piece : Fin weights.length → FinMatrix k) (hWeights : ∀ i, 0 < weights.get i)
    (hPieces : (∑ i, piece i) = 1) (hPSD : ∀ i, (piece i).PosSemidef)
    (bound : ℝ) (hb : 0 < bound)
    (hEnvelope : ∀ i, piece i ≤ (bound * (weights.get i : ℝ)) • (1 : FinMatrix k))
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let μ := 1 / (bound * (weights.sum : ℝ))
    let run (seed : Fin d → Fin weights.sum) := sampledMatrixSum (ticketMatrix weights piece bound) seed
    seedChance (fun seed => ¬ ((1 - ε) * (d : ℝ) * μ) • (1 : FinMatrix k) ≤ run seed ∨
      ¬ run seed ≤ ((1 + ε) * (d : ℝ) * μ) • (1 : FinMatrix k)) ≤
        2 * (k : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
  let : Nonempty (Fin weights.sum) := ⟨⟨0, hTotal⟩⟩
  let μ := 1 / (bound * (weights.sum : ℝ))
  have hTotalR : 0 < (weights.sum : ℝ) := by exact_mod_cast hTotal
  have hMean :
      (∑ ticket, ticketMatrix weights piece bound ticket) =
        ((Fintype.card (Fin weights.sum) : ℝ) * μ) • (1 : FinMatrix k) := by
    rw [ticketMatrix_mean weights piece hWeights hPieces bound hb, Fintype.card_fin]
    congr 1
    dsimp [μ]
    field_simp
  have hBound (ticket : Fin weights.sum) :
      (ticketMatrix weights piece bound ticket).PosSemidef ∧ ticketMatrix weights piece bound ticket ≤ 1 := by
    obtain ⟨i, hi⟩ := locateTicket_exists weights ticket.val ticket.isLt
    simp only [ticketMatrix, hi, Option.elim_some]
    let a := bound * (weights.get i : ℝ)
    have ha : 0 < a := mul_pos hb (by exact_mod_cast hWeights i)
    refine ⟨(hPSD i).rsmul (inv_nonneg.mpr ha.le), ?_⟩
    have h := (Matrix.le_iff.mp (hEnvelope i)).rsmul (inv_nonneg.mpr ha.le)
    rw [Matrix.le_iff]
    change (1 - a⁻¹ • piece i).PosSemidef
    change (a⁻¹ • (a • (1 : FinMatrix k) - piece i)).PosSemidef at h
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using h
  exact finite_matrix_spectral_failure hk _ hBound μ (by dsimp [μ]; positivity) hMean d ε hε hε₁

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
