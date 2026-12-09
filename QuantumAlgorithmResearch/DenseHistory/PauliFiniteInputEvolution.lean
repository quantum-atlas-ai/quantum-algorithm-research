import QuantumAlgorithmResearch.DenseHistory.FinitePauliTotalEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliActualSourceBudget
import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticNoncommutingLCHS
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite-input evolution of the original rational Pauli prefix cut on
the original n-site register. All schedule, packet, source precision and
instructions are computed from rational input. The source is the actual
finite source word; no source/corner/norm or positive-scale success premise
is accepted. TotalEvolution retains the same physical embedding in its
zero-scale branch, and coefficient rounding is still charged in that branch.

The final estimate concerns originalCut, not the full chain, a locality
replacement, an observable or the clock algorithm. No fixed-alphabet
compiler is supplied.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteInputEvolution

open Matrix Qatlib
open scoped Matrix.Norms.L2Operator

/-- Positive finite rational source-bias budget, including signed/zero T. -/
def kappa (T : ℚ) (s : ℕ) : ℚ :=
  1 / ((2 : ℚ) ^ (s + 2) * (abs T + 1))

theorem kappa_pos (T : ℚ) (s : ℕ) : 0 < kappa T s := by
  unfold kappa
  positivity

theorem kappa_real (T : ℚ) (s : ℕ) :
    (kappa T s : ℝ) = 1 / ((2 : ℝ) ^ (s + 2) * (abs (T : ℝ) + 1)) := by
  simp only [kappa, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_abs]

theorem time_kappa_le (T : ℚ) (s : ℕ) :
    abs (T : ℝ) * (kappa T s : ℝ) ≤ 1 / (2 : ℝ) ^ (s + 2) := by
  have hp : 0 < (2 : ℝ) ^ (s + 2) := by positivity
  have ht : 0 < abs (T : ℝ) + 1 := by positivity
  rw [kappa_real, mul_one_div]
  apply (div_le_div_iff₀ (mul_pos hp ht) hp).mpr
  nlinarith

/-- The chosen source bias fits in the unused half of the output budget.
The stronger factor 3/4 is retained in the consumer before this final step. -/
theorem scalar_budget (T : ℚ) (s : ℕ) :
    1 / (2 : ℝ) ^ (s + 1) + abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4) ≤
      1 / (2 : ℝ) ^ s := by
  have hk : 0 ≤ (kappa T s : ℝ) := by exact_mod_cast (kappa_pos T s).le
  have ht : 0 ≤ abs (T : ℝ) := abs_nonneg _
  have hquarter : abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4) ≤
      abs (T : ℝ) * (kappa T s : ℝ) := by
    nlinarith [mul_nonneg ht hk]
  have hpow : (2 : ℝ) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : 1 / (2 : ℝ) ^ (s + 2) ≤ 1 / (2 : ℝ) ^ (s + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hsum : 1 / (2 : ℝ) ^ (s + 1) + 1 / (2 : ℝ) ^ (s + 1) =
      1 / (2 : ℝ) ^ s := by
    rw [pow_succ]
    field_simp
    ring
  calc
    _ ≤ 1 / (2 : ℝ) ^ (s + 1) + 1 / (2 : ℝ) ^ (s + 1) :=
      add_le_add le_rfl (hquarter.trans ((time_kappa_le T s).trans hsmall))
    _ = _ := hsum

/-- Exactly the budget producer's packet, not a separate rounded model. -/
def dataPacket (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    PauliDyadicWeights.Packet n :=
  PauliSourceBudget.packet n R hRn (kappa T s) h J

def sourcePrecision (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) : ℕ :=
  PauliSourceBudget.preparePrecision n R hRn (kappa T s) h J

abbrev wireCount (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  FinitePauliTotalEvolution.wireCount (dataPacket n R hRn T s h J) T (s + 1)

abbrev Extended (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  FinitePauliTotalEvolution.Extended (dataPacket n R hRn T s h J) T (s + 1)

/-- Actual fully substituted finite gate word. Its constructor reads no
real normalization, target matrix, source oracle or successful output law. -/
def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (TaylorQueryInstructions.Instruction (wireCount n R hRn T s h J)) :=
  FinitePauliTotalEvolution.instructions (dataPacket n R hRn T s h J)
    (sourcePrecision n R hRn T s h J) T (s + 1)

theorem instructions_legal (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) : TaylorQueryInstructions.Legal (instructions n R hRn T s h J) :=
  FinitePauliTotalEvolution.instructions_legal _ _ _ _

/-- No query remains. The known-gate count includes every actual controlled
source expansion and is zero only in the finite zero-scale branch. -/
theorem instructions_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions n R hRn T s h J)) = 0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions n R hRn T s h J)) =
        if 0 < PauliDyadicWeights.scale (dataPacket n R hRn T s h J) then
          adjointGateCount (TaylorQueryInstructions.compile
            (TaylorRationalEvolution.instructions
              (PauliDyadicWeights.scale (dataPacket n R hRn T s h J)) T (s + 1)
              (FinitePauliEvolution.sourceAux (dataPacket n R hRn T s h J)) n
              (FinitePauliEvolution.seed (dataPacket n R hRn T s h J)))) +
            (3 * FinitePauliEvolution.repetitions (dataPacket n R hRn T s h J) T *
              FinitePauliEvolution.truncation (dataPacket n R hRn T s h J) T (s + 1)) *
              (FinitePauliSourceWord.controlled (dataPacket n R hRn T s h J)
                (sourcePrecision n R hRn T s h J)).length
        else 0 :=
  FinitePauliTotalEvolution.instructions_resources _ _ _ _

noncomputable def evolutionMatrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    Matrix (Extended n R hRn T s h J) (Extended n R hRn T s h J) ℂ :=
  FinitePauliTotalEvolution.evolutionMatrix (dataPacket n R hRn T s h J)
    (sourcePrecision n R hRn T s h J) T (s + 1)

theorem evolutionMatrix_evaluate (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    evolutionMatrix n R hRn T s h J =
      evaluate (1 : Matrix (Extended n R hRn T s h J) (Extended n R hRn T s h J) ℂ)
        (TaylorQueryInstructions.compile (instructions n R hRn T s h J)) := rfl

/-- True composite physical frame: all old initial banks and the additional
OAA scratch. This is not a fresh-state promise between repetitions. -/
noncomputable def embeddingFrame {n : ℕ} (p : PauliDyadicWeights.Packet n)
    (T : ℚ) (t : ℕ) : Matrix (FinitePauliEvolution.Extended p T t) (Reg n) ℂ :=
  TaylorCoherentOAA.scratchFrame (TaylorPrefixMasses.width (FinitePauliEvolution.table p T t))
      (FinitePauliEvolution.truncation p T t) (FinitePauliEvolution.sourceAux p) n *
    TaylorReferenceLCU.initialFrame (FinitePauliEvolution.table p T t)
      (FinitePauliEvolution.truncation p T t) (FinitePauliEvolution.sourceAux p) n
      (FinitePauliEvolution.seed p)

theorem embeddingFrame_isometry {n : ℕ} (p : PauliDyadicWeights.Packet n)
    (T : ℚ) (t : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (embeddingFrame p T t) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (TaylorCoherentOAA.scratchFrame_isometry _ _ _ _)
    (TaylorActualLCU.initialFrame_isometry _ _ _ _ _)

theorem embeddingFrame_mulVec {n : ℕ} (p : PauliDyadicWeights.Packet n)
    (T : ℚ) (t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    embeddingFrame p T t *ᵥ ψ = FinitePauliEvolution.embedState p T t ψ := by
  unfold embeddingFrame FinitePauliEvolution.embedState
  exact (Matrix.mulVec_mulVec _ _ _).symm

/-- The actual complete embedding preserves arbitrary data-vector errors. -/
theorem embed_difference_norm {n : ℕ} (p : PauliDyadicWeights.Packet n)
    (T : ℚ) (t : ℕ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (FinitePauliEvolution.embedState p T t ψ -
      FinitePauliEvolution.embedState p T t φ)‖ = ‖toEuclidean_fromVec (ψ - φ)‖ := by
  rw [← embeddingFrame_mulVec, ← embeddingFrame_mulVec, ← Matrix.mulVec_sub]
  exact isometry_mulVec_norm (embeddingFrame_isometry p T t) (ψ - φ)

noncomputable def embedState (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) : Qatlib.Foundations.PureStateMath.QState (Extended n R hRn T s h J) :=
  FinitePauliEvolution.embedState (dataPacket n R hRn T s h J) T (s + 1) ψ

theorem originalCut_hermitian (n R : ℕ) (h J : ℕ → ℚ) :
    (PauliSourceBudget.originalCut n R h J).IsHermitian :=
  FilteredEvolution.PauliChain.cut_hermitian n R (fun j => (h j : ℝ)) (fun j => (J j : ℝ))

/-- Signed-time Duhamel estimate for the actual source Hamiltonian and the
actual unrounded cut. Both Hermiticity facts and the 3κ/4 bias are proved. -/
theorem target_operator_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    ‖hamiltonianEvolution
        (PauliActualSourceBudget.actualHamiltonian n R hRn (kappa T s) h J) (T : ℝ) -
      hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ)‖ ≤
      abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4) := by
  have hb := PauliActualSourceBudget.original_actual_error n R hRn (kappa T s) h J
    (kappa_pos T s)
  rw [norm_sub_rev] at hb
  exact (static_lchs_hamiltonian_evolution_stability _ _
    (PauliActualSourceBudget.actualHamiltonian_hermitian n R hRn (kappa T s) h J)
    (originalCut_hermitian n R h J) (T : ℝ)).trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

private theorem wrapped_triangle {I : Type*} [Fintype I] (u v w : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (u - w)‖ ≤
      ‖toEuclidean_fromVec (u - v)‖ + ‖toEuclidean_fromVec (v - w)‖ := by
  have hs : u - w = (u - v) + (v - w) := by abel
  rw [hs]
  exact norm_add_le (toEuclidean_fromVec (u - v)) (toEuclidean_fromVec (v - w))

set_option maxHeartbeats 800000 in
/-- Complete finite rational-input consumer, with the original cut on the
same n-site register as target. No source, corner, normalization, positivity,
Hamiltonian norm or output-success premise remains. All output wires and
the same physical initial embedding are retained, including at mass zero. -/
theorem original_hamiltonian_consumer (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evolutionMatrix n R hRn T s h J *ᵥ embedState n R hRn T s h J ψ -
        embedState n R hRn T s h J
          (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ) *ᵥ ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec ψ‖ := by
  let p := dataPacket n R hRn T s h J
  let kH := sourcePrecision n R hRn T s h J
  let A := PauliActualSourceBudget.actualHamiltonian n R hRn (kappa T s) h J
  let O := PauliSourceBudget.originalCut n R h J
  let v := hamiltonianEvolution A (T : ℝ) *ᵥ ψ
  let w := hamiltonianEvolution O (T : ℝ) *ᵥ ψ
  have hrun := FinitePauliTotalEvolution.actual_hamiltonian_consumer p kH T (s + 1) ψ
  change ‖toEuclidean_fromVec
    (evolutionMatrix n R hRn T s h J *ᵥ embedState n R hRn T s h J ψ -
      embedState n R hRn T s h J v)‖ ≤
      (1 / (2 : ℝ) ^ (s + 1)) * ‖toEuclidean_fromVec ψ‖ at hrun
  have hevol : ‖hamiltonianEvolution A (T : ℝ) - hamiltonianEvolution O (T : ℝ)‖ ≤
      abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4) :=
    target_operator_error n R hRn T s h J
  have hvw : ‖toEuclidean_fromVec (v - w)‖ ≤
      (abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4)) * ‖toEuclidean_fromVec ψ‖ := by
    have hm := l2_norm_mulVec_fromVec_le
      (hamiltonianEvolution A (T : ℝ) - hamiltonianEvolution O (T : ℝ)) ψ
    rw [Matrix.sub_mulVec] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hevol (norm_nonneg _))
  have hembed : ‖toEuclidean_fromVec
      (embedState n R hRn T s h J v - embedState n R hRn T s h J w)‖ ≤
      (abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4)) * ‖toEuclidean_fromVec ψ‖ := by
    change ‖toEuclidean_fromVec (FinitePauliEvolution.embedState p T (s + 1) v -
      FinitePauliEvolution.embedState p T (s + 1) w)‖ ≤ _
    rw [embed_difference_norm]
    exact hvw
  calc
    _ ≤ ‖toEuclidean_fromVec
          (evolutionMatrix n R hRn T s h J *ᵥ embedState n R hRn T s h J ψ -
            embedState n R hRn T s h J v)‖ +
        ‖toEuclidean_fromVec
          (embedState n R hRn T s h J v - embedState n R hRn T s h J w)‖ :=
      wrapped_triangle _ _ _
    _ ≤ (1 / (2 : ℝ) ^ (s + 1)) * ‖toEuclidean_fromVec ψ‖ +
        (abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4)) * ‖toEuclidean_fromVec ψ‖ :=
      add_le_add hrun hembed
    _ = (1 / (2 : ℝ) ^ (s + 1) + abs (T : ℝ) * (3 * (kappa T s : ℝ) / 4)) *
        ‖toEuclidean_fromVec ψ‖ := by ring
    _ ≤ (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec ψ‖ :=
      mul_le_mul_of_nonneg_right (scalar_budget T s) (norm_nonneg _)

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteInputEvolution
