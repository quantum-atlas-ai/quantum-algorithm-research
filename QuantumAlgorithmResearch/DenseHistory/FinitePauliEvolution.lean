import QuantumAlgorithmResearch.DenseHistory.FinitePauliCornerHermitian
import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceInline
import QuantumAlgorithmResearch.DenseHistory.TaylorRationalEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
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

/-!
Automatic finite evolution of the Hamiltonian induced by the actual Pauli
source. The PortSource bank/data body has exactly the fresh-F0 corner proved
in CornerHermitian. Its positive actual rational packet scale normalizes the
actual Hermitian Htilde, with no caller corner/source/norm success premise.

The native rational-time schedule chooses a genuine positive cutoff. Its
first port is constructed from that theorem, and every old forward/backward
source call is expanded by the actual SourceInline finite word. The final
whole-workspace error is for exp(-i*T*Htilde), preserving the exact outer
Taylor initialFrame and appended clean scratch embedding.

This is not an original-H bias, amplitude-estimation or fixed-alphabet
compiler theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliEvolution

open Matrix
open TaylorFiniteInstructions TaylorPrefixMasses
open PauliDyadicWeights
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev sourceAux {n : ℕ} (p : Packet n) := FinitePauliPortSource.sourceAux p

def seed {n : ℕ} (p : Packet n) : Reg (sourceAux p) := ZeroStr (sourceAux p)

/-- F0 is the same actual fresh auxiliary fiber after the bank/data reader. -/
theorem frame0_body_coordinates {n : ℕ} (p : Packet n)
    (z : Reg (FinitePauliSourceWord.wireCount (FinitePauliSourceWord.labelWidth p) n)) (d : Reg n) :
    FinitePauliCornerHermitian.frame0 (FinitePauliSourceWord.labelWidth p) n z d=
      encodingFiber (seed p) (regAppendEquiv (sourceAux p) n z) d :=
  FinitePauliCornerHermitian.frame0_coordinate _ _ z d

private theorem frame0_corner (q n : ℕ)
    (M : Matrix (Reg (FinitePauliSourceWord.wireCount q n))
      (Reg (FinitePauliSourceWord.wireCount q n)) ℂ) (d e : Reg n) :
    compress (FinitePauliCornerHermitian.frame0 q n) M (FinitePauliCornerHermitian.frame0 q n) d e=
      M (FinitePauliCornerHermitian.freshPoint q n d) (FinitePauliCornerHermitian.freshPoint q n e) := by
  unfold compress
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,FinitePauliCornerHermitian.frame0,
    Matrix.of_apply,Qatlib.Foundations.PureStateMath.Ket,apply_ite,star_one,star_zero]
  have hs : ∀ y,
      (∑ z,(if z=FinitePauliCornerHermitian.freshPoint q n d then (1:ℂ) else 0)*M z y)=
        M (FinitePauliCornerHermitian.freshPoint q n d) y :=
    fun y => sum_fiber_mul_left _ (fun z => M z y)
  simp only [hs]
  simpa only [mul_ite] using sum_fiber_mul_right
    (FinitePauliCornerHermitian.freshPoint q n e)
    (fun y => M (FinitePauliCornerHermitian.freshPoint q n d) y)

/-- Keep the matrix opaque throughout the coordinate calculation. In
particular this proof never unfolds an actual source word to its gate list. -/
private theorem fresh_fiber_corner (q n : ℕ)
    (M : Matrix (Reg (FinitePauliSourceWord.wireCount q n))
      (Reg (FinitePauliSourceWord.wireCount q n)) ℂ) :
    compress (encodingFiber (ZeroStr (FinitePauliSourceWord.auxWidth q)))
      (relabelGate (regAppendEquiv (FinitePauliSourceWord.auxWidth q) n) M)
      (encodingFiber (ZeroStr (FinitePauliSourceWord.auxWidth q)))=
      compress (FinitePauliCornerHermitian.frame0 q n) M (FinitePauliCornerHermitian.frame0 q n) := by
  ext d e
  rw [compress_encodingFiber_eq]
  have hp (i : Reg n) : (regAppendEquiv (FinitePauliSourceWord.auxWidth q) n).symm
      (ZeroStr (FinitePauliSourceWord.auxWidth q),i)=FinitePauliCornerHermitian.freshPoint q n i := by
    apply (regAppendEquiv (FinitePauliSourceWord.auxWidth q) n).injective
    rw [Equiv.apply_symm_apply,FinitePauliCornerHermitian.freshPoint_append]
  change M ((regAppendEquiv (FinitePauliSourceWord.auxWidth q) n).symm
      (ZeroStr (FinitePauliSourceWord.auxWidth q),d))
    ((regAppendEquiv (FinitePauliSourceWord.auxWidth q) n).symm
      (ZeroStr (FinitePauliSourceWord.auxWidth q),e))=_
  rw [hp d,hp e]
  exact (frame0_corner q n M d e).symm

/-- Exact actual body corner, before any division by the normalization. -/
theorem body_corner {n : ℕ} (p : Packet n) (kH : ℕ) :
    compress (encodingFiber (seed p)) (FinitePauliPortSource.body p kH) (encodingFiber (seed p))=
      FinitePauliCornerHermitian.actualCorner p kH := by
  simpa only [FinitePauliPortSource.body,FinitePauliPortSource.sourceAux,sourceAux,seed,
    FinitePauliCornerHermitian.actualCorner,FinitePauliCornerHermitian.ordinaryMatrix] using
    fresh_fiber_corner (FinitePauliSourceWord.labelWidth p) n
      (FinitePauliCornerHermitian.ordinaryMatrix p kH)

/-- The normalized exact corner is derived from the actual induced Htilde.
The positive scale is finite data computed from the actual packet. -/
theorem body_corner_normalized {n : ℕ} (p : Packet n) (kH : ℕ) (ha : 0 < scale p) :
    compress (encodingFiber (seed p)) (FinitePauliPortSource.body p kH) (encodingFiber (seed p))=
      (((scale p:ℝ):ℂ))⁻¹ • FinitePauliCornerHermitian.tildeHamiltonian p kH := by
  rw [body_corner,FinitePauliCornerHermitian.tildeHamiltonian]
  have har : (0:ℝ)<(scale p:ℝ) := (Rat.cast_pos (K := ℝ)).2 ha
  have hac : (((scale p:ℝ):ℂ))≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt har)
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hac,one_mul]

/-- The actual automatic cutoff is positive, even at zero time/precision.
This uses its true factorial guarantee, not an invented Fin 0 port. -/
theorem truncation_pos (t : ℕ) : 0 < TaylorFinitePrecision.truncation t := by
  have hf := TaylorFinitePrecision.truncation_factorial t
  have hp : 1<(2:ℕ)^(2*t+7) := Nat.one_lt_pow (by omega) (by decide)
  by_contra h
  have hz : TaylorFinitePrecision.truncation t=0 := by omega
  have hf' : (2:ℕ)^(2*t+7)≤1 := by
    simpa only [hz,Nat.zero_add,Nat.factorial_one] using hf
  omega

def repetitions {n : ℕ} (p : Packet n) (T : ℚ) : ℕ := TaylorRationalEvolution.repetitions (scale p) T

def precision {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) : ℕ :=
  TaylorRationalEvolution.precision (scale p) T s

def truncation {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) : ℕ :=
  TaylorRationalEvolution.truncation (scale p) T s

def table {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) : List ℕ :=
  TaylorRationalEvolution.table (scale p) T s

def outerWidth {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) : ℕ := width (table p T s)

abbrev Extended {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) :=
  FinitePauliSourceInline.Extended p (outerWidth p T s) (truncation p T s)

def firstPort {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) : Fin (truncation p T s) :=
  ⟨0,truncation_pos (precision p T s)⟩

/-- Actual known old-port matrix, not a caller-supplied source oracle. -/
noncomputable def oldSourceMatrix {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    Matrix (TaylorStageAction.Physical (outerWidth p T s) (truncation p T s) (sourceAux p) n)
      (TaylorStageAction.Physical (outerWidth p T s) (truncation p T s) (sourceAux p) n) ℂ :=
  TaylorSourceSubstitution.sourceMatrix
    (FinitePauliPortSource.instructions p kH (outerWidth p T s) (truncation p T s) (firstPort p T s))

theorem first_source_contract {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    ∀ hK : 0 < truncation p T s, oldSourceMatrix p kH T s=
      TaylorRoutedStage.portOracle (outerWidth p T s) (truncation p T s) (sourceAux p) n
        ⟨0,hK⟩ (FinitePauliPortSource.body p kH) :=
  FinitePauliSourceInline.first_source_contract p kH (outerWidth p T s) (truncation p T s)
    (truncation_pos (precision p T s))

/-- Fully finite actual expanded word. It reads only the packet and natural/
rational precision-time data; every source direction is expanded and paid. -/
def instructions {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    List (TaylorQueryInstructions.Instruction
      (TaylorFrameReflection.extendedWidth (outerWidth p T s) (truncation p T s) (sourceAux p) n)) :=
  FinitePauliSourceInline.evolutionInstructions p kH (scale p) (scale p) T s (repetitions p T)
    (seed p) (firstPort p T s)

theorem instructions_legal {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    TaylorQueryInstructions.Legal (instructions p kH T s) :=
  FinitePauliSourceInline.evolutionInstructions_legal _ _ _ _ _ _ _ _ _

theorem instructions_resources {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions p kH T s))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions p kH T s))=
        adjointGateCount (TaylorQueryInstructions.compile
          (TaylorRationalEvolution.instructions (scale p) T s (sourceAux p) n (seed p)))+
          (3*repetitions p T*truncation p T s)*(FinitePauliSourceWord.controlled p kH).length :=
  FinitePauliSourceInline.evolutionInstructions_resources _ _ _ _ _ _ _ _ _

noncomputable def evolutionMatrix {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    Matrix (Extended p T s) (Extended p T s) ℂ :=
  evaluate (1 : Matrix (Extended p T s) (Extended p T s) ℂ)
    (TaylorQueryInstructions.compile (instructions p kH T s))

/-- Same physical initial bank/data frame and newly appended OAA scratch. -/
noncomputable def embedState {n : ℕ} (p : Packet n) (T : ℚ) (s : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Qatlib.Foundations.PureStateMath.QState (Extended p T s) :=
  TaylorCoherentOAA.scratchFrame (outerWidth p T s) (truncation p T s) (sourceAux p) n *ᵥ
    (TaylorReferenceLCU.initialFrame (table p T s) (truncation p T s) (sourceAux p) n (seed p) *ᵥ ψ)

/-- Actual substitution matrix bridge with the same actual old source word. -/
theorem evolutionMatrix_evaluate {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ) :
    evolutionMatrix p kH T s=
      evaluate (TaylorCoherentOAA.source (outerWidth p T s) (truncation p T s) (sourceAux p) n
        (oldSourceMatrix p kH T s))
        (TaylorQueryInstructions.compile
          (TaylorRationalEvolution.instructions (scale p) T s (sourceAux p) n (seed p))) := by
  unfold evolutionMatrix instructions
  erw [FinitePauliSourceInline.evolutionInstructions_evaluate]
  erw [first_source_contract p kH T s (truncation_pos (precision p T s))]
  simp only [outerWidth,table,truncation,sourceAux,
    FinitePauliSourceInline.sourceAux,firstPort,TaylorRationalEvolution.table,
    TaylorRationalEvolution.truncation,TaylorRationalEvolution.precision,
    TaylorRationalEvolution.instructions]

set_option maxHeartbeats 800000 in
/-- The same fully expanded finite word evolves the actual induced Hermitian
Htilde to the original total rational time, with full coherent output error.
No source matrix, corner identity, Hamiltonian norm bound or circuit success
law is an input. Only positivity of the actual computed rational scale remains. -/
theorem actual_hamiltonian_consumer {n : ℕ} (p : Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ha : 0 < scale p) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evolutionMatrix p kH T s *ᵥ embedState p T s ψ-
        embedState p T s (hamiltonianEvolution (FinitePauliCornerHermitian.tildeHamiltonian p kH) (T:ℝ) *ᵥ ψ))‖≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ := by
  have h := TaylorRationalEvolution.actual_hamiltonian_consumer (scale p) T s (sourceAux p) n ha
    (FinitePauliCornerHermitian.tildeHamiltonian p kH)
    (FinitePauliCornerHermitian.tildeHamiltonian_hermitian p kH)
    (FinitePauliCornerHermitian.tildeHamiltonian_norm_le_scale p kH)
    (FinitePauliPortSource.body p kH) (FinitePauliPortSource.body_unitary p kH)
    (oldSourceMatrix p kH T s) (first_source_contract p kH T s) (seed p)
    (body_corner_normalized p kH ha) ψ
  rw [evolutionMatrix_evaluate]
  exact h

end QuantumAlgorithmResearch.DenseHistory.FinitePauliEvolution
