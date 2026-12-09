import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairState
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SpinorFrame
import Qatlib.Foundations.PureStateMath.BornBridge.PartialTraceCovariance
import Qatlib.Concepts.FiniteLocc.LOCCProgram.LocalUnitaryDiscard
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Draft: actual marginals of the framed partially entangled pair

The private imports are already checked inputs. This draft itself has not been
compiled. The only physical premises are the two unit Bloch-vector equations
and the unit norm of the relative phase. Marginal identities are conclusions.
No global graph-energy or numerical preparation-cost claim is made here.
-/

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

/-- The actual two-qubit ket obtained by the two constructed local frames. -/
def framedPairState (a b : Fin 3 → ℝ) (η : ℂ) : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2) :=
  ApplyGate (TensorGate (spinorFrame a) (spinorFrame b)) (canonicalPairState η)

/-- The constructed frames and the canonical Schmidt state supply
normalization, rather than requiring it as a separate premise. -/
theorem framedPairState_normalized (a b : Fin 3 → ℝ) (η : ℂ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) (hη : ‖η‖ = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (framedPairState a b η) :=
  canonicalPairState_normalized_local_unitaries η hη (spinorFrame a) (spinorFrame b)
    (spinorFrame_correct a ha).1 (spinorFrame_correct b hb).1

/-- Separate the retained and discarded frame actions before using the two
existing partial-trace transport theorems. Only the discarded frame must be
unitary for this algebraic identity. -/
private theorem partialTrace_pair_frames (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (η : ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hη : ‖η‖ = 1) :
    PartialTrace (outerProduct (ApplyGate (TensorGate U V) (canonicalPairState η))) =
      U * canonicalPairMarginal * U.conjTranspose := by
  have hsplit : TensorGate U V =
      TensorGate U (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        TensorGate (1 : Matrix (Fin 2) (Fin 2) ℂ) V := by
    symm
    rw [tensorGate_mul]
    simp
  rw [hsplit, applyGate_mul, partialTrace_outerProduct_apply_tensorLeft 2 2 U]
  rw [partialTrace_outerProduct_apply_tensorRight (canonicalPairState η) V hV,
    canonicalPairState_partialTrace η hη]

/-- Entrywise form of the Schmidt marginal decomposition after conjugation.
The identity holds even before assuming that `U` is unitary. -/
private theorem conjugated_canonicalPairMarginal (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U * canonicalPairMarginal * U.conjTranspose =
      (24 / 25 : ℂ) • outerProduct (fun i : Fin 2 => U i 0) +
        (1 / 50 : ℂ) • (U * U.conjTranspose) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, outerProduct_apply, smul_eq_mul, RCLike.star_def]
  norm_num [canonicalPairMarginal]
  ring

/-- A unit Bloch input rotates the actual Schmidt marginal to the required
length-24/25 Bloch marginal. -/
theorem spinorFrame_canonicalPairMarginal (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    spinorFrame a * canonicalPairMarginal * (spinorFrame a).conjTranspose =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k) := by
  have hframe := spinorFrame_correct a ha
  have hunitary : spinorFrame a * (spinorFrame a).conjTranspose = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hframe.1
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [conjugated_canonicalPairMarginal, hunitary, hframe.2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Discarding the second qubit of the actual framed state gives the desired
left marginal, for every unit-modulus relative phase. -/
theorem framedPairState_left_marginal (a b : Fin 3 → ℝ) (η : ℂ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) (hη : ‖η‖ = 1) :
    PartialTrace (outerProduct (framedPairState a b η)) =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k) := by
  unfold framedPairState
  rw [partialTrace_pair_frames (spinorFrame a) (spinorFrame b) η
    (spinorFrame_correct b hb).1 hη]
  exact spinorFrame_canonicalPairMarginal a ha

/-- Register swap exchanges the frames; the canonical Schmidt ket itself is
symmetric, including for a non-real relative phase. -/
theorem framedPairState_swap (a b : Fin 3 → ℝ) (η : ℂ) (p : Fin 2 × Fin 2) :
    framedPairState a b η (Prod.swap p) = framedPairState b a η p := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.prodComm (Fin 2) (Fin 2)
  have hcanonical : relabelState e (canonicalPairState η) = canonicalPairState η := by
    funext q
    change canonicalPairState η (Prod.swap q) = canonicalPairState η q
    exact canonicalPairState_swap η q
  have hgate : relabelGate e (TensorGate (spinorFrame a) (spinorFrame b)) =
      TensorGate (spinorFrame b) (spinorFrame a) :=
    relabelGate_prodComm (spinorFrame a) (spinorFrame b)
  have h := applyGate_relabelGate e (TensorGate (spinorFrame a) (spinorFrame b))
    (canonicalPairState η)
  rw [hgate, hcanonical] at h
  have hp := congrFun h p
  change framedPairState b a η p = framedPairState a b η (Prod.swap p) at hp
  exact hp.symm

/-- Discarding the first qubit, expressed by swapping the actual matrix
indices before `PartialTrace`, gives the corresponding right Bloch marginal. -/
theorem framedPairState_right_marginal (a b : Fin 3 → ℝ) (η : ℂ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) (hη : ‖η‖ = 1) :
    PartialTrace (fun p q : Fin 2 × Fin 2 =>
      outerProduct (framedPairState a b η) (Prod.swap p) (Prod.swap q)) =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        (((24 / 25 : ℝ) * b k : ℝ) : ℂ) • pauliMatrix k) := by
  have hswap : (fun p q : Fin 2 × Fin 2 =>
      outerProduct (framedPairState a b η) (Prod.swap p) (Prod.swap q)) =
        outerProduct (framedPairState b a η) := by
    ext p q
    simp only [outerProduct_apply, framedPairState_swap]
  rw [hswap]
  exact framedPairState_left_marginal b a η hb ha hη

/-- Combined physical consumer: normalization and both actual marginal
identities of the explicitly constructed two-qubit ket. -/
theorem framedPairState_normalized_and_marginals (a b : Fin 3 → ℝ) (η : ℂ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) (hη : ‖η‖ = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (framedPairState a b η) ∧
      PartialTrace (outerProduct (framedPairState a b η)) =
        (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
          (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k) ∧
      PartialTrace (fun p q : Fin 2 × Fin 2 =>
        outerProduct (framedPairState a b η) (Prod.swap p) (Prod.swap q)) =
        (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
          (((24 / 25 : ℝ) * b k : ℝ) : ℂ) • pauliMatrix k) :=
  ⟨framedPairState_normalized a b η ha hb hη,
    framedPairState_left_marginal a b η ha hb hη,
    framedPairState_right_marginal a b η ha hb hη⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive
