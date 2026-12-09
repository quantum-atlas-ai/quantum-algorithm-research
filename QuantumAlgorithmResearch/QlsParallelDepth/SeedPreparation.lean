module

public import QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames
public import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Mathlib.Tactic.Ring

/-!

The uniform preparation acts on the slot, quadrature and tick registers
by one Hadamard per bit. The literal zero input columns use the same
register layout as the digital sparse router.
-/

@[expose] public section

open Matrix
open scoped Classical
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.GateVocabulary.GateVocab

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SeedPreparation

open SparsePointWalk PointRouting RoutedFrames

/-- Split a binary seed into slot, quadrature and tick bit fields. -/
def layout (slots ticks : ℕ) : Reg (slots + (2 + ticks)) ≃ Fin (2 ^ slots) × Fin 4 × Fin (2 ^ ticks) :=
  (regAppendEquiv slots (2 + ticks)).trans
    ((bitVecEquiv slots).prodCongr ((regAppendEquiv 2 ticks).trans
      ((bitVecEquiv 2).prodCongr (bitVecEquiv ticks))))

/-- The actual list of seed-register Hadamards. -/
def seedWord (slots ticks : ℕ) : List (LocalQFTGate (slots + (2 + ticks))) :=
  localHadamard (slots + (2 + ticks))

/-- Only the seed fields are acted on and each source address is preserved.
The unallocated key bank is a separate identity block. -/
noncomputable def seedMixer (aw slots ticks : ℕ) :
    Matrix (Workspace aw (2 ^ slots) (2 ^ ticks)) (Workspace aw (2 ^ slots) (2 ^ ticks)) ℂ :=
  fromBlocks
    (relabelGate ((Equiv.refl (BitVec aw)).prodCongr (layout slots ticks))
      (TensorGate (1 : Matrix (BitVec aw) (BitVec aw) ℂ) (localProgramMatrix (seedWord slots ticks))))
    0 0 1

/-- The signal occupies the source bank and initializes all seed bits to zero. -/
noncomputable def seedSignal (aw slots ticks : ℕ) :
    Matrix (Workspace aw (2 ^ slots) (2 ^ ticks)) (BitVec aw) ℂ :=
  Matrix.of fun w i => if w = .inl (i, layout slots ticks (ZeroStr _)) then 1 else 0

/-- Distinct signal addresses have disjoint literal input columns. -/
theorem seedSignal_gram (aw slots ticks : ℕ) :
    (seedSignal aw slots ticks)ᴴ * seedSignal aw slots ticks = 1 := by
  ext i j
  let s : Workspace aw (2 ^ slots) (2 ^ ticks) :=
    .inl (i, layout slots ticks (ZeroStr (slots + (2 + ticks))))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, seedSignal, Matrix.of_apply]
  rw [Fintype.sum_eq_single s]
  · simp [s, Matrix.one_apply]
  · intro z hz
    simp [show z ≠ .inl (i, layout slots ticks (ZeroStr _)) from hz]

/-- The plus-control preparation also preserves the signal inner product. -/
theorem plusSignal_gram (aw slots ticks : ℕ) :
    (plusSignal (seedSignal aw slots ticks))ᴴ * plusSignal (seedSignal aw slots ticks) = 1 := by
  let S := seedSignal aw slots ticks
  have h : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← mul_inv, hs]
    ring
  change (plusSignal S)ᴴ * plusSignal S = 1
  have hr : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [plusSignal, Matrix.conjTranspose_smul, hr, Complex.ofReal_inv, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, h, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, show Sᴴ * S = 1 from seedSignal_gram aw slots ticks,
    ← two_smul ℂ (1 : Matrix (BitVec aw) (BitVec aw) ℂ), smul_smul]
  norm_num

/-- The local Hadamard word has exactly one ordinary gate per seed bit,
with no point queries. -/
theorem seedWord_counts (slots ticks : ℕ) :
    GateCount (localProgramCircuit (seedWord slots ticks)) = slots + (2 + ticks) ∧
    QueryCount (localProgramCircuit (seedWord slots ticks)) = 0 :=
  (localHadamard_actual_implementation _).2.2.2

/-- The seed mixer extends unitary uniform preparation to the entire workspace. -/
theorem seedMixer_unitary (aw slots ticks : ℕ) :
    (seedMixer aw slots ticks)ᴴ * seedMixer aw slots ticks =
      Matrix.of (fun (i j : Workspace aw (2 ^ slots) (2 ^ ticks)) =>
        if i = j then (1 : ℂ) else 0) := by
  let H := relabelGate ((Equiv.refl (BitVec aw)).prodCongr (layout slots ticks))
      (TensorGate (1 : Matrix (BitVec aw) (BitVec aw) ℂ) (localProgramMatrix (seedWord slots ticks)))
  have hH : H ∈ Matrix.unitaryGroup _ ℂ := by
    unfold H seedWord
    rw [relabelGate_mem_unitaryGroup, localProgramMatrix_localHadamard]
    exact tensorGate_unitary (one_mem _) (hadamardN_unitary _)
  obtain hstar := (Matrix.mem_unitaryGroup_iff'.mp hH)
  rw [Matrix.star_eq_conjTranspose] at hstar
  have hprod : (seedMixer aw slots ticks)ᴴ * seedMixer aw slots ticks = fromBlocks (1 : Matrix
      (Source aw (2 ^ slots) (2 ^ ticks)) (Source aw (2 ^ slots) (2 ^ ticks)) ℂ) 0 0 1 := by
    change (@fromBlocks _ _ _ _ ℂ H 0 0 _)ᴴ * fromBlocks H 0 0 _ = _
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hstar, Matrix.conjTranspose_one]
  rw [hprod]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.fromBlocks]

/-- The real input columns contain every canonical seed at the same
normalized amplitude. -/
theorem seedMixer_signal (aw slots ticks : ℕ) :
    seedMixer aw slots ticks * seedSignal aw slots ticks =
      seedAmplitude (2 ^ slots) (2 ^ ticks) • sourceSeeds aw (2 ^ slots) (2 ^ ticks) := by
  ext e i
  let src : Workspace aw (2 ^ slots) (2 ^ ticks) :=
    .inl (i, layout slots ticks (ZeroStr (slots + (2 + ticks))))
  simp only [Matrix.mul_apply, seedSignal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single src]
  · simp only [src, ite_true, mul_one]
    rcases e with ⟨j, seed⟩ | key
    · change TensorGate (1 : Matrix (BitVec aw) (BitVec aw) ℂ)
          (localProgramMatrix (seedWord slots ticks)) (j, (layout slots ticks).symm seed)
          (i, (layout slots ticks).symm (layout slots ticks (ZeroStr _))) =
          seedAmplitude (2 ^ slots) (2 ^ ticks) * (if j = i then 1 else 0)
      rw [Equiv.symm_apply_apply, tensorGate_apply, seedWord, localProgramMatrix_localHadamard,
        hadamardN_apply_zero_right]
      have hPow : (2 : ℝ) ^ (slots + (2 + ticks)) = 4 * (2 : ℝ) ^ slots * (2 : ℝ) ^ ticks := by
        simp only [pow_add]
        norm_num
        ring
      have hAmp : ((Real.sqrt 2 : ℂ)⁻¹) ^ (slots + (2 + ticks)) =
          seedAmplitude (2 ^ slots) (2 ^ ticks) := by
        unfold seedAmplitude
        rw [inv_pow, ← Complex.ofReal_pow, sqrt_two_pow, hPow]
        push_cast
        rfl
      rw [hAmp]
      by_cases h : j = i <;> simp [Matrix.one_apply, h]
    · simp [seedMixer, sourceSeeds]
  · intro e he
    rw [ite_eq_right he, mul_zero]

/-- With the actual binary seed preparation, the normalized Hermitian
compression has no free preparation or overlap parameter. -/
theorem prepared_dilation_corner {aw slots ticks vw : ℕ}
    (D : Access aw (2 ^ slots) (2 ^ ticks) vw)
    (he : D.encode = id) (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hH : (decodedMatrix D)ᴴ = decodedMatrix D) :
    (plusSignal (seedSignal aw slots ticks))ᴴ *
        hermitianDilation (relativePrep D (seedMixer aw slots ticks)) *
        plusSignal (seedSignal aw slots ticks) =
      ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ • decodedMatrix D :=
  relativePrep_plus_corner D _ _ (seedMixer_signal aw slots ticks) he hcover hH

end QuantumAlgorithmResearch.QlsParallelDepth.SeedPreparation
