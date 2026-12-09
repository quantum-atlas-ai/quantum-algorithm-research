import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceTraceNorm
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Stinespring / Kraus compilation of intermediate CP steps in fresh-device protocols

Between fresh-sign queries, a general adaptive protocol may apply any parameter-independent
quantum channel or instrument, represented by a complete Kraus family
`M_t : L → Matrix (CPFlagIndex (Fin d × R) L t) (CPFlagIndex (Fin d × R) L t) ℂ` with
`∑ l : L, (M_t l)ᴴ * M_t l = 1` (including the refined Kraus family of any typed
`Instrument`). Stacking `M_t` along `L` yields a rectangular Stinespring matrix
`krausDilationMatrix M_t` with Gram one, hence a Hilbert linear isometry
`krausDilationIso M_t` that records the Kraus branch outcome in `L` while preserving
both state normalization and the two-hypothesis inner product.

Composing this Stinespring dilation with the fresh-sign query matrix defines the
Kraus-interleaved step matrix `cpQueryMatrix` (for `Fin (3 + n)`) and `cpQueryMatrix2`
(for `Fin 2`), whose cross-Gram is `∑ l : L, (M_t l)ᴴ * G_t * M_t l` and whose action on
each `(l, s)` branch reproduces the exact chronological Kraus-and-query amplitude.
Consequently, every `T`-query fresh-device protocol with initial purification,
intermediate CP/Kraus interventions, common isometric controls, and terminal `Instrument`
readout obeys the exact variational distance upper bound
`sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)` in dimension `3 + n` and
`sqrt (1 - cos (phi - theta) ^ (2 * T))` in dimension `2`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCPCompilation

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceTraceNorm
open scoped BigOperators Kronecker InnerProductSpace

section KrausDilation

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- Stack a Kraus family `M : L → Matrix I I ℂ` into a rectangular Stinespring matrix
recording the Kraus branch index `l : L`. -/
def krausDilationMatrix (M : L → Matrix I I ℂ) : Matrix (L × I) I ℂ :=
  fun li j => M li.1 li.2 j

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
/-- On branch `(l, i)`, `krausDilationMatrix M *ᵥ v` equals the `i`-th coordinate of `M l *ᵥ v`. -/
theorem krausDilationMatrix_mulVec_apply (M : L → Matrix I I ℂ) (v : I → ℂ)
    (l : L) (i : I) :
    (krausDilationMatrix M *ᵥ v) (l, i) = (M l *ᵥ v) i := rfl

omit [DecidableEq I] [DecidableEq L] in
/-- Cross-Gram of two stacked Kraus families. -/
theorem krausDilationMatrix_cross (M₁ M₂ : L → Matrix I I ℂ) :
    (krausDilationMatrix M₁)ᴴ * krausDilationMatrix M₂ =
      ∑ l : L, (M₁ l)ᴴ * M₂ l := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    krausDilationMatrix, Fintype.sum_prod_type]

omit [DecidableEq L] in
/-- A complete Kraus family (`∑ l, (M l)ᴴ * M l = 1`) induces a rectangular matrix with Gram one. -/
theorem krausDilationMatrix_isometry (M : L → Matrix I I ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    (krausDilationMatrix M)ᴴ * krausDilationMatrix M = 1 := by
  rw [krausDilationMatrix_cross, hM]

/-- The Hilbert-space linear isometry induced by a complete Kraus family. -/
def krausDilationIso (M : L → Matrix I I ℂ) (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (L × I) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (krausDilationMatrix M) (krausDilationMatrix_isometry M hM)

omit [DecidableEq I] in
/-- Acting as identity on the Kraus label `L` and as `B` on `I` after `krausDilationMatrix M`
is the stacked Kraus family `fun l => B * M l`. -/
theorem kronecker_one_mul_krausDilationMatrix {J : Type}
    (B : Matrix J I ℂ) (M : L → Matrix I I ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ B) * krausDilationMatrix M =
      fun li j => (B * M li.1) li.2 j := by
  ext ⟨l, i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp [Matrix.kroneckerMap_apply, krausDilationMatrix, Matrix.mul_apply]
  · intro l' _ hl'
    apply Finset.sum_eq_zero
    intro k _
    simp [Matrix.kroneckerMap_apply, Ne.symm hl']
  · intro hl
    exact absurd (Finset.mem_univ l) hl

omit [DecidableEq I] in
theorem kronecker_one_mul_krausDilationMatrix_sq
    (B : Matrix I I ℂ) (M : L → Matrix I I ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ B) * krausDilationMatrix M =
      krausDilationMatrix (fun l => B * M l) :=
  kronecker_one_mul_krausDilationMatrix B M

omit [DecidableEq I] in
/-- Conjugating `(1_L ⊗ₖ B)` by `krausDilationMatrix M` gives the dual CP map
`∑ l : L, (M l)ᴴ * B * M l`. -/
theorem krausDilationMatrix_conj_kronecker_one
    (B : Matrix I I ℂ) (M : L → Matrix I I ℂ) :
    (krausDilationMatrix M)ᴴ * (((1 : Matrix L L ℂ) ⊗ₖ B) * krausDilationMatrix M) =
      ∑ l : L, (M l)ᴴ * B * M l := by
  rw [kronecker_one_mul_krausDilationMatrix_sq, krausDilationMatrix_cross]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_assoc]

end KrausDilation

section SingleStepFlagIndex

/-- Combined one-step matrix on `FlagIndex`: apply Kraus branch `M l` and then the fresh query
`queryMatrix R n K eta step`, retaining both the Kraus label `l : L` and the fresh sign `Bool`. -/
def stepCPQueryMatrix (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (FlagIndex (Fin (3 + n) × R) step)
      (FlagIndex (Fin (3 + n) × R) step) ℂ) :
    Matrix (L × FlagIndex (Fin (3 + n) × R) (step + 1))
      (FlagIndex (Fin (3 + n) × R) step) ℂ :=
  ((1 : Matrix L L ℂ) ⊗ₖ FreshDeviceArbitraryDimension.queryMatrix R n K eta step) *
    krausDilationMatrix M

/-- Exact cross-Gram of the one-step Kraus-plus-query matrix on `FlagIndex`:
`∑ l : L, (M l)ᴴ * liftMatrix R (gram n (cos (phi - theta))) step * M l`. -/
theorem stepCPQueryMatrix_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (step : ℕ)
    (M : L → Matrix (FlagIndex (Fin (3 + n) × R) step)
      (FlagIndex (Fin (3 + n) × R) step) ℂ) :
    (stepCPQueryMatrix R L n K theta step M)ᴴ * stepCPQueryMatrix R L n K phi step M =
      ∑ l : L, (M l)ᴴ *
        liftMatrix R (FreshDeviceArbitraryDimension.gram n (Real.cos (phi - theta))) step *
        M l := by
  unfold stepCPQueryMatrix
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc
      ((1 : Matrix L L ℂ) ⊗ₖ FreshDeviceArbitraryDimension.queryMatrix R n K theta step)ᴴ,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    FreshDeviceArbitraryDimension.queryMatrix_cross R n K hK theta phi step]
  exact krausDilationMatrix_conj_kronecker_one _ M

theorem stepCPQueryMatrix_isometry
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (step : ℕ)
    (M : L → Matrix (FlagIndex (Fin (3 + n) × R) step)
      (FlagIndex (Fin (3 + n) × R) step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    (stepCPQueryMatrix R L n K eta step M)ᴴ * stepCPQueryMatrix R L n K eta step M = 1 := by
  rw [stepCPQueryMatrix_cross R L n K hK, sub_self, Real.cos_zero,
    FreshDeviceArbitraryDimension.gram_one, liftMatrix_one]
  simp only [Matrix.mul_one]
  exact hM

end SingleStepFlagIndex

section IteratedCPIndex

/-- Index type for a `T`-step fresh-device run with intermediate Kraus outcome space `L`:
at each step, a Kraus index in `L` and a fresh sign in `Bool` (`⊕`) are retained. -/
def CPFlagIndex (I L : Type) : ℕ → Type
  | 0 => I
  | step + 1 => (L × CPFlagIndex I L step) ⊕ (L × CPFlagIndex I L step)

instance cpFlagIndexFintype (I L : Type) [Fintype I] [Fintype L] :
    (step : ℕ) → Fintype (CPFlagIndex I L step)
  | 0 => inferInstanceAs (Fintype I)
  | step + 1 =>
      letI := cpFlagIndexFintype I L step
      inferInstanceAs (Fintype ((L × CPFlagIndex I L step) ⊕ (L × CPFlagIndex I L step)))

instance cpFlagIndexDecidableEq (I L : Type) [DecidableEq I] [DecidableEq L] :
    (step : ℕ) → DecidableEq (CPFlagIndex I L step)
  | 0 => inferInstanceAs (DecidableEq I)
  | step + 1 =>
      letI := cpFlagIndexDecidableEq I L step
      inferInstanceAs (DecidableEq ((L × CPFlagIndex I L step) ⊕ (L × CPFlagIndex I L step)))

/-- Accumulated Kraus transcript over `step` steps. -/
def KrausHistory (L : Type) : ℕ → Type
  | 0 => PUnit.{1}
  | step + 1 => L × KrausHistory L step

instance krausHistoryFintype (L : Type) [Fintype L] :
    (step : ℕ) → Fintype (KrausHistory L step)
  | 0 => inferInstanceAs (Fintype PUnit.{1})
  | step + 1 =>
      letI := krausHistoryFintype L step
      inferInstanceAs (Fintype (L × KrausHistory L step))

instance krausHistoryDecidableEq (L : Type) [DecidableEq L] :
    (step : ℕ) → DecidableEq (KrausHistory L step)
  | 0 => inferInstanceAs (DecidableEq PUnit.{1})
  | step + 1 =>
      letI := krausHistoryDecidableEq L step
      inferInstanceAs (DecidableEq (L × KrausHistory L step))

/-- Canonical equivalence factoring an auxiliary reference `R'` out of `FlagIndex (I × R') step`. -/
def flagIndexProdEquiv (I R' : Type) :
    (step : ℕ) → FlagIndex (I × R') step ≃ FlagIndex I step × R'
  | 0 => Equiv.refl (I × R')
  | step + 1 =>
      (Equiv.sumCongr (flagIndexProdEquiv I R' step) (flagIndexProdEquiv I R' step)).trans
        (Equiv.sumProdDistrib (FlagIndex I step) (FlagIndex I step) R').symm

/-- Swap the outer left factor `L` with `A` in `L × (A × B) ≃ A × (L × B)`. -/
def prodLeftSwap (L A B : Type) : L × (A × B) ≃ A × (L × B) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence identifying `CPFlagIndex I L step` with `FlagIndex I step × KrausHistory L step`. -/
def cpFlagIndexEquiv (I L : Type) :
    (step : ℕ) → CPFlagIndex I L step ≃ FlagIndex I step × KrausHistory L step
  | 0 => (Equiv.prodPUnit I).symm
  | step + 1 =>
      (Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl L) (cpFlagIndexEquiv I L step)).trans
          (prodLeftSwap L (FlagIndex I step) (KrausHistory L step)))
        ((Equiv.prodCongr (Equiv.refl L) (cpFlagIndexEquiv I L step)).trans
          (prodLeftSwap L (FlagIndex I step) (KrausHistory L step)))).trans
        (Equiv.sumProdDistrib (FlagIndex I step) (FlagIndex I step)
          (KrausHistory L (step + 1))).symm

/-- Functorial equivalence on `FlagIndex` induced by a base equivalence `I ≃ J`. -/
def flagIndexCongr {I J : Type} (e : I ≃ J) : (step : ℕ) → FlagIndex I step ≃ FlagIndex J step
  | 0 => e
  | step + 1 => Equiv.sumCongr (flagIndexCongr e step) (flagIndexCongr e step)

/-- Canonical equivalence identifying the iterated Kraus-interleaved index space
`CPFlagIndex (Fin d × R) L step` with the standard fresh-device index space
`FlagIndex (Fin d × (R × KrausHistory L step)) step` whose reference register stores
the Kraus transcript `KrausHistory L step`. -/
def cpFlagIndexToReferenceEquiv (R L : Type) (d step : ℕ) :
    CPFlagIndex (Fin d × R) L step ≃
      FlagIndex (Fin d × (R × KrausHistory L step)) step :=
  (cpFlagIndexEquiv (Fin d × R) L step).trans
    ((flagIndexProdEquiv (Fin d × R) (KrausHistory L step) step).symm.trans
      (flagIndexCongr (Equiv.prodAssoc (Fin d) R (KrausHistory L step)) step))

/-- Repeat an operator across all retained Kraus-and-sign sectors at step `step`. -/
def cpRepeatMatrix {I : Type} (L : Type) [DecidableEq L] (A : Matrix I I ℂ) :
    (step : ℕ) → Matrix (CPFlagIndex I L step) (CPFlagIndex I L step) ℂ
  | 0 => A
  | step + 1 =>
      Matrix.fromBlocks
        ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
        ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step)

theorem cpRepeatMatrix_one {I : Type} [DecidableEq I] (L : Type) [DecidableEq L] (step : ℕ) :
    cpRepeatMatrix L (1 : Matrix I I ℂ) step = 1 := by
  induction step with
  | zero => rfl
  | succ step ih =>
      simp only [cpRepeatMatrix, ih, Matrix.one_kronecker_one]
      exact Matrix.fromBlocks_one

theorem cpRepeatMatrix_add {I : Type} (L : Type) [DecidableEq L]
    (A B : Matrix I I ℂ) (step : ℕ) :
    cpRepeatMatrix L (A + B) step = cpRepeatMatrix L A step + cpRepeatMatrix L B step := by
  induction step with
  | zero => rfl
  | succ step ih =>
      change Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A + B) step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A + B) step) =
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) +
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step)
      rw [ih, Matrix.kronecker_add, Matrix.fromBlocks_add]
      simp

theorem cpRepeatMatrix_smul {I : Type} (L : Type) [DecidableEq L]
    (z : ℂ) (A : Matrix I I ℂ) (step : ℕ) :
    cpRepeatMatrix L (z • A) step = z • cpRepeatMatrix L A step := by
  induction step with
  | zero => rfl
  | succ step ih =>
      change Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (z • A) step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (z • A) step) =
        z • Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step)
      rw [ih, Matrix.kronecker_smul, Matrix.fromBlocks_smul]
      simp

theorem cpRepeatMatrix_sub {I : Type} (L : Type) [DecidableEq L]
    (A B : Matrix I I ℂ) (step : ℕ) :
    cpRepeatMatrix L (A - B) step = cpRepeatMatrix L A step - cpRepeatMatrix L B step := by
  induction step with
  | zero => rfl
  | succ step ih =>
      change Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A - B) step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A - B) step) =
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) -
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step)
      rw [ih]
      ext i j
      cases i <;> cases j <;>
        simp [Matrix.fromBlocks, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

theorem cpRepeatMatrix_mul {I : Type} [Fintype I] (L : Type) [Fintype L] [DecidableEq L]
    (A B : Matrix I I ℂ) (step : ℕ) :
    cpRepeatMatrix L (A * B) step = cpRepeatMatrix L A step * cpRepeatMatrix L B step := by
  induction step with
  | zero => rfl
  | succ step ih =>
      change Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A * B) step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L (A * B) step) =
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) *
        Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L B step)
      rw [ih, Matrix.fromBlocks_multiply, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      simp

theorem cpRepeatMatrix_star {I : Type} (L : Type) [DecidableEq L]
    (A : Matrix I I ℂ) (step : ℕ) :
    cpRepeatMatrix L Aᴴ step = (cpRepeatMatrix L A step)ᴴ := by
  induction step with
  | zero => rfl
  | succ step ih =>
      change Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L Aᴴ step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L Aᴴ step) =
        (Matrix.fromBlocks ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step) 0 0
          ((1 : Matrix L L ℂ) ⊗ₖ cpRepeatMatrix L A step))ᴴ
      rw [ih, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero]

/-- Lift a data-space operator `A` on `Fin d` to `CPFlagIndex (Fin d × R) L step`, acting as
identity on the reference `R` and all accumulated Kraus/sign registers. -/
def cpLiftMatrix (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    Matrix (CPFlagIndex (Fin d × R) L step) (CPFlagIndex (Fin d × R) L step) ℂ :=
  cpRepeatMatrix L (A ⊗ₖ (1 : Matrix R R ℂ)) step

theorem cpLiftMatrix_one (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ} (step : ℕ) :
    cpLiftMatrix R L (1 : Matrix (Fin d) (Fin d) ℂ) step = 1 := by
  simp only [cpLiftMatrix, Matrix.one_kronecker_one, cpRepeatMatrix_one]

theorem cpLiftMatrix_add (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    cpLiftMatrix R L (A + B) step = cpLiftMatrix R L A step + cpLiftMatrix R L B step := by
  simp only [cpLiftMatrix, Matrix.add_kronecker, cpRepeatMatrix_add]

theorem cpLiftMatrix_smul (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ}
    (z : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    cpLiftMatrix R L (z • A) step = z • cpLiftMatrix R L A step := by
  simp only [cpLiftMatrix, Matrix.smul_kronecker, cpRepeatMatrix_smul]

theorem cpLiftMatrix_sub (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    cpLiftMatrix R L (A - B) step = cpLiftMatrix R L A step - cpLiftMatrix R L B step := by
  have hbase : (A - B) ⊗ₖ (1 : Matrix R R ℂ) =
      A ⊗ₖ (1 : Matrix R R ℂ) - B ⊗ₖ (1 : Matrix R R ℂ) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  simp only [cpLiftMatrix, hbase, cpRepeatMatrix_sub]

theorem cpLiftMatrix_mul (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    cpLiftMatrix R L (A * B) step = cpLiftMatrix R L A step * cpLiftMatrix R L B step := by
  unfold cpLiftMatrix
  rw [← cpRepeatMatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem cpLiftMatrix_star (R L : Type) [DecidableEq R] [DecidableEq L] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    cpLiftMatrix R L Aᴴ step = (cpLiftMatrix R L A step)ᴴ := by
  simp only [cpLiftMatrix, ← cpRepeatMatrix_star, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem cpLiftMatrix_cross (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    (cpLiftMatrix R L A step)ᴴ * cpLiftMatrix R L B step = cpLiftMatrix R L (Aᴴ * B) step := by
  rw [← cpLiftMatrix_star, ← cpLiftMatrix_mul]

theorem appendFlag_kronecker_cpLift_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) (step : ℕ) :
    (appendFlag
        ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L A step)
        ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L B step))ᴴ *
      appendFlag
        ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L C step)
        ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L D step) =
      (1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L ((flaggedPair A B)ᴴ * flaggedPair C D) step := by
  rw [appendFlag_cross, flaggedPair_cross]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, cpLiftMatrix_cross,
    cpLiftMatrix_smul, cpLiftMatrix_add, Matrix.kronecker_smul, Matrix.kronecker_add]

end IteratedCPIndex

section ArbitraryDimensionCPProtocol

/-- Hilbert state space at step `step` of a Kraus-interleaved fresh-device protocol. -/
abbrev CPSpace (R L : Type) [Fintype R] [Fintype L] (d step : ℕ) :=
  EuclideanSpace ℂ (CPFlagIndex (Fin d × R) L step)

/-- Fresh-sign query matrix on `L × CPFlagIndex (Fin (3 + n) × R) L step`, acting after
the step's Kraus index `l : L` has been dilated. -/
def cpRawQueryMatrix (R L : Type) [DecidableEq R] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (step : ℕ) :
    Matrix (CPFlagIndex (Fin (3 + n) × R) L (step + 1))
      (L × CPFlagIndex (Fin (3 + n) × R) L step) ℂ :=
  appendFlag
    ((1 : Matrix L L ℂ) ⊗ₖ
      cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta false) step)
    ((1 : Matrix L L ℂ) ⊗ₖ
      cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta true) step)

theorem cpRawQueryMatrix_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (step : ℕ) :
    (cpRawQueryMatrix R L n K theta step)ᴴ * cpRawQueryMatrix R L n K phi step =
      (1 : Matrix L L ℂ) ⊗ₖ
        cpLiftMatrix R L (FreshDeviceArbitraryDimension.gram n (Real.cos (phi - theta))) step := by
  unfold cpRawQueryMatrix
  calc
    _ = (1 : Matrix L L ℂ) ⊗ₖ
          cpLiftMatrix R L
            ((flaggedPair (FreshDeviceArbitraryDimension.rawBranch n K theta false)
                (FreshDeviceArbitraryDimension.rawBranch n K theta true))ᴴ *
              flaggedPair (FreshDeviceArbitraryDimension.rawBranch n K phi false)
                (FreshDeviceArbitraryDimension.rawBranch n K phi true)) step :=
      appendFlag_kronecker_cpLift_cross R L
        (FreshDeviceArbitraryDimension.rawBranch n K theta false)
        (FreshDeviceArbitraryDimension.rawBranch n K theta true)
        (FreshDeviceArbitraryDimension.rawBranch n K phi false)
        (FreshDeviceArbitraryDimension.rawBranch n K phi true) step
    _ = _ := by
      change (1 : Matrix L L ℂ) ⊗ₖ
        cpLiftMatrix R L
          ((FreshDeviceArbitraryDimension.rawCoherent n K theta)ᴴ *
            FreshDeviceArbitraryDimension.rawCoherent n K phi) step = _
      rw [FreshDeviceArbitraryDimension.rawCoherent_cross n K hK]

theorem cpRawQueryMatrix_isometry
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ) :
    (cpRawQueryMatrix R L n K eta step)ᴴ * cpRawQueryMatrix R L n K eta step = 1 := by
  rw [cpRawQueryMatrix_cross R L n K hK, sub_self, Real.cos_zero,
    FreshDeviceArbitraryDimension.gram_one, cpLiftMatrix_one, Matrix.one_kronecker_one]

/-- Combined Kraus-and-query step matrix on `CPFlagIndex (Fin (3 + n) × R) L step`:
apply Kraus family `M` (recording `l : L`) followed by the fresh-sign query (recording `s : Bool`). -/
def cpQueryMatrix (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ) :
    Matrix (CPFlagIndex (Fin (3 + n) × R) L (step + 1))
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ :=
  cpRawQueryMatrix R L n K eta step * krausDilationMatrix M

/-- Explicit branch decomposition of `cpQueryMatrix`: the two sign sectors are the stacked
Kraus branches `cpLiftMatrix R L (rawBranch n K eta s) step * M l`. -/
theorem cpQueryMatrix_eq_fromRows
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ) :
    cpQueryMatrix R L n K eta step M =
      flagWeight • Matrix.fromRows
        (krausDilationMatrix (fun l =>
          cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta false) step * M l))
        (krausDilationMatrix (fun l =>
          cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta true) step * M l)) := by
  change (flagWeight • Matrix.fromRows
      ((1 : Matrix L L ℂ) ⊗ₖ
        cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta false) step)
      ((1 : Matrix L L ℂ) ⊗ₖ
        cpLiftMatrix R L (FreshDeviceArbitraryDimension.rawBranch n K eta true) step)) *
    krausDilationMatrix M = _
  rw [Matrix.smul_mul, Matrix.fromRows_mul,
    kronecker_one_mul_krausDilationMatrix_sq, kronecker_one_mul_krausDilationMatrix_sq]

/-- Exact cross-Gram of `cpQueryMatrix`:
`∑ l : L, (M l)ᴴ * cpLiftMatrix R L (gram n (cos (phi - theta))) step * M l`. -/
theorem cpQueryMatrix_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ) :
    (cpQueryMatrix R L n K theta step M)ᴴ * cpQueryMatrix R L n K phi step M =
      ∑ l : L, (M l)ᴴ *
        cpLiftMatrix R L (FreshDeviceArbitraryDimension.gram n (Real.cos (phi - theta))) step *
        M l := by
  unfold cpQueryMatrix
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cpRawQueryMatrix R L n K theta step)ᴴ,
    cpRawQueryMatrix_cross R L n K hK theta phi step]
  exact krausDilationMatrix_conj_kronecker_one _ M

theorem cpQueryMatrix_isometry
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    (cpQueryMatrix R L n K eta step M)ᴴ * cpQueryMatrix R L n K eta step M = 1 := by
  rw [cpQueryMatrix_cross R L n K hK, sub_self, Real.cos_zero,
    FreshDeviceArbitraryDimension.gram_one, cpLiftMatrix_one]
  simp only [Matrix.mul_one]
  exact hM

def cpRawQueryIso (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ) :
    EuclideanSpace ℂ (L × CPFlagIndex (Fin (3 + n) × R) L step) →ₗᵢ[ℂ]
      CPSpace R L (3 + n) (step + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (cpRawQueryMatrix R L n K eta step)
    (cpRawQueryMatrix_isometry R L n K hK eta step)

def cpBandIso (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n step : ℕ) :
    EuclideanSpace ℂ (L × CPFlagIndex (Fin (3 + n) × R) L step) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (L × CPFlagIndex (Fin (3 + n) × R) L step) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry
    ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L (FreshDeviceArbitraryDimension.bandSign n) step)
    (by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, cpLiftMatrix_cross,
        FreshDeviceArbitraryDimension.bandSign_isometry, cpLiftMatrix_one,
        Matrix.one_kronecker_one])

def cpQueryIso (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) (step + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (cpQueryMatrix R L n K eta step M)
    (cpQueryMatrix_isometry R L n K hK eta step M hM)

theorem cpQueryIso_apply
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1)
    (x : CPSpace R L (3 + n) step) :
    cpQueryIso R L n K hK eta step M hM x =
      cpRawQueryIso R L n K hK eta step (krausDilationIso M hM x) := by
  apply WithLp.ofLp_injective 2
  change (cpRawQueryMatrix R L n K eta step * krausDilationMatrix M) *ᵥ x.ofLp =
    cpRawQueryMatrix R L n K eta step *ᵥ (krausDilationMatrix M *ᵥ x.ofLp)
  exact (Matrix.mulVec_mulVec _ _ _).symm

private theorem matrix_one_apply {I : Type} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ I) : (1 : Matrix I I ℂ).toEuclideanLin x = x := by
  change WithLp.toLp 2 ((1 : Matrix I I ℂ) *ᵥ x.ofLp) = x
  rw [Matrix.one_mulVec]

private theorem kronecker_one_sub {I L : Type} [DecidableEq L]
    (A B : Matrix I I ℂ) :
    (1 : Matrix L L ℂ) ⊗ₖ (A - B) =
      (1 : Matrix L L ℂ) ⊗ₖ A - (1 : Matrix L L ℂ) ⊗ₖ B := by
  ext ⟨l₁, i₁⟩ ⟨l₂, i₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

theorem cpRawQueryIso_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (step : ℕ)
    (u v : EuclideanSpace ℂ (L × CPFlagIndex (Fin (3 + n) × R) L step)) :
    inner ℂ (cpRawQueryIso R L n K hK theta step u)
        (cpRawQueryIso R L n K hK phi step v) =
      (((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ u v -
        (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) *
          inner ℂ u (cpBandIso R L n step v) := by
  change inner ℂ ((cpRawQueryMatrix R L n K theta step).toEuclideanLin u)
    ((cpRawQueryMatrix R L n K phi step).toEuclideanLin v) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, cpRawQueryMatrix_cross R L n K hK,
    FreshDeviceArbitraryDimension.gram_two_band,
    cpLiftMatrix_sub, cpLiftMatrix_smul, cpLiftMatrix_smul, cpLiftMatrix_one,
    kronecker_one_sub, Matrix.kronecker_smul, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]
  change inner ℂ u
      (((((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) • 1 -
        (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) •
          ((1 : Matrix L L ℂ) ⊗ₖ
            cpLiftMatrix R L (FreshDeviceArbitraryDimension.bandSign n) step)).toEuclideanLin v) =
    (((1 + Real.cos (phi - theta)) / 2 : ℝ) : ℂ) * inner ℂ u v -
      (((1 - Real.cos (phi - theta)) / 2 : ℝ) : ℂ) *
        inner ℂ u (((1 : Matrix L L ℂ) ⊗ₖ
          cpLiftMatrix R L (FreshDeviceArbitraryDimension.bandSign n) step).toEuclideanLin v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, matrix_one_apply]

/-- One-step overlap recurrence for a complete Kraus intervention followed by a fresh query. -/
theorem cpQueryIso_overlap_step
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1)
    (x y : CPSpace R L (3 + n) step) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    max 0 (((1 + Real.cos (phi - theta)) / 2) * ‖inner ℂ x y‖ -
        (1 - Real.cos (phi - theta)) / 2) ≤
      ‖inner ℂ (cpQueryIso R L n K hK theta step M hM x)
        (cpQueryIso R L n K hK phi step M hM y)‖ := by
  have hc1 : Real.cos (phi - theta) ≤ 1 := Real.cos_le_one _
  have hu : ‖krausDilationIso M hM x‖ = 1 := by
    rw [LinearIsometry.norm_map, hx]
  have hv : ‖krausDilationIso M hM y‖ = 1 := by
    rw [LinearIsometry.norm_map, hy]
  have h := cross_overlap_lower
    ((1 + Real.cos (phi - theta)) / 2) ((1 - Real.cos (phi - theta)) / 2)
    (by linarith) (by linarith)
    (cpRawQueryIso R L n K hK theta step)
    (cpRawQueryIso R L n K hK phi step)
    (cpBandIso R L n step)
    (cpRawQueryIso_cross R L n K hK theta phi step)
    (krausDilationIso M hM x) (krausDilationIso M hM y) hu hv
  rw [LinearIsometry.inner_map_map, ← cpQueryIso_apply, ← cpQueryIso_apply] at h
  exact h

/-- Full `T`-step Kraus-interleaved fresh-device run on `Fin (3 + n)`:
at each step `step`, apply common isometric control `control step`, then complete Kraus
family `M step`, then fresh-sign query `cpRawQueryMatrix`. -/
def cpRun (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (T : ℕ) : CPSpace R L (3 + n) T :=
  queryRun (fun step => cpQueryIso R L n K hK eta step (M step) (hM step))
    control initial T

theorem cpRun_norm
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (T : ℕ) :
    ‖cpRun R L n K hK eta M hM control initial T‖ = ‖initial‖ :=
  queryRun_norm _ control initial T

/-- Overlap lower bound for the `T`-step Kraus-interleaved fresh-device run on `Fin (3 + n)`. -/
theorem cpRun_overlap
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    overlapFloor (Real.cos (phi - theta)) T ≤
      ‖inner ℂ (cpRun R L n K hK theta M hM control initial T)
        (cpRun R L n K hK phi M hM control initial T)‖ := by
  apply overlapFloor_le_sequence (Real.cos (phi - theta)) hc0 (Real.cos_le_one _)
    (fun step => ‖inner ℂ (cpRun R L n K hK theta M hM control initial step)
      (cpRun R L n K hK phi M hM control initial step)‖)
  · simp only [cpRun, queryRun]
    rw [inner_self_eq_norm_sq_to_K]
    simp [hnorm]
  · intro step
    have h₀ : ‖control step (cpRun R L n K hK theta M hM control initial step)‖ = 1 := by
      rw [LinearIsometry.norm_map, cpRun_norm, hnorm]
    have h₁ : ‖control step (cpRun R L n K hK phi M hM control initial step)‖ = 1 := by
      rw [LinearIsometry.norm_map, cpRun_norm, hnorm]
    have h := cpQueryIso_overlap_step R L n K hK theta phi hc0 step (M step) (hM step)
      (control step (cpRun R L n K hK theta M hM control initial step))
      (control step (cpRun R L n K hK phi M hM control initial step)) h₀ h₁
    simpa only [cpRun, queryRun, LinearIsometry.inner_map_map] using h

/-- Rectangular Gram-one readout Born TV bound for any `T`-step Kraus-interleaved
fresh-device protocol on `Fin (3 + n)`. -/
theorem cp_protocol_fresh_device_isometric_born_tv
    (R L J : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J]
    (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (CPFlagIndex (Fin (3 + n) × R) L T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (cpRun R L n K hK theta M hM control initial T).ofLp) z -
        BornProb (A *ᵥ (cpRun R L n K hK phi M hM control initial T).ofLp) z| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let x := cpRun R L n K hK theta M hM control initial T
  let y := cpRun R L n K hK phi M hM control initial T
  have hx : ‖x‖ = 1 := by rw [cpRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [cpRun_norm, hnorm]
  have hb := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA x y hx hy
  have ho := cpRun_overlap R L n K hK theta phi hc0 M hM control initial hnorm T
  have hsq := (sq_le_sq₀ (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ x y))).mpr ho
  exact hb.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))

/-- General CP / mixed-state fresh-device upper bound in dimension `3 + n`:
any initial purification in `CPSpace R L (3 + n) 0`, intermediate complete Kraus
interventions `M`, common isometric controls `control`, and terminal `Instrument O D E`
has output total variation distance at most
`sqrt (1 - overlapFloor (cos (phi - theta)) T ^ 2)`. -/
theorem cp_protocol_fresh_device_tv_bound
    (R L O : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O]
    (n D E : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin (3 + n) × R) L step)
      (CPFlagIndex (Fin (3 + n) × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L (3 + n) step →ₗᵢ[ℂ] CPSpace R L (3 + n) step)
    (initial : CPSpace R L (3 + n) 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : CPFlagIndex (Fin (3 + n) × R) L T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (cpRun R L n K hK theta M hM control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (cpRun R L n K hK phi M hM control initial T).ofLp)) o| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  let x := cpRun R L n K hK theta M hM control initial T
  let y := cpRun R L n K hK phi M hM control initial T
  have hx : ‖x‖ = 1 := by rw [cpRun_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [cpRun_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have ho := cpRun_overlap R L n K hK theta phi hc0 M hM control initial hnorm T
  have hsq := (sq_le_sq₀ (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ x y))).mpr ho
  exact htv.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))

end ArbitraryDimensionCPProtocol

section QubitCPProtocol

/-- Fresh-sign qubit query matrix on `L × CPFlagIndex (Fin 2 × R) L step`. -/
def cpRawQueryMatrix2 (R L : Type) [DecidableEq R] [DecidableEq L]
    (eta : ℝ) (step : ℕ) :
    Matrix (CPFlagIndex (Fin 2 × R) L (step + 1))
      (L × CPFlagIndex (Fin 2 × R) L step) ℂ :=
  appendFlag
    ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L (rotation2 eta) step)
    ((1 : Matrix L L ℂ) ⊗ₖ cpLiftMatrix R L (rotation2 (-eta)) step)

theorem cpRawQueryMatrix2_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (theta phi : ℝ) (step : ℕ) :
    (cpRawQueryMatrix2 R L theta step)ᴴ * cpRawQueryMatrix2 R L phi step =
      (Real.cos (phi - theta) : ℂ) •
        (1 : Matrix (L × CPFlagIndex (Fin 2 × R) L step)
          (L × CPFlagIndex (Fin 2 × R) L step) ℂ) := by
  unfold cpRawQueryMatrix2
  calc
    _ = (1 : Matrix L L ℂ) ⊗ₖ
          cpLiftMatrix R L
            ((flaggedPair (rotation2 theta) (rotation2 (-theta)))ᴴ *
              flaggedPair (rotation2 phi) (rotation2 (-phi))) step :=
      appendFlag_kronecker_cpLift_cross R L
        (rotation2 theta) (rotation2 (-theta))
        (rotation2 phi) (rotation2 (-phi)) step
    _ = _ := by
      change (1 : Matrix L L ℂ) ⊗ₖ
        cpLiftMatrix R L ((coherent2 theta)ᴴ * coherent2 phi) step = _
      rw [coherent2_cross, cpLiftMatrix_smul, cpLiftMatrix_one,
        Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- Combined Kraus-and-query step matrix on `CPFlagIndex (Fin 2 × R) L step`. -/
def cpQueryMatrix2 (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ) :
    Matrix (CPFlagIndex (Fin 2 × R) L (step + 1))
      (CPFlagIndex (Fin 2 × R) L step) ℂ :=
  cpRawQueryMatrix2 R L eta step * krausDilationMatrix M

theorem cpQueryMatrix2_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (theta phi : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    (cpQueryMatrix2 R L theta step M)ᴴ * cpQueryMatrix2 R L phi step M =
      (Real.cos (phi - theta) : ℂ) •
        (1 : Matrix (CPFlagIndex (Fin 2 × R) L step)
          (CPFlagIndex (Fin 2 × R) L step) ℂ) := by
  unfold cpQueryMatrix2
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cpRawQueryMatrix2 R L theta step)ᴴ,
    cpRawQueryMatrix2_cross R L theta phi step,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    krausDilationMatrix_isometry M hM]

theorem cpQueryMatrix2_isometry
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    (cpQueryMatrix2 R L eta step M)ᴴ * cpQueryMatrix2 R L eta step M = 1 := by
  rw [cpQueryMatrix2_cross R L eta eta step M hM]
  simp

def cpQueryIso2 (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (eta : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1) :
    CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 (step + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (cpQueryMatrix2 R L eta step M)
    (cpQueryMatrix2_isometry R L eta step M hM)

theorem cpQueryIso2_cross
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (theta phi : ℝ) (step : ℕ)
    (M : L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∑ l : L, (M l)ᴴ * M l = 1)
    (x y : CPSpace R L 2 step) :
    inner ℂ (cpQueryIso2 R L theta step M hM x)
        (cpQueryIso2 R L phi step M hM y) =
      (Real.cos (phi - theta) : ℂ) * inner ℂ x y := by
  change inner ℂ ((cpQueryMatrix2 R L theta step M).toEuclideanLin x)
    ((cpQueryMatrix2 R L phi step M).toEuclideanLin y) = _
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrix_inner, cpQueryMatrix2_cross R L theta phi step M hM]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, matrix_one_apply]

/-- Full `T`-step Kraus-interleaved fresh-device run on `Fin 2`. -/
def cpRun2 (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (eta : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (initial : CPSpace R L 2 0) (T : ℕ) : CPSpace R L 2 T :=
  queryRun (fun step => cpQueryIso2 R L eta step (M step) (hM step))
    control initial T

theorem cpRun2_norm
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (eta : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (initial : CPSpace R L 2 0) (T : ℕ) :
    ‖cpRun2 R L eta M hM control initial T‖ = ‖initial‖ :=
  queryRun_norm _ control initial T

/-- Exact inner product `(cos (phi - theta)) ^ T` for any `T`-step Kraus-interleaved
qubit fresh-device run. -/
theorem cpRun2_inner
    (R L : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    (theta phi : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (initial : CPSpace R L 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    inner ℂ (cpRun2 R L theta M hM control initial T)
        (cpRun2 R L phi M hM control initial T) =
      (Real.cos (phi - theta) : ℂ) ^ T := by
  exact queryRun_inner_eq_scalar_pow (Real.cos (phi - theta))
    (fun step => cpQueryIso2 R L theta step (M step) (hM step))
    (fun step => cpQueryIso2 R L phi step (M step) (hM step))
    (fun step => cpQueryIso2_cross R L theta phi step (M step) (hM step))
    control initial hnorm T

/-- Rectangular Gram-one readout Born TV bound for any `T`-step Kraus-interleaved
qubit fresh-device protocol. -/
theorem cp_protocol_qubit_fresh_device_isometric_born_tv
    (R L J : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J]
    (theta phi : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (initial : CPSpace R L 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (CPFlagIndex (Fin 2 × R) L T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (cpRun2 R L theta M hM control initial T).ofLp) z -
        BornProb (A *ᵥ (cpRun2 R L phi M hM control initial T).ofLp) z| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let x := cpRun2 R L theta M hM control initial T
  let y := cpRun2 R L phi M hM control initial T
  have hx : ‖x‖ = 1 := by rw [cpRun2_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [cpRun2_norm, hnorm]
  have hb := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA x y hx hy
  have hinner : ‖inner ℂ x y‖ ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [x, y]
    rw [cpRun2_inner R L theta phi M hM control initial hnorm T,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm T 2,
      pow_mul, sq_abs, ← pow_mul]
  rwa [hinner] at hb

/-- General CP / mixed-state fresh-device upper bound in dimension `2`:
any initial purification in `CPSpace R L 2 0`, intermediate complete Kraus
interventions `M`, common isometric controls `control`, and terminal `Instrument O D E`
has output total variation distance at most `sqrt (1 - cos (phi - theta) ^ (2 * T))`. -/
theorem cp_protocol_qubit_fresh_device_tv_bound
    (R L O : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O]
    (D E : ℕ) (theta phi : ℝ)
    (M : ∀ step, L → Matrix (CPFlagIndex (Fin 2 × R) L step)
      (CPFlagIndex (Fin 2 × R) L step) ℂ)
    (hM : ∀ step, ∑ l : L, (M step l)ᴴ * M step l = 1)
    (control : ∀ step, CPSpace R L 2 step →ₗᵢ[ℂ] CPSpace R L 2 step)
    (initial : CPSpace R L 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (e : CPFlagIndex (Fin 2 × R) L T ≃ Fin D) (I : Instrument O D E) :
    (1 / 2 : ℝ) * ∑ o : O,
      |instrumentProb I (outerProduct (relabelState e
          (cpRun2 R L theta M hM control initial T).ofLp)) o -
        instrumentProb I (outerProduct (relabelState e
          (cpRun2 R L phi M hM control initial T).ofLp)) o| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let x := cpRun2 R L theta M hM control initial T
  let y := cpRun2 R L phi M hM control initial T
  have hx : ‖x‖ = 1 := by rw [cpRun2_norm, hnorm]
  have hy : ‖y‖ = 1 := by rw [cpRun2_norm, hnorm]
  have htv := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_euclidean_tv_le_sqrt_fidelity e I x y hx hy
  have hinner : ‖inner ℂ x y‖ ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    dsimp only [x, y]
    rw [cpRun2_inner R L theta phi M hM control initial hnorm T,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm T 2,
      pow_mul, sq_abs, ← pow_mul]
  rwa [hinner] at htv

end QubitCPProtocol

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCPCompilation
