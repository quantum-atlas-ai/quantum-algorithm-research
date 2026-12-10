import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitCoupling
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# One common three-row Gaussian and one complete fair-bit tape

The one-coordinate coupling is constructed from the actual decoder fibers,
then independently repeated for all `3*n` matrix coordinates. Its first
marginal is the existing `threeRowLaw`; its second is one uniform tape of
exactly `3*n*b` bits. Flattening preserves block order and has index
`t + b * (k + n * a)`. The empty-coordinate and zero-bit cases are included.

A finite union bound controls the probability that any bin label differs.
The scalar Gaussian-bin discrepancy is displayed explicitly; the analytic
table estimate and small-ball event are not supplied by this construction.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Qatlib

open QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitCoupling
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CommonGaussianBitCoupling

noncomputable section

private theorem pi_uniform_measure
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measure.pi (fun _ : I => (PMF.uniformOfFintype' A).toMeasure) =
      (PMF.uniformOfFintype' (I → A)).toMeasure := by
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype'_apply, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

private theorem uniform_measurePreserving_equiv
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (e : A ≃ B) :
    MeasurePreserving e (PMF.uniformOfFintype' A).toMeasure
      (PMF.uniformOfFintype' B).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _)]
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  rw [hpre]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype'_apply, Fintype.card_congr e]

/-- Row-major concatenation of all bits, without changing order inside a block. -/
def flattenBitsEquiv (n b : ℕ) :
    (Fin 3 → Fin n → Reg b) ≃ Reg (3 * n * b) :=
  ((Equiv.curry (Fin 3) (Fin n) (Reg b)).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Reg b)))).trans
    ((Equiv.curry (Fin (3 * n)) (Fin b) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

/-- The concrete flat index of row `a`, column `k`, and block bit `t`. -/
def flatIndex {n b : ℕ} (a : Fin 3) (k : Fin n) (t : Fin b) : Fin (3 * n * b) :=
  finProdFinEquiv (finProdFinEquiv (a, k), t)

theorem flatIndex_val {n b : ℕ} (a : Fin 3) (k : Fin n) (t : Fin b) :
    (flatIndex a k t).val = t.val + b * (k.val + n * a.val) := rfl

@[simp] theorem flattenBitsEquiv_apply_index (n b : ℕ)
    (s : Fin 3 → Fin n → Reg b) (a : Fin 3) (k : Fin n) (t : Fin b) :
    flattenBitsEquiv n b s (flatIndex a k t) = s a k t := by
  simp [flattenBitsEquiv, flatIndex, Equiv.curry, Equiv.arrowCongr]

/-- The actual common sample space contains one Gaussian/bit pair per coordinate. -/
abbrev SampleSpace (n b : ℕ) := Fin 3 → Fin n → (ℝ × Reg b)

def commonMeasure (n : ℕ) {b : ℕ} (κ : Measure (ℝ × Reg b)) :
    Measure (SampleSpace n b) :=
  Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => κ))

instance commonMeasure_probability (n : ℕ) {b : ℕ} (κ : Measure (ℝ × Reg b))
    [IsProbabilityMeasure κ] : IsProbabilityMeasure (commonMeasure n κ) := by
  unfold commonMeasure
  infer_instance

def gaussianMatrix {n b : ℕ} (ω : SampleSpace n b) : Fin 3 → EuclideanSpace ℝ (Fin n) :=
  fun a => WithLp.toLp 2 (fun k => (ω a k).1)

def fullSeed {n b : ℕ} (ω : SampleSpace n b) : Reg (3 * n * b) :=
  flattenBitsEquiv n b (fun a k => (ω a k).2)

@[simp] theorem fullSeed_block {n b : ℕ} (ω : SampleSpace n b) :
    (flattenBitsEquiv n b).symm (fullSeed ω) = fun a k => (ω a k).2 :=
  (flattenBitsEquiv n b).symm_apply_apply _

theorem gaussianMatrix_measurePreserving
    (n : ℕ) {b : ℕ} (κ : Measure (ℝ × Reg b)) [IsProbabilityMeasure κ]
    (hfst : MeasurePreserving Prod.fst κ (gaussianReal 0 1)) :
    MeasurePreserving (gaussianMatrix (n := n) (b := b)) (commonMeasure n κ)
      (threeRowLaw (Fin n)) := by
  have hrow := measurePreserving_pi (fun _ : Fin n => κ)
    (fun _ : Fin n => gaussianReal 0 1) (fun _ => hfst)
  have hLp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  exact measurePreserving_pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => κ))
    (fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin n))) (fun _ => hLp.comp hrow)

theorem fullSeed_measurePreserving
    (n : ℕ) {b : ℕ} (κ : Measure (ℝ × Reg b)) [IsProbabilityMeasure κ]
    (hsnd : MeasurePreserving Prod.snd κ (fairBitMeasure b)) :
    MeasurePreserving (fullSeed (n := n) (b := b)) (commonMeasure n κ)
      (fairBitMeasure (3 * n * b)) := by
  have hrow := measurePreserving_pi (fun _ : Fin n => κ)
    (fun _ : Fin n => fairBitMeasure b) (fun _ => hsnd)
  have harray := measurePreserving_pi
    (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => κ))
    (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => fairBitMeasure b)) (fun _ => hrow)
  have hblocks : Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => fairBitMeasure b)) =
      (PMF.uniformOfFintype' (Fin 3 → Fin n → Reg b)).toMeasure := by
    simp only [fairBitMeasure, pi_uniform_measure]
  rw [hblocks] at harray
  exact (uniform_measurePreserving_equiv (flattenBitsEquiv n b)).comp harray

variable {N : ℕ}

/-- Every coordinate bin agrees with the actual decoder of its own tape block. -/
def goodBins (n : ℕ) (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bin : ℝ → Option (Fin N)) :
    Set (SampleSpace n b) :=
  {ω | ∀ a k, bin (ω a k).1 = actualDecoder C b (ω a k).2}

theorem measurableSet_goodBins (n : ℕ) (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : ℝ → Option (Fin N)) (hbin : Measurable bin) :
    MeasurableSet (goodBins n C b bin) := by
  simp only [goodBins, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_eq_fun
    (hbin.comp (measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply a))))
    ((measurable_actualDecoder C b).comp
      (measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply a))))

/-- The good event refers to the blocks recovered from the same full output seed. -/
theorem goodBins_fullSeed {n b : ℕ} (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (bin : ℝ → Option (Fin N))
    (ω : SampleSpace n b) (hω : ω ∈ goodBins n C b bin) (a : Fin 3) (k : Fin n) :
    bin (gaussianMatrix ω a k) =
      actualDecoder C b ((flattenBitsEquiv n b).symm (fullSeed ω) a k) := by
  rw [fullSeed_block]
  exact hω a k

theorem commonMeasure_badBins_le
    (n : ℕ) (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bin : ℝ → Option (Fin N))
    (hbin : Measurable bin) (κ : Measure (ℝ × Reg b)) [IsProbabilityMeasure κ] :
    (commonMeasure n κ).real (goodBins n C b bin)ᶜ ≤
      (3 * n : ℝ) * κ.real {xb | bin xb.1 ≠ actualDecoder C b xb.2} := by
  let bad : Set (ℝ × Reg b) := {xb | bin xb.1 ≠ actualDecoder C b xb.2}
  have hbad : MeasurableSet bad :=
    (measurableSet_eq_fun (hbin.comp measurable_fst)
      ((measurable_actualDecoder C b).comp measurable_snd)).compl
  have hcoord (a : Fin 3) (k : Fin n) :
      (commonMeasure n κ).real {ω : SampleSpace n b | (ω a k) ∈ bad} = κ.real bad := by
    have heval := (measurePreserving_eval (fun _ : Fin n => κ) k).comp
      (measurePreserving_eval (fun _ : Fin 3 => Measure.pi (fun _ : Fin n => κ)) a)
    exact heval.measureReal_preimage hbad.nullMeasurableSet
  have hset : (goodBins n C b bin)ᶜ =
      ⋃ a : Fin 3, ⋃ k : Fin n, {ω : SampleSpace n b | (ω a k) ∈ bad} := by
    ext ω
    simp [goodBins, bad]
  rw [hset]
  calc
    _ ≤ ∑ a : Fin 3, (commonMeasure n κ).real
        (⋃ k : Fin n, {ω : SampleSpace n b | (ω a k) ∈ bad}) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ a : Fin 3, ∑ k : Fin n,
        (commonMeasure n κ).real {ω : SampleSpace n b | (ω a k) ∈ bad} :=
      Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _
    _ = _ := by
      simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Exact one-coordinate finite-label discrepancy, with its tail label shown. -/
def oneCoordinateMismatch (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) (bin : ℝ → Option (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ((gaussianReal 0 1).real (bin ⁻¹' {none}) +
    ∑ j : Fin N, |(gaussianReal 0 1).real (bin ⁻¹' {some j}) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)|)

/-- Constructed common coupling for the existing energy consumer. The Gaussian
and full fair-bit marginals are conclusions, not an assumed coupling record. -/
theorem exists_common_gaussian_bit_coupling
    (n : ℕ) (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ)
    (bin : ℝ → Option (Fin N)) (hbin : Measurable bin) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (goodBins n C b bin) ∧
      μ.real (goodBins n C b bin)ᶜ ≤ (3 * n : ℝ) * oneCoordinateMismatch C b bin := by
  obtain ⟨κ, hκ, hfst, hsnd, hmis⟩ := exists_gaussian_fair_bit_coupling C b bin hbin
  letI : IsProbabilityMeasure κ := hκ
  refine ⟨commonMeasure n κ, inferInstance, gaussianMatrix_measurePreserving n κ hfst,
    fullSeed_measurePreserving n κ hsnd, measurableSet_goodBins n C b bin hbin, ?_⟩
  calc
    _ ≤ (3 * n : ℝ) * κ.real {xb | bin xb.1 ≠ actualDecoder C b xb.2} :=
      commonMeasure_badBins_le n C b bin hbin κ
    _ = _ := by rw [hmis]; rfl

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CommonGaussianBitCoupling
