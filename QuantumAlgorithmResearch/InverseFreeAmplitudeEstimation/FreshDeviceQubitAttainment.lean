import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import Qatlib.Concepts.GramQueryCore.GramRealization.GramQueryRealization
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GramQueryCore.GramRealization

/-!
# Actual corrected qubit runs and a complete attaining binary readout

The query states are the public corrected qubit device with identity common
controls and one physical Euclidean unit anchor. A single known terminal gate
transports their actual two-column Gram to two explicit target vectors. All
flags remain present; the targets use two data coordinates in the all-false
flag sector. The gate depends only on the two known hypotheses and budget.

The final rectangular matrix retains a coordinate projection and its entire
complement. No desired Gram, output law, or probability is an input premise.
This is an explicit pure qubit attainer, without a general CP compiler or a
new resource model.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceAttainment FreshDeviceHelstrom
open scoped BigOperators InnerProductSpace

abbrev Index (T : ℕ) : Type := FlagIndex (Fin 2 × PUnit.{1}) T

def targetIndex : (T : ℕ) → Fin 2 → Index T
  | 0, j => (j, PUnit.unit)
  | T + 1, j => Sum.inl (targetIndex T j)

theorem targetIndex_injective (T : ℕ) : Function.Injective (targetIndex T) := by
  induction T with
  | zero => intro i j h; exact congrArg Prod.fst h
  | succ T ih => intro i j h; exact ih (Sum.inl.inj h)

theorem targetIndex_ne (T : ℕ) : targetIndex T 0 ≠ targetIndex T 1 := by
  intro h
  have h01 := targetIndex_injective T h
  norm_num at h01

def plane (T : ℕ) (p q : ℝ) : Index T → ℂ :=
  Pi.single (targetIndex T 0) (p : ℂ) + Pi.single (targetIndex T 1) (q : ℂ)

theorem plane_inner (T : ℕ) (p q u v : ℝ) :
    star (plane T p q) ⬝ᵥ plane T u v = ((p * u + q * v : ℝ) : ℂ) := by
  simp [plane, star_add, Pi.star_single, dotProduct_add,
    targetIndex_ne T, (targetIndex_ne T).symm]

theorem plane_self (T : ℕ) (p q : ℝ) :
    star (plane T p q) ⬝ᵥ plane T p q = ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  rw [plane_inner]
  congr 1
  ring

theorem plane_normSq (T : ℕ) (p q : ℝ) :
    ∑ i : Index T, ‖plane T p q i‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have h := plane_self T p q
  change Qatlib.Foundations.PureStateMath.Inner (plane T p q) (plane T p q) = _ at h
  rw [Qatlib.Foundations.PureStateMath.inner_self, ← Complex.ofReal_sum] at h
  exact_mod_cast h

def coeffPlus (r : ℝ) : ℝ := (amplitudeA r + amplitudeB r) / Real.sqrt 2
def coeffMinus (r : ℝ) : ℝ := (amplitudeA r - amplitudeB r) / Real.sqrt 2

theorem coefficient_data (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    coeffPlus r ^ 2 + coeffMinus r ^ 2 = 1 ∧
      2 * coeffPlus r * coeffMinus r = r ∧
      coeffPlus r ^ 2 = successProbability r ∧
      coeffMinus r ^ 2 = failureProbability r := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := amplitudes_normalized r hr0 hr1
  have ho := amplitudes_overlap r hr0 hr1
  have hc := amplitudes_cross r hr0 hr1
  have hp : coeffPlus r ^ 2 = (amplitudeA r + amplitudeB r) ^ 2 / 2 := by
    rw [coeffPlus, div_pow, hs]
  have hm : coeffMinus r ^ 2 = (amplitudeA r - amplitudeB r) ^ 2 / 2 := by
    rw [coeffMinus, div_pow, hs]
  have hcross : 2 * coeffPlus r * coeffMinus r = r := by
    change 2 * ((amplitudeA r + amplitudeB r) / Real.sqrt 2) *
      ((amplitudeA r - amplitudeB r) / Real.sqrt 2) = r
    rw [mul_assoc, div_mul_div_comm, ← pow_two, hs]
    nlinarith
  refine ⟨?_, hcross, ?_, ?_⟩
  · rw [hp, hm]
    nlinarith
  · rw [hp, successProbability]
    nlinarith
  · rw [hm, failureProbability]
    nlinarith

def anchor : Space PUnit.{1} 2 0 :=
  WithLp.toLp 2 (Pi.single ((0 : Fin 2), PUnit.unit) (1 : ℂ))

theorem anchor_norm : ‖anchor‖ = 1 := by
  have hs : ‖anchor‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 2 × PUnit.{1},
      ‖(Pi.single ((0 : Fin 2), PUnit.unit) (1 : ℂ) : Fin 2 × PUnit.{1} → ℂ) i‖ ^ 2) = 1
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply]
  nlinarith [norm_nonneg anchor]

def controls (n : ℕ) : Space PUnit.{1} 2 n →ₗᵢ[ℂ] Space PUnit.{1} 2 n := LinearIsometry.id

def run (eta : ℝ) (T : ℕ) : Space PUnit.{1} 2 T :=
  queryRun (queryIso2 PUnit.{1} eta) controls anchor T

theorem run_norm (eta : ℝ) (T : ℕ) : ‖run eta T‖ = 1 := by
  rw [run, queryRun_norm, anchor_norm]

private theorem coordinates_inner (T : ℕ) (x y : Space PUnit.{1} 2 T) :
    star x.ofLp ⬝ᵥ y.ofLp = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

theorem actual_run_pair_gram (theta phi : ℝ) (T : ℕ) :
    star (run theta T).ofLp ⬝ᵥ (run theta T).ofLp = 1 ∧
      star (run phi T).ofLp ⬝ᵥ (run phi T).ofLp = 1 ∧
      star (run theta T).ofLp ⬝ᵥ (run phi T).ofLp =
        (Real.cos (phi - theta) ^ T : ℂ) := by
  constructor
  · rw [coordinates_inner, inner_self_eq_norm_sq_to_K, run_norm]
    norm_num
  constructor
  · rw [coordinates_inner, inner_self_eq_norm_sq_to_K, run_norm]
    norm_num
  · rw [coordinates_inner]
    have h := actual_reference_run2_inner PUnit.{1} theta phi controls anchor anchor_norm T
    simpa only [run, Complex.ofReal_pow] using h

def leftTarget (r : ℝ) (T : ℕ) : Index T → ℂ := plane T (coeffPlus r) (coeffMinus r)
def rightTarget (r : ℝ) (T : ℕ) : Index T → ℂ := plane T (coeffMinus r) (coeffPlus r)

theorem target_pair_gram (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    star (leftTarget r T) ⬝ᵥ leftTarget r T = 1 ∧
      star (rightTarget r T) ⬝ᵥ rightTarget r T = 1 ∧
      star (leftTarget r T) ⬝ᵥ rightTarget r T = (r : ℂ) := by
  have hd := coefficient_data r hr0 hr1
  constructor
  · rw [leftTarget, plane_self]
    exact_mod_cast hd.1
  constructor
  · rw [rightTarget, plane_self]
    have hn : coeffMinus r ^ 2 + coeffPlus r ^ 2 = 1 := by linarith [hd.1]
    exact_mod_cast hn
  · rw [leftTarget, rightTarget, plane_inner]
    have hc : coeffPlus r * coeffMinus r + coeffMinus r * coeffPlus r = r := by
      nlinarith [hd.2.1]
    exact_mod_cast hc

private def columns {I : Type} (x y : I → ℂ) : Matrix I Bool ℂ :=
  fun i b => if b then y i else x i

private theorem columns_gram {I : Type} [Fintype I] (x y : I → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ)) :
    (columns x y)ᴴ * columns x y = (fun b b' : Bool => if b = b' then 1 else (r : ℂ)) := by
  ext b b'
  cases b <;> cases b'
  · exact hxx
  · exact hxy
  · change star y ⬝ᵥ x = (r : ℂ)
    rw [Matrix.star_dotProduct y x, hxy]
    simp
  · exact hyy

theorem terminal_transport_exists (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    ∃ U : Matrix (Index T) (Index T) ℂ, U ∈ Matrix.unitaryGroup (Index T) ℂ ∧
      U *ᵥ (run theta T).ofLp = leftTarget (Real.cos (phi - theta) ^ T) T ∧
      U *ᵥ (run phi T).ofLp = rightTarget (Real.cos (phi - theta) ^ T) T := by
  let r := Real.cos (phi - theta) ^ T
  have hs := actual_run_pair_gram theta phi T
  have hsxy : star (run theta T).ofLp ⬝ᵥ (run phi T).ofLp = (r : ℂ) := by
    simpa only [r, Complex.ofReal_pow] using hs.2.2
  have ht := target_pair_gram r (pow_nonneg hc0 T) (pow_le_one₀ hc0 (Real.cos_le_one _)) T
  have hg : (columns (run theta T).ofLp (run phi T).ofLp)ᴴ *
      columns (run theta T).ofLp (run phi T).ofLp =
      (columns (leftTarget r T) (rightTarget r T))ᴴ * columns (leftTarget r T) (rightTarget r T) := by
    rw [columns_gram _ _ r hs.1 hs.2.1 hsxy, columns_gram _ _ r ht.1 ht.2.1 ht.2.2]
  obtain ⟨U, hU, h⟩ := gram_equal_actual_unitary_transport (Index T) Bool
    (columns (run theta T).ofLp (run phi T).ofLp) (columns (leftTarget r T) (rightTarget r T)) hg
  refine ⟨U, hU, ?_, ?_⟩
  · have hcol := congrArg (fun M : Matrix (Index T) Bool ℂ => fun i => M i false) h
    exact hcol
  · have hcol := congrArg (fun M : Matrix (Index T) Bool ℂ => fun i => M i true) h
    exact hcol

def terminalUnitary (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Matrix (Index T) (Index T) ℂ := Classical.choose (terminal_transport_exists theta phi hc0 T)

theorem terminalUnitary_spec (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    terminalUnitary theta phi hc0 T ∈ Matrix.unitaryGroup (Index T) ℂ ∧
      terminalUnitary theta phi hc0 T *ᵥ (run theta T).ofLp = leftTarget (Real.cos (phi - theta) ^ T) T ∧
      terminalUnitary theta phi hc0 T *ᵥ (run phi T).ofLp = rightTarget (Real.cos (phi - theta) ^ T) T :=
  Classical.choose_spec (terminal_transport_exists theta phi hc0 T)

def plusProjector (T : ℕ) : Matrix (Index T) (Index T) ℂ :=
  Matrix.diagonal (fun i => if i = targetIndex T 0 then 1 else 0)

def minusProjector (T : ℕ) : Matrix (Index T) (Index T) ℂ := 1 - plusProjector T

theorem projector_pair (T : ℕ) :
    (plusProjector T)ᴴ * plusProjector T + (minusProjector T)ᴴ * minusProjector T = 1 := by
  have hp : (plusProjector T)ᴴ = plusProjector T := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = targetIndex T 0 <;>
        simp [plusProjector, Matrix.conjTranspose_apply, hi]
    · simp [plusProjector, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hpp : plusProjector T * plusProjector T = plusProjector T := by
    rw [plusProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hm : (minusProjector T)ᴴ = minusProjector T := by
    rw [minusProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : minusProjector T * minusProjector T = minusProjector T := by
    unfold minusProjector
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  rw [hp, hm, hpp, hmm, minusProjector, add_comm]
  exact sub_add_cancel 1 (plusProjector T)

theorem plusProjector_plane (T : ℕ) (p q : ℝ) :
    plusProjector T *ᵥ plane T p q = plane T p 0 := by
  ext i
  by_cases hi : i = targetIndex T 0
  · subst i
    simp [plusProjector, Matrix.mulVec_diagonal, plane, targetIndex_ne T]
  · simp [plusProjector, Matrix.mulVec_diagonal, plane, hi]

theorem minusProjector_plane (T : ℕ) (p q : ℝ) :
    minusProjector T *ᵥ plane T p q = plane T 0 q := by
  rw [minusProjector, Matrix.sub_mulVec, Matrix.one_mulVec, plusProjector_plane]
  ext i
  simp only [plane, Pi.sub_apply, Pi.add_apply, Complex.ofReal_zero, Pi.single_zero,
    Pi.zero_apply, add_zero, zero_add]
  ring

def binaryReadoutMatrix (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Matrix (Index T ⊕ Index T) (Index T) ℂ :=
  Matrix.fromRows (plusProjector T * terminalUnitary theta phi hc0 T)
    (minusProjector T * terminalUnitary theta phi hc0 T)

theorem binaryReadoutMatrix_gram (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (binaryReadoutMatrix theta phi hc0 T)ᴴ * binaryReadoutMatrix theta phi hc0 T = 1 := by
  have hU : (terminalUnitary theta phi hc0 T)ᴴ * terminalUnitary theta phi hc0 T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (terminalUnitary_spec theta phi hc0 T).1.1
  unfold binaryReadoutMatrix
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  calc
    _ = (terminalUnitary theta phi hc0 T)ᴴ *
        ((plusProjector T)ᴴ * plusProjector T + (minusProjector T)ᴴ * minusProjector T) *
        terminalUnitary theta phi hc0 T := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [projector_pair, Matrix.mul_one, hU]

def binaryBornMass (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (b : Bool) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : Index T, ‖(binaryReadoutMatrix theta phi hc0 T *ᵥ (run eta T).ofLp)
    (if b then Sum.inl i else Sum.inr i)‖ ^ 2

theorem actual_qubit_fullcurve (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let r := Real.cos (phi - theta) ^ T
    binaryBornMass theta phi hc0 true theta T = successProbability r ∧
      binaryBornMass theta phi hc0 true phi T = failureProbability r ∧
      binaryBornMass theta phi hc0 false theta T = failureProbability r ∧
      binaryBornMass theta phi hc0 false phi T = successProbability r := by
  let r := Real.cos (phi - theta) ^ T
  have hd := coefficient_data r (pow_nonneg hc0 T) (pow_le_one₀ hc0 (Real.cos_le_one _))
  have hU := terminalUnitary_spec theta phi hc0 T
  simp only [binaryBornMass, binaryReadoutMatrix, Matrix.fromRows_mulVec,
    ← Matrix.mulVec_mulVec, hU.2.1, hU.2.2, Bool.false_eq_true, ↓reduceIte,
    Sum.elim_inl, Sum.elim_inr, leftTarget, rightTarget,
    plusProjector_plane, minusProjector_plane, plane_normSq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, zero_add]
  exact ⟨hd.2.2.1, hd.2.2.2, hd.2.2.2, hd.2.2.1⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment
