import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandFrame
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
set_option backward.isDefEq.respectTransparency false
/-! Primitive probability/ratio precision, including ratio magnitude, for the
actual finite fields. The final consumer uses no slot-weight accuracy input. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteWeights

theorem finiteValue_min (num den : ℕ) (hd : 0 < den) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue num den = min ((num : ℝ)/(den : ℝ)) 1 := by
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue
  rw [Nat.cast_min, ← min_div_div_right (le_of_lt hdR), div_self (ne_of_gt hdR)]

theorem clip_error (value target : ℝ) (ht : target ≤ 1) :
    |min value 1-target| ≤ |value-target| := by
  by_cases hv : value ≤ 1
  · rw [min_eq_left hv]
  · have hv' : 1 ≤ value := le_of_not_ge hv
    rw [min_eq_right hv', abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hv'))]
    linarith

theorem product_error (p r phat rhat C ep er : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hC : r ≤ C)
    (hep : 0 ≤ ep)
    (hpe : |phat-p| ≤ ep) (hre : |rhat-r| ≤ er) :
    |phat*rhat-p*r| ≤ C*ep+er+ep*er := by
  have habsP : |p| ≤ 1 := by rw [abs_of_nonneg hp]; exact hp1
  have habsR : |r| ≤ C := by rw [abs_of_nonneg hr]; exact hC
  calc
    _ = |(phat-p)*r+p*(rhat-r)+(phat-p)*(rhat-r)| := by congr 1; ring
    _ ≤ |(phat-p)*r+p*(rhat-r)|+|(phat-p)*(rhat-r)| := abs_add_le _ _
    _ ≤ (|(phat-p)*r|+|p*(rhat-r)|)+|(phat-p)*(rhat-r)| :=
      by linarith [abs_add_le ((phat-p)*r) (p*(rhat-r))]
    _ = |phat-p| * |r|+|p| * |rhat-r|+|phat-p| * |rhat-r| := by simp only [abs_mul]
    _ ≤ ep*C+1*er+ep*er := by
      exact add_le_add
        (add_le_add (mul_le_mul hpe habsR (abs_nonneg r) hep)
          (mul_le_mul habsP hre (abs_nonneg _) (by norm_num)))
        (mul_le_mul hpe hre (abs_nonneg _) hep)
    _ = _ := by ring
end QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteWeights

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

noncomputable def GrandNumericalFields.probabilityValue (D : GrandNumericalFields n κ)
    (r : Fin κ) : ℝ :=
  let p := D.probability r
  (min p.1 p.2 : ℕ)/(p.2 : ℝ)

noncomputable def GrandNumericalFields.ratioValue (D : GrandNumericalFields n κ)
    (x a : Fin n) : ℝ := (D.ratio x a).1/(D.ratio x a).2

theorem slotValue_none (D : GrandNumericalFields n κ) (a : Fin n) (i : Fin κ × Fin s)
    (hi : P.lookup a i.1 i.2 = none) :
    GrandNumericalFields.slotValue G P D a i = 0 := by
  simp [GrandNumericalFields.slotValue, GrandNumericalFields.weightPair, hi,
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue]

theorem slotValue_some (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (a : Fin n) (i : Fin κ × Fin s) (x : Fin n)
    (hi : P.lookup a i.1 i.2 = some x) :
    GrandNumericalFields.slotValue G P D a i =
      min (D.probabilityValue i.1*D.ratioValue x a) 1 := by
  by_cases hz : min (D.probability i.1).1 (D.probability i.1).2 = 0
  · simp [GrandNumericalFields.slotValue, GrandNumericalFields.weightPair, hi, hz,
      GrandNumericalFields.probabilityValue, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.finiteValue]
  · have he : GrandNumericalFields.weightPair G P D a i =
        (min (D.probability i.1).1 (D.probability i.1).2*(D.ratio x a).1,
          (D.probability i.1).2*(D.ratio x a).2) := by
      simp [GrandNumericalFields.weightPair, hi, hz]
    rw [GrandNumericalFields.slotValue, he]
    dsimp only
    rw [FiniteWeights.finiteValue_min _ _ (Nat.mul_pos (hp i.1) (hd x a))]
    congr 1
    dsimp [GrandNumericalFields.probabilityValue, GrandNumericalFields.ratioValue]
    push_cast
    ring

/-- Ordinary numerical-source access contracts imply the composed slot error.
Large ratio C and both primitive precisions are retained explicitly. -/
theorem slotValue_error_of_primitive (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (a : Fin n) (i : Fin κ × Fin s) :
    |GrandNumericalFields.slotValue G P D a i-originalSlotWeight G π P a i| ≤
      C*ep+er+ep*er := by
  cases hi : P.lookup a i.1 i.2 with
  | none =>
    rw [slotValue_none G P D a i hi]
    simp only [originalSlotWeight, hi, Option.elim_none, sub_zero, abs_zero]
    positivity
  | some x =>
    have hp1 : G.probability i.1 ≤ 1 := by
      rw [← G.normalized]
      exact Finset.single_le_sum (fun r _ => G.nonneg r) (Finset.mem_univ i.1)
    have ht1 : originalSlotWeight G π P a i ≤ 1 := by
      rw [← originalSlotWeight_sum G π P a]
      exact Finset.single_le_sum (fun j _ => originalSlotWeight_nonneg G π P a j)
        (Finset.mem_univ i)
    have ht : originalSlotWeight G π P a i =
        G.probability i.1*(π.prob x/π.prob a) := by
      simp [originalSlotWeight, hi, mul_div_assoc]
    rw [slotValue_some G P D hp hd a i x hi, ht]
    calc
      _ ≤ |D.probabilityValue i.1*D.ratioValue x a-
          G.probability i.1*(π.prob x/π.prob a)| :=
        FiniteWeights.clip_error _ _ (by rwa [ht] at ht1)
      _ ≤ _ := FiniteWeights.product_error _ _ _ _ C ep er
        (G.nonneg i.1) hp1 (div_nonneg (le_of_lt (π.positive x)) (le_of_lt (π.positive a)))
        (hC x a) hep (hpe i.1) (hre x a)
open scoped Matrix.Norms.L2Operator Kronecker

/-- End-to-end coefficient/reference consumer from ordinary numerical access
accuracy. Boolean DAG evaluation, physical rotations and cleanup remain separate. -/
theorem grand_primitive_raw_reference (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hs : 0 < scale)
    (hsmall : ((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1)
    (r : ℕ) (X : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) :
    let W := finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let V := originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)))*Matrix.traceNorm X := by
  exact grand_coefficient_raw_reference G π P D hp hd scale hs (C*ep+er+ep*er)
    (by positivity) (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre)
    hsmall r X
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
