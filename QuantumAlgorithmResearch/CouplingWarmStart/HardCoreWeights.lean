import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRaw
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Actual hard-core product weights and local heat-bath ratios

Frozen auxiliary contract `SW-HC-WEIGHTS`: the weight is the product of the
literal occupation factors of an n-bit configuration. Removing the selected
vertex is a product over `Finset.univ.erase v`, not a probability-table oracle.
The update factorization and its heat-bath ratio are proved from these products.
No stationarity, state-space enumeration, partition-function value, or Kraus
ratio is supplied as a field. A subsequent graph-state consumer can normalize
these weights by its own actual sum over legal configurations.
-/

namespace QuantumAlgorithmResearch.CouplingWarmStart

open scoped BigOperators
set_option autoImplicit false

variable {n : ℕ}

/-- The literal unnormalized hard-core occupation weight on n bits. -/
noncomputable def hcRawWeight (lam : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i = true then lam else 1

/-- The context product ignores the selected vertex's bit. -/
noncomputable def hcOffVertexWeight (lam : ℝ) (v : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ Finset.univ.erase v, if x i = true then lam else 1

/-- Positive fugacity makes every raw weight strictly positive. -/
theorem hcRawWeight_pos (lam : ℝ) (hlam : 0 < lam) (x : Fin n → Bool) :
    0 < hcRawWeight lam x := by
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact hlam
  · exact zero_lt_one

/-- Context products are positive even when the erased product is empty. -/
theorem hcOffVertexWeight_pos (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (x : Fin n → Bool) : 0 < hcOffVertexWeight lam v x := by
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact hlam
  · exact zero_lt_one

/-- The erased product does not depend on the local bit. -/
theorem hcOffVertexWeight_update (lam : ℝ) (v : Fin n) (x : Fin n → Bool)
    (a : Bool) :
    hcOffVertexWeight lam v (Function.update x v a) = hcOffVertexWeight lam v x := by
  unfold hcOffVertexWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
  simp [Function.update, hiv]

/-- Changing one bit factors the actual n-site product into context and bit. -/
theorem hcRawWeight_update (lam : ℝ) (v : Fin n) (x : Fin n → Bool) (a : Bool) :
    hcRawWeight lam (Function.update x v a) =
      hcOffVertexWeight lam v x * (if a = true then lam else 1) := by
  unfold hcRawWeight
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i => if Function.update x v a i = true then lam else 1) (Finset.mem_univ v)]
  simpa [hcOffVertexWeight, Function.update] using congrArg
    (fun z : ℝ => z * (if a = true then lam else 1))
    (hcOffVertexWeight_update lam v x a)

/-- Literal Bernoulli probability determined by the positive fugacity. -/
noncomputable def hcFugacityProbability (lam : ℝ) : ℝ := lam / (1 + lam)

theorem hcFugacityProbability_pos (lam : ℝ) (hlam : 0 < lam) :
    0 < hcFugacityProbability lam := by
  apply div_pos hlam
  linarith

theorem hcFugacityProbability_lt_one (lam : ℝ) (hlam : 0 < lam) :
    hcFugacityProbability lam < 1 := by
  have hden : 0 < 1 + lam := by linarith
  apply (div_lt_one hden).2
  linarith

theorem hcFugacityProbability_one_sub (lam : ℝ) (hlam : 0 < lam) :
    1 - hcFugacityProbability lam = 1 / (1 + lam) := by
  have hden : 1 + lam ≠ 0 := ne_of_gt (by linarith : 0 < 1 + lam)
  unfold hcFugacityProbability
  field_simp
  ring

/-- Boolean heat-bath probabilities: false has mass `1-p`, true has mass `p`. -/
noncomputable def hcHeatBathBitProbability (lam : ℝ) (a : Bool) : ℝ :=
  if a = true then hcFugacityProbability lam else 1 - hcFugacityProbability lam

/-- The heat-bath denominator is derived from the actual fugacity. -/
theorem hcHeatBathBitProbability_eq_div (lam : ℝ) (hlam : 0 < lam) (a : Bool) :
    hcHeatBathBitProbability lam a = (if a = true then lam else 1) / (1 + lam) := by
  cases a
  · change 1 - hcFugacityProbability lam = 1 / (1 + lam)
    exact hcFugacityProbability_one_sub lam hlam
  · rfl

theorem hcHeatBathBitProbability_pos (lam : ℝ) (hlam : 0 < lam) (a : Bool) :
    0 < hcHeatBathBitProbability lam a := by
  rw [hcHeatBathBitProbability_eq_div lam hlam]
  apply div_pos
  · cases a <;> simp [hlam]
  · linarith

theorem hcHeatBathBitProbability_sum (lam : ℝ) :
    hcHeatBathBitProbability lam false + hcHeatBathBitProbability lam true = 1 := by
  simp [hcHeatBathBitProbability]

/-- Both local raw weights sum to the context product times `1+lam`. -/
theorem hcRawWeight_update_sum (lam : ℝ) (v : Fin n) (x : Fin n → Bool) :
    hcRawWeight lam (Function.update x v false) +
      hcRawWeight lam (Function.update x v true) = hcOffVertexWeight lam v x * (1 + lam) := by
  rw [hcRawWeight_update, hcRawWeight_update]
  simp
  ring

/-- Local source weights have exactly the heat-bath factorization. -/
theorem hcRawWeight_update_heatBath (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (x : Fin n → Bool) (a : Bool) :
    hcRawWeight lam (Function.update x v a) =
      (hcOffVertexWeight lam v x * (1 + lam)) * hcHeatBathBitProbability lam a := by
  rw [hcRawWeight_update, hcHeatBathBitProbability_eq_div lam hlam]
  have hden : 1 + lam ≠ 0 := ne_of_gt (by linarith : 0 < 1 + lam)
  field_simp

/-- The selected bit's ratio is independent of all other occupation factors. -/
theorem hcRawWeight_update_ratio (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (x : Fin n → Bool) (a b : Bool) :
    hcRawWeight lam (Function.update x v a) / hcRawWeight lam (Function.update x v b) =
      hcHeatBathBitProbability lam a / hcHeatBathBitProbability lam b := by
  rw [hcRawWeight_update, hcRawWeight_update,
    mul_div_mul_left _ _ (ne_of_gt (hcOffVertexWeight_pos lam hlam v x)),
    hcHeatBathBitProbability_eq_div lam hlam,
    hcHeatBathBitProbability_eq_div lam hlam]
  exact (div_div_div_cancel_right₀ (ne_of_gt (by linarith : 0 < 1 + lam)) _ _).symm

/-- A common normalization cancels from the actual source probability ratio. -/
theorem hcRawWeight_normalized_update_ratio (lam Z : ℝ) (hlam : 0 < lam) (hZ : 0 < Z)
    (v : Fin n) (x : Fin n → Bool) (a b : Bool) :
    (hcRawWeight lam (Function.update x v a) / Z) /
      (hcRawWeight lam (Function.update x v b) / Z) =
        hcHeatBathBitProbability lam a / hcHeatBathBitProbability lam b := by
  rw [div_div_div_cancel_right₀ (ne_of_gt hZ)]
  exact hcRawWeight_update_ratio lam hlam v x a b

/-- The free-context weight for the local source interface can be normalized
without enumerating a stationary probability table. -/
theorem hcRawWeight_normalized_update_heatBath (lam Z : ℝ) (hlam : 0 < lam)
    (v : Fin n) (x : Fin n → Bool) (a : Bool) :
    hcRawWeight lam (Function.update x v a) / Z =
      ((hcOffVertexWeight lam v x * (1 + lam)) / Z) * hcHeatBathBitProbability lam a := by
  rw [hcRawWeight_update_heatBath lam hlam]
  simp only [div_eq_mul_inv]
  ring

/-- Factorization for the actual graph update, including blocked contexts. -/
theorem hcRawWeight_hcRawUpdate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) (v : Fin n) (b : Bool) (x : Fin n → Bool) :
    hcRawWeight lam (hcRawUpdate G v b x) =
      hcOffVertexWeight lam v x * (if (b && hcFreeBit G v x) = true then lam else 1) := by
  exact hcRawWeight_update lam v x (b && hcFreeBit G v x)

/-- Free neighborhoods give the original Bernoulli bit factor, not an assumed
local probability-ratio field. -/
theorem hcRawWeight_hcRawUpdate_of_free (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) (v : Fin n) (b : Bool) (x : Fin n → Bool) (hfree : hcFree G v x) :
    hcRawWeight lam (hcRawUpdate G v b x) =
      hcOffVertexWeight lam v x * (if b = true then lam else 1) := by
  rw [hcRawWeight_hcRawUpdate]
  simp [hcFreeBit, hfree]

private theorem hcWeights_free_update_iff (G : SimpleGraph (Fin n))
    (v : Fin n) (x : Fin n → Bool) (a : Bool) :
    hcFree G v (Function.update x v a) ↔ hcFree G v x := by
  constructor
  · intro h u hadj
    have huv : u ≠ v := hadj.ne.symm
    simpa [Function.update, huv] using h u hadj
  · intro h u hadj
    have huv : u ≠ v := hadj.ne.symm
    simpa [Function.update, huv] using h u hadj

/-- The same free graph update resets either old local bit to the chosen coin;
the resulting actual weight has the same context factor. -/
theorem hcRawWeight_hcRawUpdate_updated_of_free (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (lam : ℝ) (v : Fin n) (x : Fin n → Bool) (a b : Bool)
    (hfree : hcFree G v x) :
    hcRawWeight lam (hcRawUpdate G v b (Function.update x v a)) =
      hcOffVertexWeight lam v x * (if b = true then lam else 1) := by
  rw [hcRawWeight_hcRawUpdate_of_free G lam v b (Function.update x v a)
    ((hcWeights_free_update_iff G v x a).2 hfree), hcOffVertexWeight_update]

end QuantumAlgorithmResearch.CouplingWarmStart
