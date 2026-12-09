import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandPrecision
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
set_option backward.isDefEq.respectTransparency false
/-! Strict original-source finite Nat mass and retained-frame consumers.
These do not assert Boolean execution or the physical cleanup theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPFiniteGrand
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-
      originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1) :
    let W := finiteGrandFrame G P D scale
    let V := originalGrandFrame G π P
    let error := Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)))
    W.conjTranspose*W = 1 ∧ V.conjTranspose*V = 1 ∧ ‖W-V‖ ≤ error ∧
      ∀ r : ℕ, ‖(W-V) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ error :=
  grand_coefficient_frame_endpoint G π P D hp hd scale hs alpha halpha ha hsmall

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-
      originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1)
    (r : ℕ) (X : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) :
    let W := finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let V := originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)))*Matrix.traceNorm X :=
  grand_coefficient_raw_reference G π P D hp hd scale hs alpha halpha ha hsmall r X

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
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
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)))*Matrix.traceNorm X :=
  grand_primitive_raw_reference G π P D hp hd C ep er hC0 hep her hC hpe hre scale hs hsmall r X

private def beta (x : Fin 2) : ℕ := if x.val = 0 then 2 else 1
private noncomputable def resetSource : CouplingSource (Fin 2) where
  kernel := fun a _ => (beta a : ℝ)/3
  coupling := fun a b _ _ => if a=b then (beta a : ℝ)/3 else 0
  nonneg := by intros; split_ifs <;> positivity
  stochastic := by intro x; norm_num [Fin.sum_univ_succ, beta]
  marginal_left := by intro a x y; simp
  marginal_right := by intro b x y; simp
  absorbing := by intros; rfl
  symmetric := by intro a b x y; by_cases h : a=b <;> simp [h, eq_comm]
private noncomputable def resetLaw : StationaryLaw resetSource where
  prob := fun a => (beta a : ℝ)/3
  positive := by intro a; fin_cases a <;> norm_num [beta]
  normalized := by norm_num [Fin.sum_univ_succ, beta]
  stationary := by intro a; norm_num [resetSource, Fin.sum_univ_succ, beta]; ring
private noncomputable def resetGrand : GrandRepresentation resetSource 2 where
  probability := fun r => (beta r : ℝ)/3
  nonneg := by intro r; positivity
  normalized := by norm_num [Fin.sum_univ_succ, beta]
  image := fun r _ => r
  coupling_eq := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> norm_num [resetSource, Fin.sum_univ_succ, beta]
private noncomputable def resetSlots : GrandSlots resetGrand 2 where
  lookup := fun a r j => if a=r then some j else none
  sound := by
    intro a r j x h
    change r = a
    by_cases ha : a = r
    · exact ha.symm
    · simp [ha] at h
  complete := by
    intro r x
    refine ⟨x, by simp [resetGrand], ?_⟩
    intro j hj
    simpa [resetGrand] using hj
private def resetFields : GrandNumericalFields 2 2 where
  probability := fun r => (beta r,3)
  ratio := fun x a => (beta x,beta a)

example : GrandNumericalFields.slotCount resetGrand resetSlots resetFields 8 0 (0,0) = 5 ∧
    GrandNumericalFields.slotCount resetGrand resetSlots resetFields 8 0 (0,1) = 2 ∧
    GrandNumericalFields.slotCount resetGrand resetSlots resetFields 8 0 (1,0) = 0 ∧
    GrandNumericalFields.slotCount resetGrand resetSlots resetFields 8 1 (1,0) = 5 := by
  decide

/-- Quantized normalization is 5/7, not the exact source's 2/3. -/
example : GrandNumericalFields.normalizedSlot resetGrand resetSlots resetFields 8 0 (0,0) = 5/7 ∧
    originalSlotWeight resetGrand resetLaw resetSlots 0 (0,0) = 2/3 ∧
    GrandNumericalFields.normalizedSlot resetGrand resetSlots resetFields 8 0 (0,0) ≠
      originalSlotWeight resetGrand resetLaw resetSlots 0 (0,0) := by
  norm_num [GrandNumericalFields.normalizedSlot, GrandNumericalFields.slotCount,
    GrandNumericalFields.weightPair, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count, resetSlots, resetFields,
    resetGrand, resetLaw, originalSlotWeight, beta, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- A too-coarse actual count can have total mass zero; no unconditional isometry. -/
example : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.rounded 1 1 2 = 0 ∧
    (∑ _i : Fin 2, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.rounded 1 1 2) = 0 := by
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.rounded, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count 8 9999 1 = 8 := by decide

example (scale num den : ℕ) (hd : 0 < den) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count scale num den ≤ scale := Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count_le scale num den hd

/-- The actual biased quantized coefficients nevertheless form an isometry. -/
example : (finiteGrandFrame resetGrand resetSlots resetFields 8).conjTranspose*
    finiteGrandFrame resetGrand resetSlots resetFields 8 = 1 := by
  have hp (r : Fin 2) : 0 < (resetFields.probability r).2 := by norm_num [resetFields]
  have hd (x a : Fin 2) : 0 < (resetFields.ratio x a).2 := by
    fin_cases a <;> norm_num [resetFields, beta]
  have hC (x a : Fin 2) : resetLaw.prob x/resetLaw.prob a ≤ 2 := by
    fin_cases x <;> fin_cases a <;> norm_num [resetLaw, beta]
  have hpe (r : Fin 2) : |resetFields.probabilityValue r-resetGrand.probability r| ≤ 0 := by
    fin_cases r <;> norm_num [GrandNumericalFields.probabilityValue, resetFields, resetGrand, beta]
  have hre (x a : Fin 2) : |resetFields.ratioValue x a-resetLaw.prob x/resetLaw.prob a| ≤ 0 := by
    fin_cases x <;> fin_cases a <;> norm_num [GrandNumericalFields.ratioValue, resetFields, resetLaw, beta]
  have ha := slotValue_error_of_primitive resetGrand resetLaw resetSlots resetFields hp hd
    2 0 0 (by norm_num) (by norm_num) (by norm_num) hC hpe hre
  have hc := grand_coefficient_frame_endpoint resetGrand resetLaw resetSlots resetFields
    hp hd 8 (by norm_num) 0 (by norm_num) (by simpa using ha) (by norm_num)
  exact hc.1
end Tests.CouplingCPFiniteGrand
