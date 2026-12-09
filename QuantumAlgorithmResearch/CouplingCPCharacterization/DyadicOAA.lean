import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicReflection
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicWorkFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CoherentSim.ResetDiscard

/-! # The same actual three-call OAA word, with full clean-frame transport

The cubic is applied to the induced unitary on all selector and spectator
states, not directly to a compressed target matrix. Counts and quantitative
all-failure approximation are subsequent obligations.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

theorem minusCode_matrix {N : ℕ} (target : Fin N) :
    finiteCodeWordMatrix N (minusCode target) = -(1 : Matrix (Reg N) (Reg N) ℂ) := by
  ext y x
  have h := congrFun (minusCode_action target x) y
  simpa only [ApplyGate, mulVec_ket_apply, Pi.smul_apply, smul_eq_mul,
    neg_one_mul, Qatlib.Foundations.PureStateMath.Ket, Matrix.neg_apply, Matrix.one_apply] using h

theorem reflectionCode_preserves_work {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length) :
    PreservesWork flag ws (finiteCodeWordMatrix N (reflectionCode label flag ws)) := by
  intro x y hx hy
  have hne : y ≠ x := fun he => hy (he.symm ▸ hx)
  have h := congrFun (reflectionCode_action label hinj flag ws hd hw x hx) y
  simpa only [ApplyGate, mulVec_ket_apply, Pi.smul_apply, smul_eq_mul,
    Qatlib.Foundations.PureStateMath.Ket, if_neg hne, mul_zero] using h

/-- Actual reflection equals 1-2P only after restricting to the proved clean
comparison-work frame. Arbitrary selector and all spectators remain. -/
theorem reflectionCode_workMatrix {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length) :
    workMatrix flag ws (finiteCodeWordMatrix N (reflectionCode label flag ws)) =
      1 - 2 * workZeroProjector label flag ws := by
  ext y x
  have h := congrFun (reflectionCode_action label hinj flag ws hd hw x.val x.property) y.val
  change finiteCodeWordMatrix N (reflectionCode label flag ws) y.val x.val = _
  simp only [ApplyGate, mulVec_ket_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  by_cases hxy : y = x
  · subst y
    by_cases hv : labelValue label x.val = 0 <;>
      simp [hv, Qatlib.Foundations.PureStateMath.Ket, Matrix.sub_apply, two_mul, workZeroProjector]
  · have hval : y.val ≠ x.val := fun he => hxy (Subtype.ext he)
    simp [Qatlib.Foundations.PureStateMath.Ket, hval, Matrix.sub_apply, two_mul, workZeroProjector,
      hxy]

def oaaCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) : List FiniteGateCode :=
  blockCode label flag target ws e₀ e₁ e₂ ++ reflectionCode label flag ws ++
    inverseBlockCode label flag target ws e₀ e₁ e₂ ++ reflectionCode label flag ws ++
      blockCode label flag target ws e₀ e₁ e₂ ++ minusCode target

/-- Global physical matrix identity with the ACTUAL reflection word. It does
not replace that reflection by an abstract projector on dirty work. -/
theorem oaaCode_matrix {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    let B := finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)
    let R := finiteCodeWordMatrix N (reflectionCode label flag ws)
    finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) =
      -(B * (R * (Bᴴ * (R * B)))) := by
  simp only [oaaCode, finiteWordMatrix_append, inverseBlockCode_matrix label flag target ws hd hw,
    minusCode_matrix, neg_one_mul]

/-- Actual native inverse, actual zero tests and the actual ten-letter global
minus give the Frozen OAA operation on the invariant work frame. -/
theorem oaaCode_workMatrix {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) =
      ObliviousAmplitudeAmplification (workZeroProjector label flag ws)
        (workMatrix flag ws (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))) := by
  let B := finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)
  let R := finiteCodeWordMatrix N (reflectionCode label flag ws)
  have hB : PreservesWork flag ws B :=
    blockCode_preserves_frame label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  have hBu : B ∈ Matrix.unitaryGroup (Reg N) ℂ :=
    (finite_code_word_determinant_invariant N _
      (blockCode_legal label flag target ws hd hw e₀ e₁ e₂)).1
  have hBi := preservesWork_star flag ws B hBu hB
  have hR : PreservesWork flag ws R :=
    reflectionCode_preserves_work label hinj flag ws hd.of_cons hw
  have hRB := preservesWork_mul flag ws R B hR hB
  have hBiRB := preservesWork_mul flag ws Bᴴ (R * B) hBi hRB
  have hRBiRB := preservesWork_mul flag ws R (Bᴴ * (R * B)) hR hBiRB
  have hm := oaaCode_matrix label flag target ws hd hw e₀ e₁ e₂
  change finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) =
    -(B * (R * (Bᴴ * (R * B)))) at hm
  rw [hm, workMatrix_neg, workMatrix_mul flag ws B _ hRBiRB,
    workMatrix_mul flag ws R _ hBiRB, workMatrix_mul flag ws Bᴴ _ hRB,
    workMatrix_mul flag ws R B hB, workMatrix_star]
  have hr := reflectionCode_workMatrix label hinj flag ws hd.of_cons hw
  change workMatrix flag ws R = _ at hr
  rw [hr]
  simp only [ObliviousAmplitudeAmplification, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  rfl

/-- Full zero-selector corner entries, including different spectator data.
Only the target may change; off-spectator cross entries are proved zero. -/
theorem blockCode_clean_corner {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x y : Reg N) (hlx : ∀ i, x (label i) = false) (hly : ∀ i, y (label i) = false)
    (hx : CleanWorkFrame flag ws x) :
    finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂) y x =
      if (∀ w, w ≠ target → y w = x w)
      then blockTargetMatrix q e₀ e₁ e₂ (y target) (x target) else 0 := by
  by_cases hout : ∀ w, w ≠ target → y w = x w
  · rw [if_pos hout]
    have he : y = Function.update x target (y target) := by
      funext w
      by_cases hwt : w = target
      · subst w; simp
      · rw [Function.update_of_ne hwt]; exact hout w hwt
    have h := blockCode_corner label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
      x hlx hx.1 hx.2 (y target)
    simpa only [ApplyGate, mulVec_ket_apply, ← he] using h
  · rw [if_neg hout]
    rw [← mulVec_ket_apply (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)) x y]
    change ApplyGate _ (Qatlib.Foundations.PureStateMath.Ket x) y = 0
    rw [blockCode_vector label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 x hlx hx.1 hx.2]
    have hz (j : Fin (2 ^ q)) :
        ApplyGate (finiteCodeWordMatrix N (labelFairWord label))
          (Qatlib.Foundations.PureStateMath.Ket (Function.update (labelFill label x j) target
            (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ j.val).val)))) y = 0 := by
      rw [fairWord_clean_row label hinj y hly]
      apply if_neg
      intro ho
      apply hout
      intro w hwt
      by_cases hwl : w ∈ (List.finRange q).map label
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwl
        rw [hly i, hlx i]
      · have h := ho w hwl
        rw [Function.update_of_ne hwt, labelFill_off label x j w hwl] at h
        exact h.symm
    simp only [Pi.smul_apply, Finset.sum_apply, hz, smul_eq_mul, mul_zero,
      Finset.sum_const_zero]

/-- Every entry of the actual compressed block, not just the matching spectator
fiber. This fixes C completely for a later norm/error consumer. -/
theorem blockCode_projected_entry {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x y : WorkBasis flag ws) :
    (workZeroProjector label flag ws *
      workMatrix flag ws (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)) *
        workZeroProjector label flag ws) y x =
      if labelValue label x.val = 0 ∧ labelValue label y.val = 0 ∧
          (∀ w, w ≠ target → y.val w = x.val w)
      then blockTargetMatrix q e₀ e₁ e₂ (y.val target) (x.val target) else 0 := by
  by_cases hx : labelValue label x.val = 0 <;> by_cases hy : labelValue label y.val = 0
  · have hc := blockCode_clean_corner label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
      x.val y.val ((labelValue_zero_iff label x.val).mp hx) ((labelValue_zero_iff label y.val).mp hy)
      x.property
    simpa [workMatrix, Matrix.toBlock_apply, workZeroProjector, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hx, hy] using hc
  all_goals simp [workZeroProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hx, hy]

/-- Frozen's cubic is now a theorem of the same full emitted OAA word.
C denotes its actual original physical corner, not a supplied correct block. -/
theorem oaaCode_cubic {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    let P := workZeroProjector label flag ws
    let B := workMatrix flag ws (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))
    let C := P * B * P
    P * workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) * P =
      3 * C - 4 * (C * Cᴴ * C) := by
  dsimp only
  rw [oaaCode_workMatrix label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2]
  have hu := workMatrix_unitary flag ws _
    (finite_code_word_determinant_invariant N _
      (blockCode_legal label flag target ws hd hw e₀ e₁ e₂)).1
    (blockCode_preserves_frame label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2)
  exact projected_obliviousAmplitudeAmplification _ _
    (workZeroProjector_isStarProjection label flag ws) hu

/-- Every inverse call, both zero tests, and the global minus are charged. -/
def oaaCost {q N : ℕ} (label : Fin q → Fin N) (e₀ e₁ e₂ : ℕ) : ℕ :=
  3 * (2 * q + selectCost label e₀ e₁ e₂ (2 ^ q)) +
    2 * (4 * q + 2 * mcxCost q + 4) + 10

theorem oaaCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    (oaaCode label flag target ws e₀ e₁ e₂).length = oaaCost label e₀ e₁ e₂ := by
  simp only [oaaCode, List.length_append, blockCode_length label flag target ws hw,
    reflectionCode_length label flag ws hw, inverseBlockCode_length label flag target ws hw,
    minusCode_length, oaaCost]
  omega

theorem oaaCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    finiteWordLegal N (oaaCode label flag target ws e₀ e₁ e₂) = true := by
  have hB := blockCode_legal label flag target ws hd hw e₀ e₁ e₂
  have hBi := inverseBlockCode_legal label flag target ws hd hw e₀ e₁ e₂
  have hR := reflectionCode_legal label flag ws hd.of_cons hw
  have hm : finiteWordLegal N (minusCode target) = true := by
    simp [minusCode, zCode, finiteWordLegal, finiteCodeLegal, target.isLt]
  simpa only [oaaCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro hB hR) hBi) hR) hB) hm

theorem oaaCost_le {q N : ℕ} (label : Fin q → Fin N) (e₀ e₁ e₂ : ℕ) :
    oaaCost label e₀ e₁ e₂ ≤ 36 * q * (32 * q + 1) + 134 * q + 186 := by
  have hs := selectCost_le label e₀ e₁ e₂ (2 ^ q)
  have hm : mcxCost q ≤ 30 * q + 15 := by
    unfold mcxCost
    split_ifs <;> omega
  unfold oaaCost
  nlinarith

theorem oaaCode_preserves_work {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    PreservesWork flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) := by
  let B := finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)
  let R := finiteCodeWordMatrix N (reflectionCode label flag ws)
  have hB : PreservesWork flag ws B :=
    blockCode_preserves_frame label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  have hBu : B ∈ Matrix.unitaryGroup (Reg N) ℂ :=
    (finite_code_word_determinant_invariant N _
      (blockCode_legal label flag target ws hd hw e₀ e₁ e₂)).1
  have hBi := preservesWork_star flag ws B hBu hB
  have hR : PreservesWork flag ws R := reflectionCode_preserves_work label hinj flag ws hd.of_cons hw
  have h1 := preservesWork_mul flag ws R B hR hB
  have h2' := preservesWork_mul flag ws Bᴴ (R * B) hBi h1
  have h3 := preservesWork_mul flag ws R (Bᴴ * (R * B)) hR h2'
  have h4 := preservesWork_mul flag ws B (R * (Bᴴ * (R * B))) hB h3
  intro x y hx hy
  rw [oaaCode_matrix label flag target ws hd hw e₀ e₁ e₂]
  change -(B * (R * (Bᴴ * (R * B)))) y x = 0
  simp only [h4 x y hx hy, neg_zero]

/-- Same-program legal syntax, global and clean-frame unitarity, zero queries,
paid exact/quadratic fees, and transport to the actual Frozen OAA operation. -/
theorem oaa_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (oaaCode label flag target ws e₀ e₁ e₂) = true ∧
      finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
      PreservesWork flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) ∧
      workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) ∈
        Matrix.unitaryGroup (WorkBasis flag ws) ℂ ∧
      QueryCount (finiteCodeCircuit N (oaaCode label flag target ws e₀ e₁ e₂)) = 0 ∧
      GateCount (finiteCodeCircuit N (oaaCode label flag target ws e₀ e₁ e₂)) =
        oaaCost label e₀ e₁ e₂ ∧
      oaaCost label e₀ e₁ e₂ ≤ 36 * q * (32 * q + 1) + 134 * q + 186 ∧
      workMatrix flag ws (finiteCodeWordMatrix N (oaaCode label flag target ws e₀ e₁ e₂)) =
        ObliviousAmplitudeAmplification (workZeroProjector label flag ws)
          (workMatrix flag ws (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))) := by
  have hl := oaaCode_legal label flag target ws hd hw e₀ e₁ e₂
  have hu := (finite_code_word_determinant_invariant N _ hl).1
  have hp := oaaCode_preserves_work label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
  refine ⟨hl, hu, hp, workMatrix_unitary flag ws _ hu hp, (finiteCodeCircuit_counts N _).1,
    ?_, oaaCost_le label e₀ e₁ e₂, oaaCode_workMatrix label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2⟩
  rw [(finiteCodeCircuit_counts N _).2, oaaCode_length label flag target ws hw]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
