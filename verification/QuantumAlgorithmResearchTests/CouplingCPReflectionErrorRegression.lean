import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalReflectionError
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict L2 norm, actual-update and full source-step error consumers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPReflectionError
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators Matrix.Norms.L2Operator

example {D : ℕ} (v : Fin D → ℝ) :
    ‖directionColumn v‖^2 = ∑ j, v j^2 :=
  directionColumn_norm_sq v

example {D : ℕ} (v : Fin D → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hv : ∀ j, |v j| ≤ a) : ‖directionColumn v‖ ≤ Real.sqrt D*a :=
  directionColumn_norm_bound v a ha hv

example {D : ℕ} (u v : Fin D → ℝ)
    (hu : (∑ j, u j^2) ≠ 0) (hv : (∑ j, v j^2) ≠ 0) :
    ‖unitDirectionColumn u-unitDirectionColumn v‖ ≤
      2*‖directionColumn u-directionColumn v‖/‖directionColumn v‖ :=
  unitDirectionColumn_error u v hu hv

example {D : ℕ} (u v : Fin D → ℝ)
    (hu : (∑ j, u j^2) ≠ 0) (hv : (∑ j, v j^2) ≠ 0) :
    ‖referenceHouseholder u-referenceHouseholder v‖ ≤
      8*‖directionColumn u-directionColumn v‖/‖directionColumn v‖ :=
  referenceHouseholder_perturbation u v hu hv

example {D : ℕ} (hD : 1 ≤ D)
    (M : Vector (Vector ℚ D) D) (v : Vector ℚ D) (h : ℕ) (out : ReflectionUpdate D)
    (hout : reflectUpdate M v h = some out) (U : Matrix (Fin D) (Fin D) ℝ) (w : Fin D → ℝ)
    (hU : Uᵀ*U=1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hw : 1 ≤ ∑ j, w j^2)
    (hdir : ∀ j, |(v.get j : ℝ)-w j| ≤ E+1/((2^h : ℕ) : ℝ)) (i j : Fin D) :
    |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-(referenceHouseholder w*U) i j| ≤
      10*(D : ℝ)*(E+1/((2^h : ℕ) : ℝ)) :=
  reflectUpdate_entry_step hD M v h out hout U w hU E hE0 hE hw hdir i j

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE0 : 0 ≤ E) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let δ : ℝ := 1/((2^T.classicalBits : ℕ) : ℝ)
    let B₁ := 10*((2^T.registerBits : ℕ) : ℝ)*(E+δ)
    let B₂ := 10*((2^T.registerBits : ℕ) : ℝ)*(B₁+δ)
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d out, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      sourceUpdate T a x M = some out ∧
      let U₁ := referenceHouseholder (referenceFirst d.plus (fun j => U j aD) w)*U
      U₁ᵀ*U₁=1 ∧
      (∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.first.table i j : ℝ)-U₁ i j| ≤ B₁) ∧
      (∀ z, out.second = some z → ∀ i j,
        |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix z.table i j : ℝ)-(referenceHouseholder w*U₁) i j| ≤ B₂) :=
  sourceUpdate_error_steps S C P hC hP k T hT a x ha M U hU E hE0 hE hsmall

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE0 : 0 ≤ E) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let δ : ℝ := 1/((2^T.classicalBits : ℕ) : ℝ)
    let B₁ := 10*((2^T.registerBits : ℕ) : ℝ)*(E+δ)
    let B₂ := 10*((2^T.registerBits : ℕ) : ℝ)*(B₁+δ)
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d out, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      sourceUpdate T a x M = some out ∧ out.second.isSome = d.plus ∧
      (referenceCompletion d.plus U w aD)ᵀ*referenceCompletion d.plus U w aD = 1 ∧
      ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.resultTable i j : ℝ)-referenceCompletion d.plus U w aD i j| ≤
        if d.plus then B₂ else B₁ :=
  sourceUpdate_entry_error S C P hC hP k T hT a x ha M U hU E hE0 hE hsmall

-- This column has maximum entry 1 but L2 norm squared 2.
example : ‖directionColumn (fun _ : Fin 2 => (1 : ℝ))‖^2 = 2 := by
  rw [directionColumn_norm_sq]
  norm_num [Fin.sum_univ_succ]
-- The general perturbation theorem does not pretend that a zero direction
-- has a unit normalized column. Empty dimensions still have zero column norm.
example : ‖directionColumn (fun j : Fin 0 => (Fin.elim0 j : ℝ))‖ = 0 := by
  apply norm_eq_zero.mpr
  ext i j
  exact Fin.elim0 i

end Tests.CouplingCPReflectionError
