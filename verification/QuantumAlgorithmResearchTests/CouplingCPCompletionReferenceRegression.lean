import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionReference
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict source/branch/reference consumers. Approximation invariants E and
small-error conditions remain explicit; actual prior columns need not be fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPCompletionReference
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators

example {D : ℕ} (cp q c w : Fin D → ℝ) (E δ : ℝ)
    (hc : ∀ j, |c j| ≤ 1) (hq : ∀ j, |q j| ≤ 1)
    (hE : ∀ j, |cp j-c j| ≤ E) (hδ : ∀ j, |q j-w j| ≤ δ) :
    |(∑ j, cp j*q j)-(∑ j, c j*w j)| ≤ (D : ℝ)*(E+δ) :=
  completion_dot_error cp q c w E δ hc hq hE hδ

example {D : ℕ} (cp q : Fin D → ℚ) (c w : Fin D → ℝ) (E δ : ℝ)
    (hE : ∀ j, |(cp j : ℝ)-c j| ≤ E) (hδ : ∀ j, |(q j : ℝ)-w j| ≤ δ) (j : Fin D) :
    |((directionStep cp q).first.get j : ℝ)-referenceFirst (directionStep cp q).plus c w j| ≤ E+δ :=
  referenceFirst_coordinate_error cp q c w E δ hE hδ j

example {D : ℕ} (cp q : Fin D → ℚ) (v : Vector ℚ D)
    (hv : (directionStep cp q).second = some v) (j : Fin D) : v.get j = q j :=
  directionStep_second_coordinates cp q v hv j

example {D : ℕ} (cp q : Fin D → ℚ) (c w : Fin D → ℝ) (ε : ℝ)
    (hc : (∑ j, c j^2) = 1) (hw : (∑ j, w j^2) = 1)
    (herr : |(∑ j, (cp j : ℝ)*(q j : ℝ))-(∑ j, c j*w j)| ≤ ε)
    (hε : ε ≤ 1/4) :
    (3/2 : ℝ) ≤ ∑ j, referenceFirst (directionStep cp q).plus c w j ^ 2 :=
  selectedReference_margin cp q c w ε hc hw herr hε

example {D : ℕ} (plus : Bool) (c w : Fin D → ℝ)
    (hc : (∑ j, c j^2) = 1) (hw : (∑ j, w j^2) = 1)
    (hv : (∑ j, referenceFirst plus c w j^2) ≠ 0) :
    referenceHouseholder (referenceFirst plus c w) *ᵥ c = if plus then -w else w :=
  referenceHouseholder_selected_column plus c w hc hw hv

example {D : ℕ} (plus : Bool) (U : Matrix (Fin D) (Fin D) ℝ)
    (w : Fin D → ℝ) (a : Fin D) (hU : Uᵀ*U=1)
    (hw : (∑ j, w j^2) ≠ 0) (hv : (∑ j, referenceFirst plus (fun j => U j a) w j^2) ≠ 0) :
    (referenceCompletion plus U w a)ᵀ * referenceCompletion plus U w a = 1 :=
  referenceCompletion_orthogonal plus U w a hU hw hv

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      (3/2 : ℝ) ≤ (∑ j, referenceFirst d.plus (fun j => U j aD) w j^2) ∧
      (∀ j, |(d.first.get j : ℝ)-referenceFirst d.plus (fun j => U j aD) w j| ≤
        E+1/((2^T.classicalBits : ℕ) : ℝ)) ∧
      (∀ v, d.second = some v → ∀ j, |(v.get j : ℝ)-w j| < 1/((2^T.classicalBits : ℕ) : ℝ)) ∧
      (referenceCompletion d.plus U w aD)ᵀ * referenceCompletion d.plus U w aD = 1 ∧
      (fun j => referenceCompletion d.plus U w aD j aD) = w ∧
      (∀ bD, aD ≠ bD → (∑ j, w j*U j bD) = 0 →
        (fun j => referenceCompletion d.plus U w aD j bD) = fun j => U j bD) :=
  sourceReference_endpoint S C P hC hP k T hT a x ha M U hU E hE hsmall

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) (hab : a ≠ b)
    (aD bD : Fin (2^T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val)
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (hprior : (fun j => U j bD) = idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)))
    (plus : Bool) :
    (fun j => referenceCompletion plus U
      (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))) aD j bD) =
      idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)) :=
  sourceReference_prescribed S C P hC hP k T hT a b x ha hb hab aD bD haD hbD U hU hprior plus

example {D : ℕ} (M : Matrix (Fin D) (Fin D) ℚ) (v : Fin D → ℚ) :
    Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (unroundedUpdate M v) = referenceHouseholder (fun j => (v j : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix M :=
  unroundedUpdate_reference M v

example {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) (i j : Fin D) :
    |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-
      (referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j| <
      1/((2^h : ℕ) : ℝ) :=
  reflectUpdate_reference_error M v h out hout i j

-- The actual minus branch can disagree with ideal dot=0 (whose test is plus).
example : (directionStep (D := 3) ![1,-1/16,1/16] ![0,1,0]).plus = false ∧
    (directionStep (D := 3) ![1,-1/16,1/16] ![0,1,0]).first.toList = [1,-17/16,1/16] := by decide +kernel
-- Ideal preservation is not exact preservation by the perturbed direction.
example : (unroundedUpdate (1 : Matrix (Fin 3) (Fin 3) ℚ) ![1,-17/16,1/16] 0 2 = -16/273) ∧
    (unroundedUpdate (1 : Matrix (Fin 3) (Fin 3) ℚ) ![1,-17/16,1/16] 1 2 = 17/273) ∧
    (unroundedUpdate (1 : Matrix (Fin 3) (Fin 3) ℚ) ![1,-17/16,1/16] 2 2 = 272/273) := by decide +kernel

-- Original current and ideal target can agree: the safe plus direction is 2c,
-- and its required second reflection is retained.
example : (directionStep (D := 1) (fun _ => 1) (fun _ => 1)).plus = true ∧
    ((directionStep (D := 1) (fun _ => 1) (fun _ => 1)).second.map Vector.toList) = some [1] := by decide +kernel

end Tests.CouplingCPCompletionReference
