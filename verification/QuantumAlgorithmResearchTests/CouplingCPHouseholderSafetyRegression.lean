import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalHouseholderSafety
set_option backward.isDefEq.respectTransparency false
/-! Strict actual-precision and stored-target direction safety consumers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPHouseholderSafety
open QuantumAlgorithmResearch.CouplingCPCharacterization Matrix
open RationalLDL
open scoped BigOperators

example (n r k : ℕ) (hn : 0 < n) :
    4*(2^r) ≤ 2^(k+2*n*Nat.size (20*2^r-1)+Nat.size (4096*n^2*(2^r)^2)+8) :=
  targetGuardBits_fourDimension n r k hn

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) :
    (1/2 : ℚ) ≤ ∑ j, roundedCoordinates T.compression (P a x) T.classicalBits
      (2^T.registerBits) (finProdFinEquiv (a,x)) j ^ 2 :=
  compileTargets_normSq S C P hC hP k T hT a x ha

-- c is arbitrary; the input does not certify it is unit, orthogonal or accurate.
example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    ∃ d, sourceDirection T a x c = some d ∧
      ((1/2 : ℚ) ≤ ∑ j, (d.first.get j)^2) ∧
      d.first.toList.length = 2^T.registerBits ∧ (∃ z ∈ d.first.toList, z ≠ 0) ∧
      (∀ v, d.second = some v → ((1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
        v.toList.length = 2^T.registerBits ∧ ∃ z ∈ v.toList, z ≠ 0) :=
  sourceDirection_endpoint S C P hC hP k T hT a x ha c

example {D : ℕ} (c w : Fin D → ℚ) :
    (directionStep c w).plus = decide (0 ≤ ∑ j, c j*w j) ∧
    (∀ j, (directionStep c w).first.get j =
      if (directionStep c w).plus then c j+w j else c j-w j) ∧
    (directionStep c w).second = if (directionStep c w).plus then some (Vector.ofFn w) else none :=
  directionStep_data c w

example {D : ℕ} (c w : Fin D → ℚ) :
    (∑ j, ((directionStep c w).first.get j)^2) =
      (∑ j, c j^2) + (∑ j, w j^2) + 2*|∑ j, c j*w j| := directionStep_normSq c w

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : ¬0 < P a x) (c : Fin (2^T.registerBits) → ℚ) :
    sourceDirection T a x c = none := sourceDirection_skipped n C P k T hT a x ha c

example : (directionStep (D := 1) (fun _ => 1) (fun _ => 1)).plus = true ∧
    (directionStep (D := 1) (fun _ => 1) (fun _ => 1)).first.toList = [2] ∧
    ((directionStep (D := 1) (fun _ => 1) (fun _ => 1)).second.map Vector.toList) = some [1] := by decide +kernel
example : (directionStep (D := 1) (fun _ => -1) (fun _ => 1)).plus = false ∧
    (directionStep (D := 1) (fun _ => -1) (fun _ => 1)).first.toList = [-2] ∧
    (directionStep (D := 1) (fun _ => -1) (fun _ => 1)).second.isNone = true := by decide +kernel
-- Dot zero belongs to the plus branch and retains the second target direction.
example : (directionStep (D := 1) (fun _ => 0) (fun _ => 1)).plus = true ∧
    (directionStep (D := 1) (fun _ => 0) (fun _ => 1)).first.toList = [1] ∧
    ((directionStep (D := 1) (fun _ => 0) (fun _ => 1)).second.map Vector.toList) = some [1] := by decide +kernel
example : (directionStep (D := 1) (fun _ => 5) (fun _ => 1)).first.toList = [6] := by decide +kernel
example : (directionStep (D := 1) (fun _ => 1) (fun _ => -1)).plus = false ∧
    (directionStep (D := 1) (fun _ => 1) (fun _ => -1)).first.toList = [2] := by decide +kernel
-- Always choosing subtraction would produce a forbidden zero denominator.
example : (∑ j : Fin 1, ((fun _ : Fin 1 => (1 : ℚ)) j - 1)^2) = 0 ∧
    (∑ j : Fin 1, ((directionStep (fun _ : Fin 1 => (1 : ℚ)) (fun _ => 1)).first.get j)^2) = 4 := by decide +kernel

example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some T => match sourceDirection T 0 0 (fun _ => 0) with
        | none => false
        | some d => decide (d.first.toList = [1]) && decide (d.second.map Vector.toList = some [1])) = true := by decide +kernel
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 0) 1 with
    | none => false
    | some T => (sourceDirection T 0 0 (fun _ => 0)).isNone) = true := by decide +kernel

end Tests.CouplingCPHouseholderSafety
