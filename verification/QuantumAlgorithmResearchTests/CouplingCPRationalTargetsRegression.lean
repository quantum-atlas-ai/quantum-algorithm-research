import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalTargets
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict actual rounded target table, signed coordinates and source consumers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Tests.CouplingCPRationalTargets
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix
open RationalLDL
open scoped BigOperators

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) :
    0 < k ∧ sourceCompression n C = some T.compression ∧
    T.registerBits = Nat.size (max n T.compression.indices.length - 1) ∧
    T.classicalBits = k + 2*n*Nat.size (20*2^T.registerBits-1) +
      Nat.size (4096*n^2*(2^T.registerBits)^2) + 8 ∧
    n ≤ 2^T.registerBits ∧ T.compression.indices.length ≤ 2^T.registerBits ∧
    ∀ a x : Fin n, (T.columns.get x).get a = if 0 < P a x then
      some (roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)))
      else none := compileTargets_endpoint n C P k T hT

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) :
    let v := roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
    (T.columns.get x).get a = some v ∧ v.length = 2^T.registerBits ∧
      ∀ j : Fin (2^T.registerBits), |(v.get ⟨j.val,by simp [v,roundedVector]⟩ : ℝ) -
        idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| <
          1 / ((2^T.classicalBits : ℕ) : ℝ) := compileTargets_error n C P k T hT a x ha

example {n : ℕ} (S : General.CouplingSource (Fin n)) (π : General.StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) (k : ℕ) :
    (∃ T, compileTargets n C P k = some T) ↔ 0 < k ∧ CompletelyPositive (General.weightedMap S π) :=
  compileTargets_cp_iff S π C P hC k

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) :
    (∑ j, idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j *
      idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)) j =
        if a = b then 1 else 0) ∧
    (∃ z ∈ roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)), z ≠ 0) :=
  ⟨compileTargets_ideal_orthonormal S C P hC hP k T hT a b x ha hb,
    compileTargets_nonzero S C P hC hP k T hT a x ha⟩

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x) (j : Fin (2^T.registerBits)) :
    let v := roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ z : ℤ, z.natAbs ≤ 2^T.classicalBits ∧
      v.get ⟨j.val,by simp [v,roundedVector]⟩ = (z : ℚ) / ((2^T.classicalBits : ℕ) : ℚ) :=
  compileTargets_encoding S C P hC hP k T hT a x ha j

-- Generic actual LDL -> compression -> signed sqrt floor; retain padding/sign.
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 2 ![![1,-2],![-2,4]] with
    | none => false
    | some F => decide (roundedVector (compress F) 4 2 2 1 = [-1,0])) = true := by decide +kernel
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 2 ![![1,-2],![-2,4]] with
    | none => false
    | some F => decide (roundedVector (compress F) 8 2 2 1 = [-1/2,0])) = true := by decide +kernel

example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some T => decide (T.registerBits = 0 ∧ T.classicalBits = 32 ∧
        (T.columns.get 0).get 0 = some [1])) = true := by decide +kernel
example : (compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 0).isSome = false := by decide +kernel
-- CP acceptance does not validate P; law/normalization consumers separately bind it.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 0) 1 with
    | none => false
    | some T => ((T.columns.get 0).get 0).isNone) = true := by decide +kernel
-- This Nat-totalized empty component is not Python's rejected empty raw source.
example : (match compileTargets 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a) 1 with
    | none => false
    | some T => decide (T.registerBits = 0 ∧ T.classicalBits = 9)) = true := by decide +kernel

end Tests.CouplingCPRationalTargets
