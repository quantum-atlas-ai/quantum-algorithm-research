import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCounts
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPhysicalError
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual rational counts consume the physical OAA error theorem

The coefficient-accuracy hypothesis is discharged by the integer compiler.
This module treats the three-call word; endpoint-probability shortcut words
are handled by the complete rational rotation consumer.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

theorem rational_block_coefficients (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℕ) (hb : 1 ≤ b) (negativeC negativeS : Bool) :
    blockRealPart b (rationalE0 p b negativeC negativeS) (rationalE1 p b negativeC negativeS) =
      ((rationalPair p b negativeC negativeS).1 : ℝ) / ((2 ^ b : ℕ) : ℝ) ∧
    blockImagPart b (rationalE1 p b negativeC negativeS) (rationalE2 p b negativeC negativeS) =
      ((rationalPair p b negativeC negativeS).2 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  let uv := rationalPair p b negativeC negativeS
  have hs := countBins_sum (2 ^ b) uv.1 uv.2 (dyadic_scale_even b hb)
    (rationalPair_abs_le p hp hp1 b hb negativeC negativeS)
    (rationalPair_even p b negativeC negativeS)
  have hd := countBins_signed_real (2 ^ b) uv.1 uv.2
  have h₁ : rationalE1 p b negativeC negativeS - rationalE0 p b negativeC negativeS =
      countBin1 (2 ^ b) uv.1 uv.2 := by simp [rationalE0, rationalE1, uv]
  have h₂ : rationalE2 p b negativeC negativeS - rationalE1 p b negativeC negativeS =
      countBin2 uv.2 := by simp [rationalE1, rationalE2, uv]
  have h₃ : 2 ^ b - rationalE2 p b negativeC negativeS = countBin3 uv.2 := by
    change 2 ^ b - (countBin0 (2 ^ b) uv.1 uv.2 + countBin1 (2 ^ b) uv.1 uv.2 +
      countBin2 uv.2) = _
    omega
  simp only [blockRealPart, blockImagPart, h₁, h₂, h₃]
  change ((countBin0 (2 ^ b) uv.1 uv.2 : ℝ) - (countBin1 (2 ^ b) uv.1 uv.2 : ℝ)) / _ = _ ∧ _
  rw [hd.1, hd.2]
  exact ⟨rfl, rfl⟩

def rationalOAACode {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) : List FiniteGateCode :=
  oaaCode label flag target ws (rationalE0 p q negativeC negativeS)
    (rationalE1 p q negativeC negativeS) (rationalE2 p q negativeC negativeS)

/-- The actual rational integer algorithm supplies the accuracy premise.
All physical output rows and any finite external reference remain. -/
theorem rationalOAA_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (negativeC negativeS : Bool) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N
      (rationalOAACode p negativeC negativeS label flag target ws) -
      wireGate N target (realRotation (signedRoot negativeC (1 - p)) (signedRoot negativeS p))) *
        workZeroProjector label flag ws) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have he := rational_endpoints p hp hp1 q hq1 negativeC negativeS
  have hc := rational_block_coefficients p hp hp1 q hq1 negativeC negativeS
  have ha := rationalPair_accuracy p hp hp1 q hq1 negativeC negativeS
  have hK : (4 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
    have h : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    exact_mod_cast h
  apply oaaCode_physical_reference_error label hinj flag target ws hd hw _ _ _
    he.1 he.2.1 he.2.2 _ _ _ (rational_target_unit_circle p hp hp1 negativeC negativeS) hK
  rw [hc.1, hc.2]
  exact ha.le

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
