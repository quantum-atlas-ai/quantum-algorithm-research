import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalGrandAccess
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! Strict actual isqrt values, support cover, original-source error and TP controls. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPGrandAccess
open QuantumAlgorithmResearch.CouplingCPCharacterization.General

open scoped BigOperators

example {n κ : ℕ} (D : RationalGrandData n κ) (S : CouplingSource (Fin n))
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (hD : D.Matches G π)
    (b : ℕ) (r : Fin κ) (x a : Fin n) :
    ‖(D.value b r x a : ℂ)-seedKraus G π r x a‖ < 1/((2^b : ℕ) : ℝ) :=
  value_error D G π hD b r x a

example {n κ : ℕ} (D : RationalGrandData n κ) (S : CouplingSource (Fin n))
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (hD : D.Matches G π)
    (b : ℕ) (r : Fin κ) (x a : Fin n) (hi : D.image r x = a) :
    QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.rootCount (2^b) (D.squaredWeight r x a) ≤ 2^b :=
  value_numerator_bound D G π hD b r x a hi

example {n κ : ℕ} (D : RationalGrandData n κ) (S : CouplingSource (Fin n))
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (hD : D.Matches G π)
    (P : RationalPreimages D) (b : ℕ) (r : Fin κ) :
    (∀ x, (D.rowPositions r x).length = 1 ∧ (D.rowPositions r x).Nodup) ∧
    (∀ a, (P.columns r a).Nodup) ∧
    (∀ x a, a ∉ D.rowPositions r x → D.value b r x a = 0) ∧
    (∀ x a, x ∉ P.columns r a → D.value b r x a = 0) ∧
    (∀ x a, 0 ≤ D.value b r x a ∧ D.value b r x a ≤ 1 ∧
      ‖D.approxMatrix b r x a-seedKraus G π r x a‖ < 1/((2^b : ℕ) : ℝ)) :=
  rational_access_endpoint D G π hD P b r

example {n κ : ℕ} (D : RationalGrandData n κ) (P : RationalPreimages D)
    (r : Fin κ) (a x : Fin n) :
    (∃ j, P.columnPosition r a j = some x) ↔ D.image r x = a :=
  columnPosition_exists_iff P r a x

private def resetData : RationalGrandData 2 3 where
  probability := fun r => if r.val = 2 then 0 else 1/2
  stationary := fun _ => 1/2
  image := fun r _ => if r.val = 0 then 0 else 1

private def resetPreimages : RationalPreimages resetData where
  columns := fun r a => if (r.val = 0 ∧ a.val = 0) ∨ (r.val ≠ 0 ∧ a.val = 1) then [0,1] else []
  nodup := by intro r a; split_ifs <;> decide
  mem_iff := by
    intro r a x
    fin_cases r <;> fin_cases a <;> fin_cases x <;> decide

private noncomputable def resetSource : CouplingSource (Fin 2) where
  kernel := fun _ _ => 1/2
  coupling := fun a b _ _ => if a = b then 1/2 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; norm_num [Fin.sum_univ_succ]
  marginal_left := by intro a x y; simp
  marginal_right := by intro b x y; simp
  absorbing := by intros; rfl
  symmetric := by intros; simp [eq_comm]

private noncomputable def resetLaw : StationaryLaw resetSource where
  prob := fun _ => 1/2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; norm_num [resetSource, Fin.sum_univ_succ]

private noncomputable def resetGrand : GrandRepresentation resetSource 3 where
  probability := fun r => if r.val = 2 then 0 else 1/2
  nonneg := by intro r; split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := fun r _ => if r.val = 0 then 0 else 1
  coupling_eq := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> norm_num [resetSource, Fin.sum_univ_succ]

private theorem reset_matches : resetData.Matches resetGrand resetLaw := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; fin_cases r <;> norm_num [resetData, resetGrand]
  · intro x; norm_num [resetData, resetLaw]
  · intro r x; rfl

example : ‖(resetData.value 1 0 0 0 : ℂ)-seedKraus resetGrand resetLaw 0 0 0‖ < 1/2 := by
  simpa using value_error resetData resetGrand resetLaw reset_matches 1 0 0 0

example (b : ℕ) (x a : Fin 2) : resetData.value b 2 x a = 0 :=
  value_zero_probability resetData b 2 (by rfl) x a

example : resetData.rowPosition 0 1 0 = some 0 ∧ resetData.rowPosition 0 1 1 = none := by decide
example : resetPreimages.columnPosition 0 0 1 = some 1 ∧
    resetPreimages.columnPosition 0 0 2 = none ∧ resetPreimages.columnPosition 0 1 0 = none := by decide

-- The position lists cover support even when rounding erases all entries.
example : resetData.rowPositions 0 0 = [0] ∧ resetData.value 0 0 0 0 = 0 := by
  norm_num [RationalGrandData.rowPositions, RationalGrandData.value,
    RationalGrandData.squaredWeight, resetData, QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.rootCount]
example (x a : Fin 2) : gaussianRatComplex (resetData.packet 1 0 x a) = resetData.approxMatrix 1 0 x a :=
  packet_matrix resetData 1 0 x a

-- Entrywise correct values alone do not give a trace-preserving family.
example : (∑ r : Fin 3, (resetData.approxMatrix 0 r).conjTranspose * resetData.approxMatrix 0 r) = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [RationalGrandData.approxMatrix, RationalGrandData.value,
      RationalGrandData.squaredWeight, resetData, QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.rootCount, Fin.sum_univ_succ,
      Matrix.mul_apply, Matrix.conjTranspose_apply]

example : (∑ r : Fin 3, (resetData.approxMatrix 1 r).conjTranspose * resetData.approxMatrix 1 r) =
    (1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [RationalGrandData.approxMatrix, RationalGrandData.value,
      RationalGrandData.squaredWeight, resetData, QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic.rootCount, Fin.sum_univ_succ,
      Matrix.mul_apply, Matrix.conjTranspose_apply]

private def identityData : RationalGrandData 2 1 where
  probability := fun _ => 1
  stationary := fun x => if x.val = 0 then 9/10 else 1/10
  image := fun _ x => x

private noncomputable def identitySource : CouplingSource (Fin 2) where
  kernel := fun a x => if a = x then 1 else 0
  coupling := fun a b x y => if a = x ∧ b = y then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; simp [eq_comm]
  marginal_left := by intro a x y; by_cases h : a = x <;> simp [h, eq_comm]
  marginal_right := by intro b x y; by_cases h : b = y <;> simp [h, eq_comm]
  absorbing := by
    intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num
  symmetric := by intros; simp [and_comm]

private noncomputable def identityLaw : StationaryLaw identitySource where
  prob := fun x => if x.val = 0 then 9/10 else 1/10
  positive := by intro x; fin_cases x <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; fin_cases a <;> norm_num [identitySource, Fin.sum_univ_succ]

private noncomputable def identityGrand : GrandRepresentation identitySource 1 where
  probability := fun _ => 1
  nonneg := by intro r; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := fun _ x => x
  coupling_eq := by
    intro a b x y
    simp [identitySource, eq_comm]

private theorem identity_matches : identityData.Matches identityGrand identityLaw := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; simp [identityData, identityGrand]
  · intro x; fin_cases x <;> norm_num [identityData, identityLaw]
  · intro r x; rfl

example : ‖(identityData.value 0 0 0 1 : ℂ)-seedKraus identityGrand identityLaw 0 0 1‖ < 1 := by
  simpa using value_error identityData identityGrand identityLaw identity_matches 0 0 0 1

-- A raw ratio greater than one at an off-image position is valid input.
example : identityData.squaredWeight 0 0 1 = 9 ∧ identityData.value 0 0 0 1 = 0 := by
  norm_num [RationalGrandData.value, RationalGrandData.squaredWeight, identityData]
example (b : ℕ) : identityData.value b 0 0 1 = 0 :=
  value_off_image identityData b 0 0 1 (by decide)

end Tests.CouplingCPGrandAccess
