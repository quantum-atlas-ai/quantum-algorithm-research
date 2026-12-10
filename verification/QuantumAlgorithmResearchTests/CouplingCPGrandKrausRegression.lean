import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralGrandKraus
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Strict original-source grand Kraus, support, Gram and direction controls. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPGrandKraus
open QuantumAlgorithmResearch.CouplingCPCharacterization.General

open scoped BigOperators

example {n κ : ℕ} (S : CouplingSource (Fin n)) (G : GrandRepresentation S κ)
    (π : StationaryLaw S) :
    KrausForm (weightedMap S π) (seedKraus G π) ∧ KrausComplete (seedKraus G π) ∧
      CompletelyPositive (weightedMap S π) ∧ TracePreserving (weightedMap S π) :=
  grand_channel_endpoint G π

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω} {κ : ℕ}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (r : Fin κ) (x a : Ω) :
    seedKraus G π r x a ≠ 0 ↔ 0 < G.probability r ∧ G.image r x = a :=
  seedKraus_support_iff G π r x a

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : CouplingSource Ω} {κ : ℕ}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (r : Fin κ) (a b : Ω) :
    ((seedKraus G π r).conjTranspose * seedKraus G π r) a b =
      if a = b then (G.probability r : ℂ)/(π.prob a : ℂ)*
        ∑ x, if G.image r x = a then (π.prob x : ℂ) else 0 else 0 :=
  seedKraus_gram G π r a b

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

example : seedKraus resetGrand resetLaw 2 = 0 :=
  seedKraus_zero resetGrand resetLaw 2 (by rfl)

example (x : Fin 2) :
    Finset.univ.filter (fun a => seedKraus resetGrand resetLaw 0 x a ≠ 0) = {0} :=
  seedKraus_row_support resetGrand resetLaw 0 (by norm_num [resetGrand]) x

example : (Finset.univ.filter (fun x => seedKraus resetGrand resetLaw 0 x 0 ≠ 0)).card = 2 := by
  rw [seedKraus_column_card resetGrand resetLaw 0 (by norm_num [resetGrand])]
  norm_num [resetGrand]

example (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    weightedMap resetSource resetLaw A x y = (A 0 0+A 1 1)/2 := by
  simp [weightedMap, weightedLift, sourceAmplitude, resetLaw, resetSource,
    Fin.sum_univ_succ]
  ring

-- Reversing the source matrix direction destroys completeness, even here.
example : (∑ r : Fin 3,
    (seedKraus resetGrand resetLaw r).transpose.conjTranspose *
      (seedKraus resetGrand resetLaw r).transpose) 0 1 = 1 := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, seedKraus_star]
  have h (r : Fin 3) (z : Fin 2) :=
    seedKraus_product resetGrand resetLaw r 0 1 z z
  simp only [seedKraus_star] at h
  simp_rw [h]
  norm_num [resetGrand, resetLaw, sourceAmplitude, Fin.sum_univ_succ]

example {S : CouplingSource (Fin 9)} (G : GrandRepresentation S 2)
    (π : StationaryLaw S) (r : Fin 2) (hp : 0 < G.probability r)
    (hmap : ∀ x, G.image r x = 0) :
    (Finset.univ.filter (fun x => seedKraus G π r x 0 ≠ 0)).card = 9 ∧ 2 < 9 := by
  rw [seedKraus_column_card G π r hp]
  simp [hmap]

end Tests.CouplingCPGrandKraus
