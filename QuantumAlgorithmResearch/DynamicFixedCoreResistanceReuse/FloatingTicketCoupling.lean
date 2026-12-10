module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingTickets
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RationalTicketAlignment
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ScoreTree
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CappedModuloDraw

/-!

# Couple exact rational weights to the literal floating ticket table
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Sample from a materialized ticket tree using only packed random
words. Denominator clearing is only used in the proof of coupling. -/
def drawScoreTree {I : Type} {b : ℕ} (tree : ScoreTree I) (tape : List (BitVec b)) :
    (Option I × ℕ) × List (BitVec b) :=
  let draw := boundedModuloDraw tree.total tape
  (draw.1.elim (none, 0) (fun t => tree.select t.val), draw.2)

theorem drawScoreTree_mean {I : Type} {b : ℕ} (tree : ScoreTree I) (hT : tree.consistent)
    (positive : 0 < tree.total) (width : tree.total ≤ 2 ^ b) (d : ℕ)
    (f : Option I → ℝ) :
    let reject : ℝ := ((2 ^ b - (2 ^ b / tree.total) * tree.total : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedMean (fun seed : Fin d → Fin (2 ^ b) =>
      f (drawScoreTree tree (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1.1) =
      (1 - reject ^ d) * tree.weighted f / (tree.total : ℝ) + reject ^ d * f none := by
  let payoff (t : Option (Fin tree.total)) := f (t.elim none (fun j => (tree.select j.val).1))
  have hFirst (t : Option (Fin tree.total)) :
      f (t.elim (none, 0) (fun j => tree.select j.val)).1 = payoff t := by
    cases t <;> rfl
  simp only [drawScoreTree, hFirst]
  change seedMean (fun seed : Fin d → Fin (2 ^ b) =>
    payoff (boundedModuloDraw tree.total (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1) = _
  rw [boundedModuloDraw_mean _ positive width d payoff]
  simp only [payoff, Option.elim_none, Option.elim_some, seedMean, Fintype.card_fin, tree.select_sum hT f,
    mul_div_assoc]

theorem drawScoreTree_bounds {I : Type} {b : ℕ} (tree : ScoreTree I) (tape : List (BitVec b)) :
    (drawScoreTree tree tape).1.2 ≤ 2 * tree.height + 1 ∧ (drawScoreTree tree tape).2 <+: tape := by
  refine ⟨?_, boundedModuloDraw_prefix tree.total tape⟩
  change ((boundedModuloDraw tree.total tape).1.elim (none, 0) fun t => tree.select t.val).2 ≤ _
  cases (boundedModuloDraw tree.total tape).1 with
  | none => exact Nat.zero_le _
  | some t => exact tree.select_bound t.val

/-- Materialize the packed star's scores and the tree used to draw its
weighted occurrence. All values have the width given by the score
preparation theorem. -/
def installFloatingSampler {p q n : ℕ} (words : Vector (PackedConductance p q) (n + 1)) (h : ℕ) :
    ScoreTree (Fin (n + 1)) × ℕ :=
  let prep := prepareFloatingTickets words
  let installed := ScoreTree.install prep.1.2.1 h
  (installed.1, prep.2 + installed.2)

theorem installFloatingSampler_spec {p q n : ℕ} (words : Vector (PackedConductance p q) (n + 1))
    (h : ℕ) (hCap : n + 1 ≤ 2 ^ h) :
    let r := installFloatingSampler words h
    let scores := (prepareFloatingTickets words).1.2.1
    r.1.consistent ∧ r.1.height = h ∧ r.1.recordCount + 1 = 2 ^ (h + 1) ∧
      r.1.total = ticketTotal (fun i : Fin (n + 1) => scores[i]) ∧
      r.2 + 4 = 5 * n + 4 + 6 * 2 ^ h := by
  let prep := prepareFloatingTickets words
  let installed := ScoreTree.install prep.1.2.1 h
  obtain ⟨hCons, hHeight, hCells, hVisits⟩ := ScoreTree.install_shape prep.1.2.1 h
  have hTotal := ScoreTree.install_total prep.1.2.1 h hCap
  rw [← ticketTotal_eq (fun i : Fin (n + 1) => prep.1.2.1[i])] at hTotal
  have hPrep := (prepareFloatingTickets_spec words).2.2.2.2
  change prep.2 = _ at hPrep
  refine ⟨hCons, hHeight, hCells, hTotal, ?_⟩
  change prep.2 + installed.2 + 4 = _
  rw [hPrep, Nat.add_assoc, show installed.2 + 4 = _ from hVisits]

/-- The packed score table differs from exact rational sampling by at
most the multiplicative drift and one grid unit per occurrence. The
common mass argument permits small positive weights to get zero tickets. -/
theorem floatingTicket_disagreement {p q n : ℕ} (words : Vector (PackedConductance p q) (n + 1))
    (exactWeight : Fin (n + 1) → ℚ) (l : ℝ)
    (hNonneg : ∀ i, 0 ≤ exactWeight i)
    (hClose : ∀ i : Fin (n + 1), l * (exactWeight i : ℝ) ≤ words[i].decode.value ∧
      words[i].decode.value ≤ (exactWeight i : ℝ)) :
    let left := rationalTickets exactWeight
    let right (i : Fin (n + 1)) := (prepareFloatingTickets words).1.2.1[i]
    seedChance (fun j : Fin (ticketTotal left * ticketTotal right) =>
      ticketDisagrees (drawCoupledTicket left right j.val)) ≤ 1 - l + (n + 1 : ℕ) / (2 : ℝ) ^ p := by
  let r := prepareFloatingTickets words
  let left := rationalTickets exactWeight
  let right (i : Fin (n + 1)) := r.1.2.1[i]
  let S : ℝ := rationalTicketScale exactWeight
  let u : ℝ := (2 : ℝ) ^ r.1.1
  let X : ℝ := ∑ i, (exactWeight i : ℝ)
  let Y : ℝ := (ticketTotal right : ℝ) * u
  have hS : 0 < S := by
    change (0 : ℝ) < (rationalTicketScale exactWeight : ℝ)
    exact_mod_cast Finset.prod_pos (f := fun i : Fin (n + 1) => (exactWeight i).den)
      (fun i _ => (exactWeight i).den_pos)
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨hRows, hTot, hPow, _, _⟩ := prepareFloatingTickets_spec words
  have hRight : ticketTotal right = r.1.2.2 := by rw [ticketTotal_eq, ← hTot]
  have hTicket : (2 : ℝ) ^ p ≤ (ticketTotal right : ℝ) := by
    rw [hRight]
    exact_mod_cast hPow
  have hR : 0 < ticketTotal right := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact (by positivity : 0 < (2 : ℝ) ^ p).trans_le hTicket
  have hGrid (i : Fin (n + 1)) :
      (right i : ℝ) * u ≤ exactWeight i ∧ l * (exactWeight i : ℝ) ≤ (right i : ℝ) * u + u := by
    obtain ⟨hLow, hHigh⟩ := floatingScore_rounds r.1.1 words[i].decode (hRows i).1
    have hs : right i = floatingScore r.1.1 words[i].decode := (hRows i).2
    rw [← hs, add_mul, one_mul] at hHigh
    rw [← hs] at hLow
    exact ⟨hLow.trans (hClose i).2, (hClose i).1.trans hHigh.le⟩
  have hLtotal : (ticketTotal left : ℝ) = S * X := by
    rw [ticketTotal_eq, Nat.cast_sum]
    simp only [left, rationalTickets_exact _ hNonneg, ← mul_sum, S, X]
  have hYX : Y ≤ X := by
    change (ticketTotal right : ℝ) * u ≤ _
    rw [ticketTotal_eq, Nat.cast_sum, sum_mul]
    exact sum_le_sum fun i _ => (hGrid i).1
  have hX : 0 < X := (mul_pos (Nat.cast_pos.mpr hR) hu).trans_le hYX
  have hL : 0 < ticketTotal left := by
    rw [← Nat.cast_pos (α := ℝ), hLtotal]
    exact mul_pos hS hX
  have hYlarge : (2 : ℝ) ^ p * u ≤ X :=
    (mul_le_mul_of_nonneg_right hTicket hu.le).trans hYX
  have hRecovery : l * X ≤ Y + (n + 1 : ℕ) * u := by
    change l * (∑ i, (exactWeight i : ℝ)) ≤ (ticketTotal right : ℝ) * u + _
    rw [mul_sum, ticketTotal_eq, Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ i, ((right i : ℝ) * u + u) := sum_le_sum fun i _ => (hGrid i).2
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBudget : (l - (n + 1 : ℕ) / (2 : ℝ) ^ p) * X ≤ Y := by
    rw [sub_mul]
    have hd : u ≤ X / (2 : ℝ) ^ p := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (n + 1))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hRecovery, hm]
  let κ := l - (n + 1 : ℕ) / (2 : ℝ) ^ p
  have hMass : κ * ((ticketTotal left * ticketTotal right : ℕ) : ℝ) ≤
      (ticketTotal (overlapScores left right) : ℝ) := by
    have hSum : S * Y * (ticketTotal right : ℝ) ≤ (ticketTotal (overlapScores left right) : ℝ) := by
      rw [ticketTotal_eq (overlapScores left right), Nat.cast_sum]
      calc
        _ = ∑ i, (S * ((right i : ℝ) * u)) * (ticketTotal right : ℝ) := by
          simp only [Y, ← sum_mul, ← mul_sum, ← Nat.cast_sum, ← ticketTotal_eq]
        _ ≤ _ := by
          refine sum_le_sum fun i _ => ?_
          simp only [overlapScores, Nat.cast_min, Nat.cast_mul]
          apply le_min
          · have h := mul_le_mul_of_nonneg_left (hGrid i).1 hS.le
            rw [← rationalTickets_exact exactWeight hNonneg i] at h
            exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
          · rw [hLtotal]
            have h := mul_le_mul_of_nonneg_left hYX hS.le
            exact (le_of_eq (by dsimp only [Y]; ring)).trans
              (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    rw [Nat.cast_mul, hLtotal]
    refine le_trans ?_ hSum
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget hS.le)
      (Nat.cast_nonneg (α := ℝ) (ticketTotal right))
    exact (le_of_eq (by ring)).trans h
  apply (drawCoupledTicket_failure_from_mass left right κ hL hR hMass).trans
  dsimp only [κ]
  linarith

theorem coupledTicket_left_mean {n : ℕ} (left right : Fin n → ℕ)
    (hR : 0 < ticketTotal right) (f : Option (Fin n) → ℝ) :
    seedMean (fun t : Fin (ticketTotal left * ticketTotal right) =>
      f (drawCoupledTicket left right t.val).1) =
      (∑ i, (left i : ℝ) * f (some i)) / (ticketTotal left : ℝ) := by
  simp only [seedMean, Fintype.card_fin, drawCoupledTicket_left, Nat.cast_mul]
  field_simp

theorem coupledTicket_right_mean {n : ℕ} (left right : Fin n → ℕ)
    (hL : 0 < ticketTotal left) (f : Option (Fin n) → ℝ) :
    seedMean (fun t : Fin (ticketTotal left * ticketTotal right) =>
      f (drawCoupledTicket left right t.val).2) =
      (∑ i, (right i : ℝ) * f (some i)) / (ticketTotal right : ℝ) := by
  simp only [seedMean, Fintype.card_fin, drawCoupledTicket_right, Nat.cast_mul]
  field_simp

/-- The coupling uses a virtual ticket with the exact marginals and
independent fresh words for the rejection event in the physical sampler.
The rational ticket denominator is absent from the physical sampler. -/
noncomputable def coupleFloatingDraw {n b d : ℕ} (left right : Fin n → ℕ)
    (ticket : Fin (ticketTotal left * ticketTotal right)) (seed : Fin d → Fin (2 ^ b)) :
    Option (Fin n) × Option (Fin n) :=
  let pair := drawCoupledTicket left right ticket.val
  let accepted := (boundedModuloDraw (ticketTotal right)
    (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1
  (pair.1, accepted.elim none (fun _ => pair.2))

/-- The virtual exact coordinate and actual capped word coordinate have
their original laws, as equalities against all continuation payoffs. -/
theorem coupleFloatingDraw_marginals {n b d h : ℕ} (left : Fin n → ℕ) (scores : Vector ℕ n)
    (hCap : n ≤ 2 ^ h) (hL : 0 < ticketTotal left)
    (hR : 0 < ticketTotal (fun i : Fin n => scores[i]))
    (hWidth : ticketTotal (fun i : Fin n => scores[i]) ≤ 2 ^ b)
    (f : Option (Fin n) → ℝ) :
    let right (i : Fin n) := scores[i]
    let Ω := Fin (ticketTotal left * ticketTotal right) × (Fin d → Fin (2 ^ b))
    let sample (s : Ω) := coupleFloatingDraw left right s.1 s.2
    seedMean (fun s : Ω => f (sample s).1) =
      (∑ i, (left i : ℝ) * f (some i)) / (ticketTotal left : ℝ) ∧
    seedMean (fun s : Ω => f (sample s).2) =
      seedMean (fun seed : Fin d → Fin (2 ^ b) =>
        f (drawScoreTree (ScoreTree.install scores h).1
          (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1.1) := by
  let right (i : Fin n) := scores[i]
  let A := Fin (ticketTotal left * ticketTotal right)
  let B := Fin d → Fin (2 ^ b)
  let : Nonempty A := ⟨⟨0, Nat.mul_pos hL hR⟩⟩
  let : Nonempty B := ⟨fun _ => ⟨0, by positivity⟩⟩
  let gate (s : B) := (boundedModuloDraw (ticketTotal right)
    (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (s i))).1
  let reject : ℝ := ((2 ^ b - (2 ^ b / ticketTotal right) * ticketTotal right : ℕ) : ℝ) / (2 ^ b : ℝ)
  constructor
  · change (seedMean fun s : A × B => f (drawCoupledTicket left right s.1.val).1) = _
    rw [seedMean_prod (fun (a : A) (_ : B) => f (drawCoupledTicket left right a.val).1)]
    simp only [seedMean_const]
    exact coupledTicket_left_mean left right hR f
  · change (seedMean fun s : A × B =>
      f ((gate s.2).elim none (fun _ => (drawCoupledTicket left right s.1.val).2))) = _
    rw [seedMean_prod (fun (a : A) (s : B) =>
      f ((gate s).elim none (fun _ => (drawCoupledTicket left right a.val).2)))]
    have hGate (a : A) :
        (seedMean fun s : B => f ((gate s).elim none (fun _ => (drawCoupledTicket left right a.val).2))) =
          (1 - reject ^ d) * f (drawCoupledTicket left right a.val).2 + reject ^ d * f none := by
      let : Nonempty (Fin (ticketTotal right)) := ⟨⟨0, hR⟩⟩
      have hh := boundedModuloDraw_mean (b := b) (ticketTotal right) hR hWidth d
        (fun j => f (j.elim none (fun _ => (drawCoupledTicket left right a.val).2)))
      simpa only [gate, reject, Option.elim_some, Option.elim_none, seedMean_const] using hh
    rw [show (fun a : A => seedMean fun s : B =>
      f ((gate s).elim none (fun _ => (drawCoupledTicket left right a.val).2))) = _ from funext hGate]
    rw [seedMean_add, seedMean_mul, seedMean_const, coupledTicket_right_mean _ _ hL f]
    let tree := (ScoreTree.install scores h).1
    have hTotal : tree.total = ticketTotal right := (ScoreTree.install_total scores h hCap).trans
      (ticketTotal_eq right).symm
    have hCons : tree.consistent := (ScoreTree.install_shape scores h).1
    rw [drawScoreTree_mean tree hCons (hTotal ▸ hR) (hTotal ▸ hWidth) d f,
      ScoreTree.install_weighted scores h hCap f, hTotal, mul_div_assoc]

/-- Bounded rejection adds at most one failure event to the overlap loss
of every choice made at a matched prefix. -/
theorem coupledFloatingDraw_failure {p q n b d : ℕ}
    (words : Vector (PackedConductance p q) (n + 1)) (exactWeight : Fin (n + 1) → ℚ) (l : ℝ)
    (hNonneg : ∀ i, 0 ≤ exactWeight i)
    (hClose : ∀ i : Fin (n + 1), l * (exactWeight i : ℝ) ≤ words[i].decode.value ∧
      words[i].decode.value ≤ (exactWeight i : ℝ)) :
    let left := rationalTickets exactWeight
    let right (i : Fin (n + 1)) := (prepareFloatingTickets words).1.2.1[i]
    0 < ticketTotal left → 0 < ticketTotal right → ticketTotal right ≤ 2 ^ b →
    seedChance (fun z : Fin (ticketTotal left * ticketTotal right) × (Fin d → Fin (2 ^ b)) =>
      ticketDisagrees (coupleFloatingDraw left right z.1 z.2)) ≤
        1 - l + (n + 1 : ℕ) / (2 : ℝ) ^ p + (1 / 2 : ℝ) ^ d := by
  let left := rationalTickets exactWeight
  let right (i : Fin (n + 1)) := (prepareFloatingTickets words).1.2.1[i]
  change (0 < ticketTotal left) → (0 < ticketTotal right) → (ticketTotal right ≤ 2 ^ b) →
    seedChance (fun z : Fin (ticketTotal left * ticketTotal right) × (Fin d → Fin (2 ^ b)) =>
      ticketDisagrees (coupleFloatingDraw left right z.1 z.2)) ≤ _
  intro hL hR hWidth
  let A := Fin (ticketTotal left * ticketTotal right)
  let B := Fin d → Fin (2 ^ b)
  let : Nonempty A := ⟨⟨0, Nat.mul_pos hL hR⟩⟩
  let : Nonempty B := ⟨fun _ => ⟨0, by positivity⟩⟩
  let mismatch (a : A) := ticketDisagrees (drawCoupledTicket left right a.val)
  let rejected (s : B) := (boundedModuloDraw (ticketTotal right)
    (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (s i))).1 = none
  have hContain (z : A × B) (hBad : ticketDisagrees (coupleFloatingDraw left right z.1 z.2)) :
      mismatch z.1 ∨ rejected z.2 := by
    by_cases h : rejected z.2
    · exact Or.inr h
    · left
      unfold rejected at h
      cases hResult : (boundedModuloDraw (ticketTotal right)
        (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (z.2 i))).1 with
      | none => exact (h hResult).elim
      | some t => simpa only [coupleFloatingDraw, hResult, Option.elim_some, mismatch] using hBad
  have hMiss : seedChance (fun z : A × B => mismatch z.1) = seedChance mismatch := by
    classical
    unfold seedChance
    rw [seedMean_prod (fun (a : A) (_ : B) =>
      @ite ℝ (mismatch a) (Classical.propDecidable _) 1 0)]
    simp only [seedMean_const]
  have hReject : seedChance (fun z : A × B => rejected z.2) = seedChance rejected := by
    classical
    unfold seedChance
    rw [seedMean_prod (fun (_ : A) (s : B) =>
      @ite ℝ (rejected s) (Classical.propDecidable _) 1 0), seedMean_const]
  refine (seedChance_mono hContain).trans ((seedChance_or _ _).trans ?_)
  rw [hMiss, hReject]
  exact add_le_add (floatingTicket_disagreement words exactWeight l hNonneg hClose)
    (boundedModuloDraw_failure (b := b) (ticketTotal right) hR hWidth d)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
