module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteWordRejection
import Mathlib.Logic.Equiv.Fin.Basic

/-!

# Accepted output law of the actual bounded word draw
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {b : ℕ}

/-- Inspect exactly the unsigned word used by the bounded rejection loop. -/
def inspectTicket (bound : ℕ) (word : Fin (2 ^ b)) : Option (Fin bound) :=
  if h : word.val < bound then some ⟨word.val, h⟩ else none

/-- The direct inspection splits all equiprobable words into the accepted
interval and its rejected suffix. -/
theorem inspectTicket_mean (bound : ℕ) (hb : bound ≤ 2 ^ b)
    (f : Option (Fin bound) → ℝ) :
    seedMean (fun word : Fin (2 ^ b) => f (inspectTicket bound word)) =
      ((∑ i, f (some i)) + ((2 ^ b - bound : ℕ) : ℝ) * f none) / (2 ^ b : ℝ) := by
  let N : ℕ := 2 ^ b
  have hPart : bound + (N - bound) = N := Nat.add_sub_of_le hb
  let e : Fin bound ⊕ Fin (N - bound) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr hPart)
  have hAccept (i : Fin bound) : inspectTicket bound (e (.inl i)) = some i := by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, inspectTicket, i.isLt, ↓reduceDIte]
  have hReject (i : Fin (N - bound)) : inspectTicket bound (e (.inr i)) = none := by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, inspectTicket, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceDIte]
  unfold seedMean
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp only [hAccept, hReject, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, N]

/-- The actual bounded loop replaces rejection at the head by the tail
outcome. This identity preserves which word was used to form the output. -/
theorem boundedDraw_cons_word (bound : ℕ) (word : Fin (2 ^ b)) (tail : List (BitVec b)) :
    (boundedDraw bound ((BitVec.equivFin (m := b)).symm word :: tail)).1 =
      (inspectTicket bound word).orElse (fun _ => (boundedDraw bound tail).1) := by
  have hv : ((BitVec.equivFin (m := b)).symm word).toNat = word.val := rfl
  by_cases h : word.val < bound <;> simp [boundedDraw, inspectTicket, hv, h]

/-- Each accepted ticket gets the same mass after a fixed finite number of
attempts. The missing mass is exactly the probability that all words fail.
This applies to arbitrary payoffs, so it also transports subsequent events. -/
theorem boundedDraw_mean (bound : ℕ) (hPos : 0 < bound) (hb : bound ≤ 2 ^ b)
    (d : ℕ) (f : Option (Fin bound) → ℝ) :
    let ρ : ℝ := ((2 ^ b - bound : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedMean (fun seed : Fin d → Fin (2 ^ b) =>
      f (boundedDraw bound (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))).1) =
      (1 - ρ ^ d) * seedMean (fun i => f (some i)) + ρ ^ d * f none := by
  let N : ℕ := 2 ^ b
  let ρ := ((N - bound : ℕ) : ℝ) / (N : ℝ)
  let μ := seedMean (fun i : Fin bound => f (some i))
  let word := (BitVec.equivFin (m := b)).symm
  let : Nonempty (Fin N) := ⟨⟨0, by dsimp [N]; positivity⟩⟩
  have hN : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  have hBound : (bound : ℝ) ≠ 0 := by positivity
  have hPower : (N : ℝ) = (2 : ℝ) ^ b := by simp [N]
  have hc : (∑ i : Fin bound, f (some i)) / (N : ℝ) = (1 - ρ) * μ := by
    have hCast : ((N - bound : ℕ) : ℝ) = (N : ℝ) - (bound : ℝ) := Nat.cast_sub hb
    unfold μ ρ seedMean
    rw [Fintype.card_fin, hCast]
    field_simp
    ring
  dsimp only
  rw [← hPower]
  change seedMean (fun seed : Fin d → Fin N =>
    f (boundedDraw bound (List.ofFn fun i => word (seed i))).1) =
      (1 - ρ ^ d) * μ + ρ ^ d * f none
  induction d with
  | zero => simp [boundedDraw, seedMean_const]
  | succ d ih =>
    let e : ((Fin d → Fin N) × Fin N) ≃ (Fin (d + 1) → Fin N) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Fin N))
    rw [← seedMean_equiv e, seedMean_prod (fun tail head =>
      f (boundedDraw bound (List.ofFn fun i => word (e (tail, head) i))).1)]
    have hStep (tail : Fin d → Fin N) :
        seedMean (fun head : Fin N =>
          f (boundedDraw bound (List.ofFn fun i => word (e (tail, head) i))).1) =
        (1 - ρ) * μ + ρ * f (boundedDraw bound (List.ofFn fun i => word (tail i))).1 := by
      let rest := (boundedDraw bound (List.ofFn fun i => word (tail i))).1
      have hMean := inspectTicket_mean (b := b) bound hb (fun res => f (res.orElse (fun _ => rest)))
      simp only [Option.orElse_some, Option.orElse_none] at hMean
      have hTape (head : Fin N) :
          (List.ofFn fun i => word (e (tail, head) i)) =
            word head :: List.ofFn (fun i => word (tail i)) := by
        rw [List.ofFn_succ]
        rfl
      have hRow (head : Fin N) :
          f (boundedDraw bound (List.ofFn fun i => word (e (tail, head) i))).1 =
            f ((inspectTicket bound head).orElse (fun _ => rest)) := by
        rw [hTape]
        exact congrArg f (boundedDraw_cons_word bound head _)
      rw [congrArg seedMean (funext hRow)]
      change seedMean (fun head : Fin N => f ((inspectTicket bound head).orElse (fun _ => rest))) = _
      rw [hMean, ← hPower]
      rw [add_div, hc, mul_div_right_comm]
    simp_rw [hStep]
    rw [seedMean_add, seedMean_const, seedMean_mul, ih, pow_succ]
    ring

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
