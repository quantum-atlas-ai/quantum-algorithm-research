module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.AdaptiveTicketRun
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingTicketCoupling
import Mathlib.Data.Fintype.EquivFin

/-!

# Whole schedules of state-dependent floating ticket draws
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- A nonempty incidence list at the current pivot. Its length can change
after each elimination. The exact weights are used only to specify the
coupling, while the packed weights determine the physical ticket table. -/
structure FloatingStar (p q : ℕ) where
  degreeTail : ℕ
  exactWeight : Fin (degreeTail + 1) → ℚ
  words : Vector (PackedConductance p q) (degreeTail + 1)
  exactPositive : 0 < ticketTotal (rationalTickets exactWeight)

namespace FloatingStar

variable {p q : ℕ}

abbrev Index (star : FloatingStar p q) := Fin (star.degreeTail + 1)

def leftScores (star : FloatingStar p q) : star.Index → ℕ :=
  rationalTickets star.exactWeight

def rightScores (star : FloatingStar p q) (i : star.Index) : ℕ :=
  (prepareFloatingTickets star.words).1.2.1[i]

theorem rightScores_pos (star : FloatingStar p q) : 0 < ticketTotal star.rightScores := by
  have h := prepareFloatingTickets_spec star.words
  have hTot : ticketTotal star.rightScores = (prepareFloatingTickets star.words).1.2.2 :=
    (ticketTotal_eq _).trans h.2.1.symm
  rw [hTot]
  exact (by positivity : 0 < 2 ^ p).trans_le h.2.2.1

def Choice (star : FloatingStar p q) (b d : ℕ) :=
  Fin (ticketTotal star.leftScores * ticketTotal star.rightScores) × (Fin d → Fin (2 ^ b))

instance (star : FloatingStar p q) (b d : ℕ) : Fintype (star.Choice b d) :=
  inferInstanceAs (Fintype (_ × _))

instance (star : FloatingStar p q) (b d : ℕ) : Nonempty (star.Choice b d) :=
  ⟨⟨⟨0, Nat.mul_pos star.exactPositive star.rightScores_pos⟩, fun _ => ⟨0, by positivity⟩⟩⟩

/-- The joint law uses a fresh pair of finite choices at each request.
Its second component has the same law as the literal score-tree draw. -/
noncomputable def choose {b d : ℕ} (star : FloatingStar p q) (seed : star.Choice b d) :
    Option star.Index × Option star.Index :=
  coupleFloatingDraw star.leftScores star.rightScores seed.1 seed.2

end FloatingStar

variable {S : Type} {p q b d : ℕ}

/-- Execute a dependent joint experiment. The next prepared star is
computed from the preceding state rather than chosen in advance. -/
noncomputable def floatingSchedule
    (star : S → FloatingStar p q)
    (advance : (s : S) → (Option (star s).Index × Option (star s).Index) → S) :
    UniformKernel S where
  count s := Fintype.card ((star s).Choice b d)
  positive _ := Fintype.card_pos
  next s j := advance s ((star s).choose ((Fintype.equivFin ((star s).Choice b d)).symm j))

/-- Compare the law of the entire finite-word selection schedule to its
exact-weight counterpart. A structural invariant must be preserved by
matching selections. The local disagreement budget is proved from the
precisions and maximum input Star size. -/
theorem floatingSchedule_failure
    (star : S → FloatingStar p q)
    (advance : (s : S) → (Option (star s).Index × Option (star s).Index) → S)
    (good : S → Prop) (initial : S) (hInitial : good initial) (steps M : ℕ) (l : ℝ) (hl : l ≤ 1)
    (hSize : ∀ s, good s → (star s).degreeTail + 1 ≤ M)
    (hWidth : ∀ s, good s → ticketTotal (star s).rightScores ≤ 2 ^ b)
    (hNonneg : ∀ s, good s → ∀ i, 0 ≤ (star s).exactWeight i)
    (hClose : ∀ s, good s → ∀ i : (star s).Index,
      l * ((star s).exactWeight i : ℝ) ≤ (star s).words[i].decode.value ∧
        (star s).words[i].decode.value ≤ ((star s).exactWeight i : ℝ))
    (hAgree : ∀ s, good s → ∀ pair, pair.1 = pair.2 → good (advance s pair)) :
    (floatingSchedule (b := b) (d := d) star advance).badChance good steps initial ≤
      (steps : ℝ) * (1 - l + (M : ℝ) / (2 : ℝ) ^ p + (1 / 2 : ℝ) ^ d) := by
  let K := floatingSchedule (b := b) (d := d) star advance
  let δ := 1 - l + (M : ℝ) / (2 : ℝ) ^ p + (1 / 2 : ℝ) ^ d
  have hδ : 0 ≤ δ :=
    add_nonneg (add_nonneg (sub_nonneg.mpr hl) (by positivity)) (by positivity)
  apply K.badChance_le good δ hδ _ steps initial hInitial
  intro s hs
  let t := star s
  let Ω := t.Choice b d
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  have hStep : K.badChance good 1 s =
      seedMean (fun seed : Ω => UniformKernel.failureIndicator good (advance s (t.choose seed))) := by
    change (seedMean fun j : Fin (Fintype.card Ω) =>
      UniformKernel.failureIndicator good (advance s (t.choose (e.symm j)))) = _
    rw [← seedMean_equiv e]
    simp only [Equiv.symm_apply_apply]
  rw [hStep]
  have hAgree' (seed : Ω) :
      UniformKernel.failureIndicator good (advance s (t.choose seed)) ≤
        UniformKernel.failureIndicator (fun pair : Option t.Index × Option t.Index => pair.1 = pair.2)
          (t.choose seed) := by
    by_cases h : (t.choose seed).1 = (t.choose seed).2
    · simp [UniformKernel.failureIndicator, h, hAgree s hs _ h]
    · simp only [UniformKernel.failureIndicator, h, ↓reduceIte]
      split <;> norm_num
  refine (seedMean_mono hAgree').trans ?_
  have hLaw := coupledFloatingDraw_failure (b := b) (d := d) t.words t.exactWeight l
    (hNonneg s hs) (hClose s hs) t.exactPositive t.rightScores_pos (hWidth s hs)
  refine le_trans ?_ (hLaw.trans ?_)
  · apply le_of_eq
    unfold seedChance
    apply congrArg seedMean
    funext a
    change (@ite ℝ ((t.choose a).1 = (t.choose a).2) (Classical.propDecidable _) 0 1) =
      @ite ℝ (¬(t.choose a).1 = (t.choose a).2) (Classical.propDecidable _) 1 0
    by_cases hh : (t.choose a).1 = (t.choose a).2 <;> simp [hh]
  · have hN : ((t.degreeTail + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hSize s hs
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hN (by positivity))) le_rfl

/-- The rounding loss along a path of harmonic updates grows at most
linearly with the number of updates, at fixed mantissa width. -/
theorem tape_rounding_loss {p : ℕ} (hp : 2 ≤ p) (updates : ℕ) :
    1 - ConductanceFloat.retention p ^ updates ≤ (2 * (updates : ℝ)) / (2 : ℝ) ^ p := by
  let ρ := ConductanceFloat.retention p
  let u := (2 : ℝ) / (2 : ℝ) ^ p
  have hρ : 0 ≤ ρ := (ConductanceFloat.retention_pos hp).le
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hρu : 1 - ρ = u := by dsimp [ρ, u, ConductanceFloat.retention]; ring
  have hρ₁ : ρ ≤ 1 := by linarith only [hρu, hu]
  change 1 - ρ ^ updates ≤ _
  induction updates with
  | zero => simp
  | succ j ih =>
    have hPow : ρ ^ j ≤ 1 := pow_le_one₀ hρ hρ₁
    have hNew := mul_le_mul_of_nonneg_right hPow hu
    rw [pow_succ, Nat.cast_succ]
    have hStep : 1 - ρ ^ j * ρ = (1 - ρ ^ j) + ρ ^ j * u := by rw [← hρu]; ring
    rw [hStep, show 2 * ((j : ℝ) + 1) / (2 : ℝ) ^ p = (2 * (j : ℝ)) / (2 : ℝ) ^ p + u by
      dsimp [u]
      ring]
    exact add_le_add ih (hNew.trans_eq (one_mul _))

/-- Choose the common mantissa and rejection budgets before fixing any
graph state. The same bound applies to all agreed states of up to the
reserved star size and number of harmonic operations. -/
theorem floatingSchedule_uniform_precision
    (star : S → FloatingStar p q)
    (advance : (s : S) → (Option (star s).Index × Option (star s).Index) → S)
    (good : S → Prop) (initial : S) (hInitial : good initial) (steps M updates : ℕ) (hp : 2 ≤ p)
    (hSize : ∀ s, good s → (star s).degreeTail + 1 ≤ M)
    (hWidth : ∀ s, good s → ticketTotal (star s).rightScores ≤ 2 ^ b)
    (hNonneg : ∀ s, good s → ∀ i, 0 ≤ (star s).exactWeight i)
    (hClose : ∀ s, good s → ∀ i : (star s).Index,
      ConductanceFloat.retention p ^ updates * ((star s).exactWeight i : ℝ) ≤ (star s).words[i].decode.value ∧
        (star s).words[i].decode.value ≤ ((star s).exactWeight i : ℝ))
    (hAgree : ∀ s, good s → ∀ choice, choice.1 = choice.2 → good (advance s choice)) :
    (floatingSchedule (b := b) (d := d) star advance).badChance good steps initial ≤
      (steps : ℝ) * ((2 * (updates : ℝ) + M) / (2 : ℝ) ^ p + (1 / 2 : ℝ) ^ d) := by
  let ρ := ConductanceFloat.retention p
  have hρ : ρ ^ updates ≤ 1 :=
    pow_le_one₀ (ConductanceFloat.retention_pos hp).le (sub_le_self _ (by positivity))
  refine (floatingSchedule_failure (b := b) (d := d) star advance good initial hInitial steps M
    (ρ ^ updates) hρ hSize hWidth hNonneg hClose hAgree).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [add_div]
  exact add_le_add (add_le_add (tape_rounding_loss hp updates) le_rfl) le_rfl

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
