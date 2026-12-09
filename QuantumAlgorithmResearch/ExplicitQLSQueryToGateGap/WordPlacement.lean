module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BooleanSynthesis

/-!

Wire placement preserves the action on each named subsystem and leaves
all other wires untouched.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.WordPlacement

open BooleanSynthesis

/-- Place a primitive gate by renaming its control and target wires. -/
@[inline] def rename {W V : Type} (place : W → V) : Gate W → Gate V
  | .x t => .x (place t)
  | .cnot c t => .cnot (place c) (place t)
  | .toffoli a b t => .toffoli (place a) (place b) (place t)

private theorem rename_step {W V : Type} [DecidableEq W] [DecidableEq V]
    (place : W → V) (hp : Function.Injective place) (g : Gate W) (s : V → Bool) :
    step (rename place g) s ∘ place = step g (s ∘ place) := by
  have he (a b : W) : place a = place b ↔ a = b := hp.eq_iff
  have hupdate (t : W) (b : Bool) :
      Function.update s (place t) b ∘ place = Function.update (s ∘ place) t b := by
    funext q
    by_cases hq : q = t
    · subst q
      simp
    · simp [Function.comp_apply, Function.update_of_ne hq, Function.update_of_ne (fun h => hq (hp h))]
  cases g with
  | x t => exact hupdate t _
  | cnot c t =>
    by_cases h : c = t <;> simp [rename, step, he, h, hupdate]
  | toffoli a b t =>
    by_cases h : a = t <;> by_cases h' : b = t <;> simp [rename, step, he, h, h', hupdate]

/-- Executing a fixed word on embedded wires agrees with its local action. -/
theorem rename_run {W V : Type} [DecidableEq W] [DecidableEq V]
    (place : W → V) (hp : Function.Injective place) (word : List (Gate W)) (s : V → Bool) :
    run (word.map (rename place)) s ∘ place = run word (s ∘ place) := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    change run (word.map (rename place)) (step (rename place g) s) ∘ place =
      run word (step g (s ∘ place))
    rw [ih, rename_step place hp]

private theorem rename_step_frame {W V : Type} [DecidableEq V]
    (place : W → V) (g : Gate W) (s : V → Bool) (q : V) (h : ∀ w, q ≠ place w) :
    step (rename place g) s q = s q := by
  cases g with
  | x t => exact Function.update_of_ne (h t) _ _
  | cnot c t =>
    simp only [rename, step]
    split
    · rfl
    · exact Function.update_of_ne (h t) _ _
  | toffoli a b t =>
    simp only [rename, step]
    split
    · rfl
    · exact Function.update_of_ne (h t) _ _

/-- Gates on embedded wires preserve every wire outside the embedding. -/
theorem rename_frame {W V : Type} [DecidableEq V]
    (place : W → V) (word : List (Gate W)) (s : V → Bool) (q : V) (h : ∀ w, q ≠ place w) :
    run (word.map (rename place)) s q = s q := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    change run (word.map (rename place)) (step (rename place g) s) q = _
    rw [ih, rename_step_frame _ _ _ _ h]

end ExplicitQLS.WordPlacement
