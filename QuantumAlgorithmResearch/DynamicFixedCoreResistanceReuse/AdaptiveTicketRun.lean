module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability

/-!

# Adaptive exact and bounded-word ticket laws
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- The finite sample range of a transition may be a function of all
previous choices. This models the law, independently of how the word
sampler implements that law. -/
structure UniformKernel (S : Type) where
  count : S → ℕ
  positive : ∀ s, 0 < count s
  next : (s : S) → Fin (count s) → S

namespace UniformKernel

variable {S A : Type}

noncomputable def stepMean (K : UniformKernel S) (s : S) (f : S → ℝ) : ℝ :=
  seedMean (fun j => f (K.next s j))

noncomputable def runMean (K : UniformKernel S) (f : S → ℝ) : ℕ → S → ℝ
  | 0, s => f s
  | d + 1, s => K.stepMean s (K.runMean f d)

noncomputable def failureIndicator (good : S → Prop) (s : S) : ℝ := by
  classical
  exact if good s then 0 else 1

noncomputable def badChance (K : UniformKernel S) (good : S → Prop) (d : ℕ) (s : S) : ℝ :=
  K.runMean (failureIndicator good) d s

/-- Uniform averaging over a nonempty branch set preserves constants. -/
theorem stepMean_const (K : UniformKernel S) (s : S) (a : ℝ) :
    K.stepMean s (fun _ => a) = a := by
  let : Nonempty (Fin (K.count s)) := ⟨⟨0, K.positive s⟩⟩
  exact seedMean_const a

theorem stepMean_mono (K : UniformKernel S) (s : S) {f g : S → ℝ} (h : ∀ a, f a ≤ g a) :
    K.stepMean s f ≤ K.stepMean s g :=
  seedMean_mono fun j => h (K.next s j)

theorem stepMean_add (K : UniformKernel S) (s : S) (f g : S → ℝ) :
    K.stepMean s (fun a => f a + g a) = K.stepMean s f + K.stepMean s g :=
  seedMean_add _ _

/-- Bounded terminal payoffs remain bounded through every dependent
branch, including rejected paths. -/
theorem runMean_le (K : UniformKernel S) (f : S → ℝ) (cap : ℝ) (hF : ∀ s, f s ≤ cap)
    (d : ℕ) (s : S) : K.runMean f d s ≤ cap := by
  induction d generalizing s with
  | zero => exact hF s
  | succ d ih =>
    change K.stepMean s (K.runMean f d) ≤ _
    rw [← K.stepMean_const s cap]
    exact K.stepMean_mono s ih

/-- Bound the first loss of agreement by a union bound over the actual
adaptive choices. The local estimates are needed only while the two runs
still agree. In particular no successful-state estimate is used after a
ticket rejection. -/
theorem badChance_le (K : UniformKernel S) (good : S → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hLocal : ∀ s, good s → K.badChance good 1 s ≤ δ) (d : ℕ) (s : S) (hs : good s) :
    K.badChance good d s ≤ (d : ℝ) * δ := by
  induction d generalizing s with
  | zero => simp [badChance, runMean, failureIndicator, hs]
  | succ d ih =>
    change K.stepMean s (K.runMean (failureIndicator good) d) ≤ _
    have hEach (a : S) : K.badChance good d a ≤ failureIndicator good a + (d : ℝ) * δ := by
      by_cases ha : good a
      · simpa [failureIndicator, ha] using ih a ha
      · have hAll (x : S) : failureIndicator good x ≤ 1 := by
          unfold failureIndicator
          split <;> norm_num
        simp only [failureIndicator, ha, ↓reduceIte]
        exact (K.runMean_le _ 1 hAll d a).trans (le_add_of_nonneg_right (by positivity))
    refine (K.stepMean_mono s hEach).trans ?_
    rw [K.stepMean_add, K.stepMean_const, Nat.cast_succ, add_mul, one_mul]
    have h := hLocal s hs
    change K.stepMean s (failureIndicator good) ≤ δ at h
    linarith only [h]

/-- A projected joint transition has the supplied marginal at all
prefixes if it has the marginal for arbitrary payoffs at each step.
This transports the law through outcome-dependent changes in both
the set of eligible pivots and the number of available tickets. -/
theorem runMean_marginal (joint : UniformKernel S) (marginal : UniformKernel A)
    (project : S → A) (hStep : ∀ s f, joint.stepMean s (f ∘ project) = marginal.stepMean (project s) f)
    (f : A → ℝ) (d : ℕ) (s : S) :
    joint.runMean (f ∘ project) d s = marginal.runMean f d (project s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    change joint.stepMean s (joint.runMean (f ∘ project) d) =
      marginal.stepMean (project s) (marginal.runMean f d)
    rw [show joint.runMean (f ∘ project) d = (marginal.runMean f d) ∘ project from funext ih]
    exact hStep s _

end UniformKernel
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
