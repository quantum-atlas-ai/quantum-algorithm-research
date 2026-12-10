module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.SingularWeights
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The error of the executed gate words is bounded by the sum of their actual
operator differences. The same bound controls probabilities of measured events.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.Synthesis

open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluate a finite word as sequential continuous operators. -/
def run (gates : List (E →L[ℂ] E)) : E →L[ℂ] E :=
  match gates with
  | [] => ContinuousLinearMap.id ℂ E
  | g::rest => (run rest).comp g

theorem run_append (before after : List (E →L[ℂ] E)) (x : E) :
    run (before++after) x = run after (run before x) := by
  induction before generalizing x with
  | nil => rfl
  | cons gate before ih => exact ih (gate x)

theorem run_norm (gates : List (E →L[ℂ] E))
    (contract : ∀ gate ∈ gates, ‖gate‖ ≤ 1) (x : E) :
    ‖run gates x‖ ≤ ‖x‖ := by
  induction gates generalizing x with
  | nil => exact le_rfl
  | cons gate rest ih =>
    refine (ih (fun a ha => contract a (List.mem_cons_of_mem _ ha)) (gate x)).trans ?_
    calc
      ‖gate x‖ ≤ ‖gate‖ * ‖x‖ := gate.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (contract gate (by simp)) (norm_nonneg _)
      _ = _ := one_mul _

/-- A logical operation and the actual gate word implementing it. -/
structure Block where
  ideal : E →L[ℂ] E
  word : List (E →L[ℂ] E)

/-- Synthesis error is measured between the two interpreted operators. -/
def Block.error (b : Block (E := E)) : ℝ :=
  ‖run b.word-b.ideal‖

/-- Error bound for the complete emitted program, including every gate of
    every substituted word. -/
theorem bound (tape : List (Block (E := E))) (x : E)
    (ideal : ∀ b ∈ tape, ‖b.ideal‖ ≤ 1)
    (physical : ∀ b ∈ tape, ∀ g ∈ b.word, ‖g‖ ≤ 1) :
    ‖run (tape.flatMap Block.word) x - run (tape.map Block.ideal) x‖ ≤
      (tape.map Block.error).sum * ‖x‖ := by
  induction tape generalizing x with
  | nil => simp [run]
  | cons b tape ih =>
    have hb : b ∈ b::tape := by simp
    have hi := ideal b hb
    have him (y : E) : ‖b.ideal y‖ ≤ ‖y‖ := by
      simpa only [one_mul] using
        (b.ideal.le_opNorm y).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg y))
    have hp (g : E →L[ℂ] E) (hg : g ∈ tape.flatMap Block.word) : ‖g‖ ≤ 1 := by
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hg
      exact physical a (List.mem_cons_of_mem _ ha) g hm
    have hind := ih (b.ideal x) (fun a ha => ideal a (List.mem_cons_of_mem _ ha))
      (fun a ha => physical a (List.mem_cons_of_mem _ ha))
    have hsum : 0 ≤ (tape.map Block.error).sum := by
      exact List.sum_nonneg fun a ha => by
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
        exact norm_nonneg _
    let u := run (tape.flatMap Block.word)
    let v := run (tape.map Block.ideal)
    let a := run b.word x
    let z := b.ideal x
    simp only [List.flatMap_cons, run_append, List.map_cons, List.sum_cons]
    change ‖u a-v z‖ ≤ (b.error+(tape.map Block.error).sum)*‖x‖
    have ht : u a-v z = u (a-z)+(u z-v z) := by rw [map_sub]; abel
    have hl : ‖a-z‖ ≤ b.error*‖x‖ := (run b.word - b.ideal).le_opNorm x
    rw [ht, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((run_norm _ hp (a-z)).trans hl)
      (hind.trans (mul_le_mul_of_nonneg_left (him x) hsum)))

/-- The computational-basis projection onto the outcomes in one event. -/
def project {A : Type*} (event : A → Bool) (x : EuclideanSpace ℂ A) :
    EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun a => if event a then x a else 0)

theorem project_sub {A : Type*} (event : A → Bool) (x y : EuclideanSpace ℂ A) :
    project event (x-y) = project event x-project event y := by
  apply (WithLp.linearEquiv 2 ℂ (A → ℂ)).injective
  funext a
  change (if event a then x a-y a else 0) =
    (if event a then x a else 0)-(if event a then y a else 0)
  cases event a <;> simp

theorem project_norm {A : Type*} [Fintype A] (event : A → Bool) (x : EuclideanSpace ℂ A) :
    ‖project event x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  change ‖if event a then x a else 0‖^2 ≤ ‖x a‖^2
  cases event a <;> simp

/-- The Born probability on the same accepted array of output labels. -/
def chance {A : Type*} [Fintype A] (event : A → Bool) (x : EuclideanSpace ℂ A) : ℝ :=
  ‖project event x‖^2

theorem chance_eq_sum {A : Type*} [Fintype A] (event : A → Bool)
    (x : EuclideanSpace ℂ A) :
    chance event x = ∑ a, if event a then Complex.normSq (x a) else 0 := by
  rw [chance, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ‖if event a then x a else 0‖^2 = _
  cases event a <;> simp [Complex.normSq_eq_norm_sq]

/-- Converting an actual state error to the error of the observed decision. -/
theorem chance_bound {A : Type*} [Fintype A] (event : A → Bool) (x y : EuclideanSpace ℂ A)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |chance event x-chance event y| ≤ 2*‖x-y‖ := by
  let a := ‖project event x‖
  let b := ‖project event y‖
  have ha : a ≤ 1 := (project_norm _ _).trans hx
  have hb : b ≤ 1 := (project_norm _ _).trans hy
  have hpos : 0 ≤ a+b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : |a-b| ≤ ‖x-y‖ := by
    have h := abs_norm_sub_norm_le (project event x) (project event y)
    rw [← project_sub] at h
    exact h.trans (project_norm _ _)
  change |a^2-b^2| ≤ _
  rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul, abs_of_nonneg hpos]
  calc
    _ ≤ ‖x-y‖*(a+b) := mul_le_mul_of_nonneg_right hd hpos
    _ ≤ ‖x-y‖*2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The error budget is evaluated from the actual physical gate words. -/
theorem observed_bound {A : Type*} [Fintype A]
    (tape : List (Block (E := EuclideanSpace ℂ A))) (x : EuclideanSpace ℂ A)
    (event : A → Bool) (hx : ‖x‖ ≤ 1)
    (ideal : ∀ b ∈ tape, ‖b.ideal‖ ≤ 1)
    (physical : ∀ b ∈ tape, ∀ g ∈ b.word, ‖g‖ ≤ 1) :
    |chance event (run (tape.flatMap Block.word) x)-
      chance event (run (tape.map Block.ideal) x)| ≤
      2*(tape.map Block.error).sum := by
  have hp (g : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)
      (hg : g ∈ tape.flatMap Block.word) : ‖g‖ ≤ 1 := by
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hg
    exact physical a ha g hm
  have hi (g : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)
      (hg : g ∈ tape.map Block.ideal) : ‖g‖ ≤ 1 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact ideal a ha
  have hn : 0 ≤ (tape.map Block.error).sum := by
    exact List.sum_nonneg fun a ha => by
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
      exact norm_nonneg _
  exact (chance_bound event _ _ ((run_norm _ hp _).trans hx) ((run_norm _ hi _).trans hx)).trans
    (mul_le_mul_of_nonneg_left ((bound tape x ideal physical).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hn)) (by norm_num))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A clean-input block compares a physical gate word with an ideal
    operator on a smaller register. -/
structure CleanBlock where
  ideal : E →L[ℂ] E
  word : List (F →L[ℂ] F)

/-- Approximate leaking blocks are tested only on the clean input
    subspace, but their errors are measured in the entire register. -/
def CleanBlock.error (embed : E →L[ℂ] F) (b : CleanBlock (E := E) (F := F)) : ℝ :=
  ‖(run b.word).comp embed-embed.comp b.ideal‖

/-- Prior physical leakage is allowed. The telescope contracts the
    current discrepancy and evaluates the next local error on the
    ideal clean trajectory. -/
theorem clean_bound (embed : E →L[ℂ] F) (tape : List (CleanBlock (E := E) (F := F))) (x : E)
    (ideal : ∀ b ∈ tape, ‖b.ideal‖ ≤ 1)
    (native : ∀ b ∈ tape, ∀ g ∈ b.word, ‖g‖ ≤ 1) :
    ‖run (tape.flatMap CleanBlock.word) (embed x)-
      embed (run (tape.map CleanBlock.ideal) x)‖ ≤
        (tape.map (CleanBlock.error embed)).sum*‖x‖ := by
  induction tape generalizing x with
  | nil => simp [run]
  | cons b tape ih =>
    have hb : b ∈ b::tape := by simp
    have hb₀ : ‖b.ideal x‖ ≤ ‖x‖ := (b.ideal.le_opNorm x).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ideal b hb) (norm_nonneg x))
    have hb₁ : ‖run b.word (embed x)-embed (b.ideal x)‖ ≤ b.error embed*‖x‖ :=
      ((run b.word).comp embed-embed.comp b.ideal).le_opNorm x
    have hn (g : F →L[ℂ] F) (hg : g ∈ tape.flatMap CleanBlock.word) : ‖g‖ ≤ 1 := by
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hg
      exact native a (List.mem_cons_of_mem _ ha) g hm
    have he : 0 ≤ (tape.map (CleanBlock.error embed)).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        exact norm_nonneg _
    let T := run (tape.flatMap CleanBlock.word)
    let z := embed (b.ideal x)
    let y := run b.word (embed x)
    let t := embed (run (tape.map CleanBlock.ideal) (b.ideal x))
    have h := ih (b.ideal x) (fun a ha => ideal a (List.mem_cons_of_mem _ ha))
      (fun a ha => native a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons,run_append,List.map_cons,List.sum_cons,run,ContinuousLinearMap.comp_apply]
    change ‖T y-t‖ ≤ (b.error embed+(tape.map (CleanBlock.error embed)).sum)*‖x‖
    have hsum : T y-t = T (y-z)+(T z-t) := by rw [map_sub]; abel
    rw [hsum,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((run_norm _ hn (y-z)).trans hb₁)
      (h.trans (mul_le_mul_of_nonneg_left hb₀ he)))

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.Synthesis
