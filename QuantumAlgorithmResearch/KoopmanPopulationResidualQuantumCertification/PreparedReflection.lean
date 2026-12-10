module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.TreePreparation
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ProjectedLCU
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!

Conjugating the computational zero reflection by a preparation word
reflects about the state produced by that word. On the three selector
wires this gives the existing Householder, with seven real rotation
requests in each direction and three zero phases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparedReflection

open scoped BigOperators ComplexConjugate
open InverseFourier hiding Gate execute
open TreePreparation FourierOutcome

def zeroAddress : (k : ℕ) → Bits k
  | 0 => ()
  | k+1 => (false,zeroAddress k)

private theorem zeroIndex (k : ℕ) : (outputIndex k (zeroAddress k)).val = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (outputIndex (k+1) (false,zeroAddress k)).val = 0
    rw [outputIndex_succ]
    simp [bit, ih]

private theorem zeroAmplitude_eq (k : ℕ) (r : Bits k) :
    zeroAmplitude k r = if (outputIndex k r).val = 0 then 1 else 0 := by
  induction k with
  | zero => cases r; rfl
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    rw [outputIndex_succ]
    cases b
    · simpa only [bit, ite_false, Bool.false_eq_true, Nat.mul_zero,
        Nat.add_zero, zeroAmplitude] using ih r
    · simp [zeroAmplitude, bit]

/-- The phase that is negative only on the all-zero address. -/
def flipZero {k : ℕ} (f : Bits k → ℂ) (r : Bits k) : ℂ :=
  if (outputIndex k r).val = 0 then -f r else f r

private theorem zero_eq (k : ℕ) (r : Bits k) :
    (outputIndex k r).val = 0 ↔ r = zeroAddress k := by
  constructor
  · intro h
    apply (outputIndex k).injective
    exact Fin.ext (h.trans (zeroIndex k).symm)
  · rintro rfl
    exact zeroIndex k

private theorem inner_zero {k : ℕ} (f : Bits k → ℂ) :
    TreePreparation.inner (zeroAmplitude k) f = f (zeroAddress k) := by
  classical
  simp only [TreePreparation.inner, zeroAmplitude_eq, zero_eq, apply_ite (starRingEnd ℂ), map_zero,
    map_one, ite_mul, zero_mul, one_mul]
  simp

/-- A computational zero phase has the rank-one reflection action. -/
theorem flip_zero_eq {k : ℕ} (f : Bits k → ℂ) (r : Bits k) :
    flipZero f r = f r - 2 * TreePreparation.inner (zeroAmplitude k) f * zeroAmplitude k r := by
  rw [inner_zero, flipZero, zeroAmplitude_eq]
  by_cases h : (outputIndex k r).val = 0
  · rw [ite_eq_left h, ite_eq_left h, (zero_eq k r).mp h]
    ring
  · simp [h]

private theorem flip_inner {k : ℕ} (u v : Bits k → ℂ) :
    TreePreparation.inner (flipZero u) (flipZero v) = TreePreparation.inner u v := by
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hh : (outputIndex k r).val = 0 <;> simp [flipZero, hh]

/-- Conjugate the zero phase by its actual preparation word. -/
noncomputable def reflect {k : ℕ} (word : List Gate) (f : Bits k → ℂ) : Bits k → ℂ :=
  execute word (flipZero (execute (word.reverse.map Gate.adjoint) f))

/-- This conjugation is the Householder about the actual prepared
    vector, as an operator on the entire address space. -/
theorem reflect_eq {k : ℕ} (word : List Gate) (hw : ∀ g ∈ word, g.valid)
    (f : Bits k → ℂ) (r : Bits k) :
    let v := execute word (zeroAmplitude k)
    reflect word f r = f r - 2 * TreePreparation.inner v f * v r := by
  let v := execute word (zeroAmplitude k)
  let g := execute (word.reverse.map Gate.adjoint) f
  have hv : execute word g = f := execute_inverse_right word hw f
  have ho : TreePreparation.inner (zeroAmplitude k) g = TreePreparation.inner v f := by
    rw [← execute_inner word hw (zeroAmplitude k) g, hv]
  have hs : flipZero g = g + (fun a => (-2 * TreePreparation.inner v f) * zeroAmplitude k a) := by
    funext a
    rw [flip_zero_eq, ho]
    change _ = g a + _
    ring
  change execute word (flipZero g) r = _
  rw [hs, execute_add, execute_mul, hv]
  change f r + (-2 * TreePreparation.inner v f) * v r = _
  ring

/-- Rational weights for the original three selector wires. -/
def selectorWeights (x y : ℚ) (j : ℕ) : ℚ :=
  match j with
  | 0 => 1/4
  | 1 => |x|/4
  | 2 => |y|/4
  | 3 | 4 => (3-|x|-|y|)/8
  | _ => 0

private theorem cast_weight (x y : ℚ) (j : Fin 8) :
    (selectorWeights x y j.val : ℝ) = ProjectedLCU.weight x y j.val := by
  fin_cases j <;> norm_num [selectorWeights, ProjectedLCU.weight, Rat.cast_abs]

/-- The tree emits the seven normalized branch rotations of the
    three-wire preparation. -/
def selectorTree (x y : ℚ) : Tree 3 :=
  (weightedAt (selectorWeights x y) 3 0).2

private theorem selectorTree_eq (x y : ℚ) :
    selectorTree x y = (weighted 3 fun r => selectorWeights x y (outputIndex 3 r).val).2 := by
  simp only [selectorTree,weightedAt_eq,Nat.zero_add]

/-- The selector's actual preparation request word. -/
def selectorWord (x y : ℚ) : List Gate := emit (selectorTree x y)

theorem selector_length (x y : ℚ) : (selectorWord x y).length = 7 := by
  have h := weighted_length 3 (fun r => selectorWeights x y (outputIndex 3 r).val)
  rw [selectorWord,selectorTree_eq]
  omega

theorem selectorTree_valid (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3) :
    (selectorTree x y).valid := by
  rw [selectorTree_eq]
  apply weighted_valid
  intro r
  have h := ProjectedLCU.weight_nonneg (x : ℝ) (y : ℝ) hs (outputIndex 3 r)
  rw [← cast_weight x y] at h
  exact_mod_cast h

theorem selector_valid (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (g : Gate) (hg : g ∈ selectorWord x y) : g.valid := by
  exact emit_valid (selectorTree x y) (selectorTree_valid x y hs) g hg

theorem selector_amplitude (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3) (r : Bits 3) :
    execute (selectorWord x y) (zeroAmplitude 3) r =
      ProjectedLCU.prepState (x : ℝ) (y : ℝ) (outputIndex 3 r) := by
  let w (r : Bits 3) := selectorWeights x y (outputIndex 3 r).val
  have hn (r : Bits 3) : 0 ≤ w r := by
    have h := ProjectedLCU.weight_nonneg (x : ℝ) (y : ℝ) hs (outputIndex 3 r)
    rw [← cast_weight x y] at h
    exact_mod_cast h
  have hm : ((weighted 3 w).1 : ℝ) = 1 := by
    rw [weighted_mass, Rat.cast_sum]
    simp only [w, cast_weight]
    rw [Equiv.sum_comp (outputIndex 3) (fun j => ProjectedLCU.weight (x : ℝ) (y : ℝ) j.val)]
    exact ProjectedLCU.weight_total x y
  have hp : 0 < (weighted 3 w).1 := by exact_mod_cast (hm.symm ▸ (zero_lt_one : (0 : ℝ) < 1))
  rw [selectorWord,selectorTree_eq]
  change execute (emit (weighted 3 w).2) (zeroAmplitude 3) r = _
  rw [execute_zero, weighted_amplitude 3 w hn hp r, hm, div_one]
  simp only [w, cast_weight, ProjectedLCU.prepState]

/-- The two outside zero phases turn the positive preparation vector's
    reflection into the original signed selector Householder. -/
noncomputable def selector (x y : ℚ) (f : Bits 3 → ℂ) : Bits 3 → ℂ :=
  flipZero (reflect (selectorWord x y) (flipZero f))

theorem selector_eq (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (f : Fin 8 → ℂ) (r : Bits 3) :
    selector x y (fun a => f (outputIndex 3 a)) r =
      ProjectedLCU.prepare (x : ℝ) (y : ℝ) f (outputIndex 3 r) := by
  let u : Bits 3 → ℂ := fun a => f (outputIndex 3 a)
  let v := execute (selectorWord x y) (zeroAmplitude 3)
  let m (a : Bits 3) := ProjectedLCU.mirror (x : ℝ) (y : ℝ) (outputIndex 3 a)
  have hv (a : Bits 3) : flipZero v a = -m a := by
    rw [flipZero, show v a = _ from selector_amplitude x y hs a]
    by_cases hz : (outputIndex 3 a).val = 0
    · have hh : outputIndex 3 a = (0 : Fin 8) := Fin.ext hz
      rw [ite_eq_left hz, show m a = _ from congrArg (ProjectedLCU.mirror (x : ℝ) (y : ℝ)) hh,
        ProjectedLCU.mirror_zero]
      rw [hh, ProjectedLCU.prepState_zero]
    · have hn : outputIndex 3 a ≠ (0 : Fin 8) := fun hh => hz (congrArg Fin.val hh)
      simp [hz, m, ProjectedLCU.mirror, Device.coordinate, hn]
  have ho : TreePreparation.inner v (flipZero u) =
      -ProjectedLCU.overlap (ProjectedLCU.mirror x y) f := by
    rw [← flip_inner v (flipZero u)]
    have hu : flipZero (flipZero u) = u := by
      funext a
      by_cases h : (outputIndex 3 a).val = 0 <;> simp [flipZero, h]
    rw [hu]
    simp only [TreePreparation.inner, hv, map_neg, neg_mul, Finset.sum_neg_distrib, u, m]
    rw [Equiv.sum_comp (outputIndex 3)
      (fun j => conj (ProjectedLCU.mirror (x : ℝ) (y : ℝ) j) * f j)]
    rfl
  change flipZero (reflect (selectorWord x y) (flipZero u)) r =
    ProjectedLCU.prepare (x : ℝ) (y : ℝ) f (outputIndex 3 r)
  have he := reflect_eq (selectorWord x y) (selector_valid x y hs) (flipZero u) r
  change _ = flipZero u r - 2 * TreePreparation.inner v (flipZero u) * v r at he
  rw [flipZero, he, ho, ProjectedLCU.prepare]
  change _ = u r - 2 * ProjectedLCU.overlap (ProjectedLCU.mirror x y) f * m r
  by_cases hr : (outputIndex 3 r).val = 0
  · have h := hv r
    rw [flipZero, ite_eq_left hr] at h
    rw [ite_eq_left hr, flipZero, ite_eq_left hr]
    linear_combination (2 * ProjectedLCU.overlap (ProjectedLCU.mirror x y) f) * h
  · have h := hv r
    rw [flipZero, ite_eq_right hr] at h
    rw [ite_eq_right hr, flipZero, ite_eq_right hr]
    linear_combination (2 * ProjectedLCU.overlap (ProjectedLCU.mirror x y) f) * h

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparedReflection
