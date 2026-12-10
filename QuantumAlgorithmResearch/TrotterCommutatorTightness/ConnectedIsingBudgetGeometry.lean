import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRawMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedNorms
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Absolute row/column ledgers of the actual uncompressed physical list.
The recursive sum identity keeps the negative central stage and every repeat. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem plane_abs_entry {n : ℕ} (p q i j : MajoranaIndex n) (hpq : p ≠ q) :
    |plane p q i j| =
      (if i=p ∧ j=q then 2 else 0) + (if i=q ∧ j=p then 2 else 0) := by
  simp only [plane]
  split_ifs <;> simp_all

theorem plane_column_entryMass {n : ℕ} (p q k : MajoranaIndex n) (hpq : p ≠ q) :
    (∑ i, |plane p q i k|) = (if k=q then 2 else 0) + (if k=p then 2 else 0) := by
  simp_rw [plane_abs_entry p q _ _ hpq]
  simp [Finset.sum_add_distrib, ite_and]

theorem plane_entryMass {n : ℕ} (p q : MajoranaIndex n) (hpq : p ≠ q) :
    entryMass (plane p q) = 4 := by
  rw [entryMass, Finset.sum_comm]
  simp_rw [plane_column_entryMass p q _ hpq]
  norm_num [Finset.sum_add_distrib]

/-- Any absolutely homogeneous ledger has the same exact stage
multiplier; no grouped generators or cancellation are used. -/
theorem fourth_raw_homogeneous_sum {n : ℕ} (ks : List (SingleParticle n))
    (F : SingleParticle n → ℝ) (hF : ∀ c K, F (c • K) = |c| * F K) :
    ((realSuzukiGenerators ks 1).map F).sum =
      (8*recursiveSuzukiScale 0-1) * (ks.map F).sum := by
  have hs (xs : List (SingleParticle n)) (c : ℝ) :
      ((xs.map (fun K => c • K)).map F).sum = |c| * (xs.map F).sum := by
    simp only [List.map_map, Function.comp_def, hF, List.sum_map_mul_left]
  have ha : 0 < recursiveSuzukiScale 0 := by linarith [(recursiveSuzukiScale_bounds 0).1]
  have hb : 1-4*recursiveSuzukiScale 0 < 0 := by linarith [(recursiveSuzukiScale_bounds 0).1]
  simp only [realSuzukiGenerators, List.map_append, List.sum_append, hs,
    List.map_reverse, List.sum_reverse, abs_of_pos ha, abs_of_neg hb]
  norm_num
  ring

/-- Each field contributes to precisely its own two Majorana coordinates. -/
theorem field_column_mass (n : ℕ) (k : MajoranaIndex n) :
    (∑ j : Fin n, ∑ i, |plane (j,false) (j,true) i k|) = 2 := by
  have hc (j : Fin n) := plane_column_entryMass (j,false) (j,true) k (by simp)
  simp_rw [hc]
  rcases k with ⟨k, b⟩
  cases b <;> simp

private theorem sum_injective_indicator_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (k : J) :
    (∑ i, if k=f i then (2 : ℝ) else 0) ≤ 2 := by
  have he : (∑ i, if k=f i then (2 : ℝ) else 0) =
      ∑ j ∈ Finset.univ.image f, if k=j then 2 else 0 :=
    by
      symm
      apply Finset.sum_image
      intro _ _ _ _ h
      exact hf h
  rw [he]
  calc
    _ ≤ ∑ j : J, if k=j then (2 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => by split_ifs <;> norm_num)
    _ = 2 := by simp

/-- The bond matching has at most one incident edge at each coordinate. -/
theorem bond_column_mass_le (n : ℕ) (k : MajoranaIndex n) :
    (∑ e : Fin (n-1), ∑ i,
      |plane (edgeLeft e,true) (edgeRight e,false) i k|) ≤ 2 := by
  have hc (e : Fin (n-1)) := plane_column_entryMass
    (edgeLeft e,true) (edgeRight e,false) k (by simp)
  simp_rw [hc]
  rcases k with ⟨k,b⟩
  cases b
  · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, add_zero,
      and_true]
    have hinj : Function.Injective (fun e : Fin (n-1) => edgeRight e) := by
      intro e f h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simpa [edgeRight] using hv
    exact sum_injective_indicator_le _ hinj k

  · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, ite_false, zero_add,
      and_true]
    have hinj : Function.Injective (fun e : Fin (n-1) => edgeLeft e) := by
      intro e f h
      apply Fin.ext
      exact congrArg (fun i : Fin n => i.val) h
    exact sum_injective_indicator_le _ hinj k

theorem singleParticle_column_mass_le (n : ℕ) (k : MajoranaIndex n) :
    ((singleParticleGenerators n).map (fun K => ∑ i, |K i k|)).sum ≤ 4 := by
  simp only [singleParticleGenerators, List.map_append, List.sum_append,
    List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [field_column_mass]
  linarith [bond_column_mass_le n k]

theorem skew_list_row_eq_column {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (k : MajoranaIndex n) :
    (ks.map (fun K => ∑ j, |K k j|)).sum =
      (ks.map (fun K => ∑ i, |K i k|)).sum := by
  congr 1
  apply List.map_congr_left
  intro K hK
  apply Finset.sum_congr rfl
  intro j _
  rw [hks K hK k j, abs_neg]

theorem fourth_raw_column_mass_le (n : ℕ) (k : MajoranaIndex n) :
    ((realSuzukiGenerators (singleParticleGenerators n) 1).map
      (fun K => ∑ i, |K i k|)).sum ≤ 28/3 := by
  rw [fourth_raw_homogeneous_sum _ _ (by
    intro c K
    simp [Matrix.smul_apply, abs_mul, Finset.mul_sum])]
  have hW : 0 ≤ 8*recursiveSuzukiScale 0-1 := by
    linarith [(recursiveSuzukiScale_bounds 0).1]
  calc
    _ ≤ (8*recursiveSuzukiScale 0-1)*4 :=
      mul_le_mul_of_nonneg_left (singleParticle_column_mass_le n k) hW
    _ ≤ _ := by linarith [first_recursive_scale_lt_five_twelfths]

theorem fourth_raw_row_mass_le (n : ℕ) (k : MajoranaIndex n) :
    ((realSuzukiGenerators (singleParticleGenerators n) 1).map
      (fun K => ∑ j, |K k j|)).sum ≤ 28/3 := by
  rw [skew_list_row_eq_column _
    (realSuzukiGenerators_skew _ (singleParticle_generators_skew n) 1)]
  exact fourth_raw_column_mass_le n k

theorem singleParticle_total_entryMass (n : ℕ) :
    ((singleParticleGenerators n).map entryMass).sum =
      4*((n : ℝ) + ((n-1 : ℕ) : ℝ)) := by
  have hf (j : Fin n) : entryMass (plane (j,false) (j,true)) = 4 :=
    plane_entryMass _ _ (by simp)
  have hb (e : Fin (n-1)) :
      entryMass (plane (edgeLeft e,true) (edgeRight e,false)) = 4 :=
    plane_entryMass _ _ (by simp)
  simp only [singleParticleGenerators, List.map_append, List.sum_append,
    List.map_ofFn, Function.comp_def, List.sum_ofFn, hf, hb]
  simp
  ring

theorem fourth_raw_total_entryMass_le (n : ℕ) :
    ((realSuzukiGenerators (singleParticleGenerators n) 1).map entryMass).sum ≤
      (56/3 : ℝ)*(n : ℝ) := by
  rw [fourth_raw_homogeneous_sum _ _ entryMass_smul, singleParticle_total_entryMass]
  have hn : ((n-1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hWle : 8*recursiveSuzukiScale 0-1 ≤ (7/3 : ℝ) := by
    linarith [first_recursive_scale_lt_five_twelfths]
  calc
    _ ≤ (7/3 : ℝ)*(4*((n : ℝ) + ((n-1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hWle (by positivity)
    _ ≤ _ := by linarith

#print axioms plane_abs_entry
#print axioms plane_column_entryMass
#print axioms plane_entryMass
#print axioms fourth_raw_homogeneous_sum
#print axioms field_column_mass
#print axioms bond_column_mass_le
#print axioms singleParticle_column_mass_le
#print axioms skew_list_row_eq_column
#print axioms fourth_raw_column_mass_le
#print axioms fourth_raw_row_mass_le
#print axioms singleParticle_total_entryMass
#print axioms fourth_raw_total_entryMass_le
end TrotterConnectedIsingResearch
