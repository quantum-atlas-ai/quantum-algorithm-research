import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingOrderedRaw
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingEntryMass
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Raw tuple domination through the real CAR representation. All sums retain
list-position multiplicities and all acting single-particle matrices are skew. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Split a tuple at its innermost action, preserving the fold order. -/
theorem sum_fin_tuple_cons {J : Type} [Fintype J] (p : ℕ)
    (f : (Fin (p+1) → J) → ℝ) :
    (∑ v, f v) = ∑ a : J, ∑ v : Fin p → J, f (Fin.cons a v) := by
  let e : J × (Fin p → J) ≃ (Fin (p+1) → J) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun v => (v 0, fun i => v i.succ)
      left_inv := by intro z; cases z; rfl
      right_inv := by
        intro v
        funext i
        exact Fin.cases rfl (fun _ => rfl) i }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

def realRawMass {n : ℕ} {J : Type} [Fintype J]
    (K : J → SingleParticle n) (B : SingleParticle n) (p : ℕ) : ℝ :=
  ∑ idx : Fin p → J,
    entryMass ((List.ofFn (fun i => K (idx i))).foldl (fun D A => A*D-D*A) B)

theorem realRawMass_zero {n : ℕ} {J : Type} [Fintype J]
    (K : J → SingleParticle n) (B : SingleParticle n) :
    realRawMass K B 0 = entryMass B := by simp [realRawMass]

theorem realRawMass_succ {n : ℕ} {J : Type} [Fintype J]
    (K : J → SingleParticle n) (B : SingleParticle n) (p : ℕ) :
    realRawMass K B (p+1) = ∑ a, realRawMass K (K a*B-B*K a) p := by
  unfold realRawMass
  rw [sum_fin_tuple_cons]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons]

theorem realRawMass_le {n : ℕ} {J : Type} [Fintype J]
    (K : J → SingleParticle n) (B : SingleParticle n) (p : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hcol : ∀ k, ∑ a, ∑ i, |K a i k| ≤ C)
    (hrow : ∀ k, ∑ a, ∑ j, |K a k j| ≤ C) :
    realRawMass K B p ≤ (2*C)^p * entryMass B := by
  induction p generalizing B with
  | zero => simp [realRawMass_zero]
  | succ p ih =>
    rw [realRawMass_succ]
    calc
      _ ≤ ∑ a, (2*C)^p * entryMass (K a*B-B*K a) :=
        Finset.sum_le_sum (fun a _ => ih _)
      _ = (2*C)^p * ∑ a, entryMass (K a*B-B*K a) := by rw [Finset.mul_sum]
      _ ≤ (2*C)^p * (2*C*entryMass B) :=
        mul_le_mul_of_nonneg_left (sum_entryMass_comm_le K B C hcol hrow) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem rho_fold_comm {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (B : SingleParticle n) :
    (ks.map rho).foldl (fun D A => pfComm A D) (rho B) =
      rho (ks.foldl (fun D A => A*D-D*A) B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons K ks ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show pfComm (rho K) (rho B) = rho (K*B-B*K) from
      rho_commutator K B (hks K (by simp))]
    exact ih (fun L hL => hks L (by simp [hL])) _

/-- The same original tuple norm sum, with the actual rho map, has a sparse
entry-mass envelope. The L2 operator norm is unchanged. -/
theorem raw_rho_norm_sum_le {n : ℕ} {J : Type} [Fintype J]
    (K : J → SingleParticle n) (hK : ∀ a, IsSkew (K a))
    (B : SingleParticle n) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcol : ∀ k, ∑ a, ∑ i, |K a i k| ≤ C)
    (hrow : ∀ k, ∑ a, ∑ j, |K a k j| ≤ C) :
    (∑ idx : Fin p → J,
      ‖((List.ofFn (fun i => K (idx i))).map rho).foldl
        (fun D A => pfComm A D) (rho B)‖) ≤ (2*C)^p * entryMass B / 4 := by
  calc
    _ ≤ ∑ idx : Fin p → J,
        entryMass ((List.ofFn (fun i => K (idx i))).foldl (fun D A => A*D-D*A) B)/4 := by
      apply Finset.sum_le_sum
      intro idx _
      rw [rho_fold_comm _ (by intro A hA; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact hK _)]
      exact rho_norm_le_entryMass _
    _ = realRawMass K B p / 4 := by rw [realRawMass, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (realRawMass_le K B p C hC hcol hrow) (by norm_num)

/-- Evaluate the Frozen raw tuple enumeration on exactly the position list. -/
theorem raw_rho_ofFn (n m p : ℕ) (K : Fin m → SingleParticle n) (B : SingleParticle n) :
    pfCommAlphaInner ((List.ofFn K).map rho) (rho B) p =
      ∑ idx : Fin p → Fin m,
        ‖((List.ofFn (fun i => K (idx i))).map rho).foldl
          (fun D A => pfComm A D) (rho B)‖ := by
  let e : Fin ((List.ofFn K).map rho).length ≃ Fin m := finCongr (by simp)
  let E : (Fin p → Fin m) ≃ (Fin p → Fin ((List.ofFn K).map rho).length) :=
    Equiv.arrowCongr (Equiv.refl _) e.symm
  unfold pfCommAlphaInner
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro idx _
  congr 1
  simp [pfNestedCommList, pfChosenList, List.ofFn_eq_map, List.map_map,
    Function.comp_def, E, e, Equiv.arrowCongr]

/-- Ordered budget for any real skew list with explicit aggregate row/column
bounds. Every prefix position remains a distinct original position. -/
theorem orderedAdBudget_rho_entryMass {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (B : SingleParticle n) (p : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hcol : ∀ k, ∑ a : Fin ks.length, ∑ i, |ks.get a i k| ≤ C)
    (hrow : ∀ k, ∑ a : Fin ks.length, ∑ j, |ks.get a k j| ≤ C) :
    pfOrderedAdBudget (ks.map rho) (rho B) p LinearMap.id ≤
      (2*C)^p * entryMass B / 4 := by
  apply (orderedAdBudget_le_raw _ _ _).trans
  have he : List.ofFn ks.get = ks := List.ofFn_get ks
  rw [← he, raw_rho_ofFn]
  exact raw_rho_norm_sum_le ks.get
    (fun a => hks _ (List.get_mem ks a)) B p C hC hcol hrow

#print axioms sum_fin_tuple_cons
#print axioms realRawMass_zero
#print axioms realRawMass_succ
#print axioms realRawMass_le
#print axioms rho_fold_comm
#print axioms raw_rho_norm_sum_le
#print axioms raw_rho_ofFn
#print axioms orderedAdBudget_rho_entryMass
end TrotterConnectedIsingResearch
