module

public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.InterleavedSuzukiFactorization
public import Qatlib.Concepts.TensorRegisters.RegisterModel.TensorRegisters
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.MatrixWordRemainders
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Foundations.OperatorErrors.OperatorError
/-! General matrix/word/finite-sum endpoints extracted from a mixed research
file with complete original hypotheses, constants and signed/empty cases. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterOrderedBlockResearch

open Matrix
open TrotterIntegralResearch TrotterPauliResearch

open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem slot_complex_smul {N : ℕ} (j : Fin N) (a : ℂ) (A : LocalMatrix) :
    slot j (a • A) = a • slot j A := by
  ext x y
  simp only [slot_apply, Matrix.smul_apply, smul_mul_assoc]

theorem slot_star {N : ℕ} (j : Fin N) (A : LocalMatrix) :
    slot j (star A) = star (slot j A) := by
  change slot j Aᴴ = (slot j A)ᴴ
  simp only [slot, productMatrix_adjoint]
  congr 1
  funext i
  split_ifs <;> simp

def slotStarAlgHom {N : ℕ} (j : Fin N) : LocalMatrix →⋆ₐ[ℂ] RegisterMatrix N :=
  { slotHom j with
    commutes' := by
      intro a
      simp only [Algebra.algebraMap_eq_smul_one]
      change slot j (a • (1 : LocalMatrix)) = a • (1 : RegisterMatrix N)
      rw [slot_complex_smul, slot_one]
    map_star' := slot_star j }

theorem slot_basis_entry {N : ℕ} (j : Fin N) (A : LocalMatrix) (a b : Fin 2) :
    slot j A (Function.update (fun _ => (0 : Fin 2)) j a)
      (Function.update (fun _ => (0 : Fin 2)) j b) = A a b := by
  rw [slot_apply]
  simp only [Function.update_self]
  have hp : (∏ i ∈ Finset.univ.erase j,
      (1 : LocalMatrix) (Function.update (fun _ => (0 : Fin 2)) j a i)
        (Function.update (fun _ => (0 : Fin 2)) j b i)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hij, Function.update_of_ne hij]
    rfl
  rw [hp, mul_one]

theorem slot_injective {N : ℕ} (j : Fin N) : Function.Injective (slot j) := by
  intro A B h
  ext a b
  have h' := congrArg (fun M => M (Function.update (fun _ => (0 : Fin 2)) j a)
    (Function.update (fun _ => (0 : Fin 2)) j b)) h
  simpa only [slot_basis_entry] using! h'

theorem slot_norm {N : ℕ} (j : Fin N) (A : LocalMatrix) :
    ‖slot j A‖ = ‖A‖ := by
  letI : CStarAlgebra LocalMatrix := {}
  letI : CStarAlgebra (RegisterMatrix N) := {}
  exact NonUnitalStarAlgHom.norm_map (slotStarAlgHom j) (slot_injective j) A

theorem slot_comm {N : ℕ} (j : Fin N) (A B : LocalMatrix) :
    slot j (pfComm A B) = pfComm (slot j A) (slot j B) := by
  change (slotHom j) (A*B-B*A) =
    (slotHom j) A * (slotHom j) B - (slotHom j) B * (slotHom j) A
  simp only [map_sub, map_mul]

theorem adPower_slot {N : ℕ} (j : Fin N) (A B : LocalMatrix) (n : ℕ) :
    pfAdPower (slot j A) (slot j B) n = slot j (pfAdPower A B n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pfAdPower_succ, ih, pfAdPower_succ, slot_comm]

theorem adPower_other_slot {N : ℕ} (j s : Fin N) (h : j ≠ s)
    (A B : LocalMatrix) (n : ℕ) :
    pfAdPower (slot j A) (slot s B) (n+1) = 0 := by
  induction n with
  | zero =>
    rw [pfAdPower_succ, pfAdPower_zero]
    exact sub_eq_zero.mpr (slot_commute j s h A B).eq
  | succ n ih => rw [pfAdPower_succ, ih]; simp [pfComm]

theorem orderedAdBudget_nil {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (p : ℕ) (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget [] B p L = if p = 0 then ‖L B‖ else 0 := by
  cases p <;> simp [pfOrderedAdBudget, pfCompositions, pfOrderedCompositionWord,
    pfNestedCommList]

theorem orderedAdBudget_zero_action {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : ℕ) :
    pfOrderedAdBudget xs B p 0 = 0 := by
  simp [pfOrderedAdBudget]

theorem orderedAdBudget_pick_action {N : ℕ} (ts : List (Tagged N)) (s : Fin N)
    (b : LocalMatrix) (p : ℕ)
    (L : RegisterMatrix N →ₗ[ℝ] RegisterMatrix N)
    (l : LocalMatrix →ₗ[ℝ] LocalMatrix)
    (hL : ∀ C, L (slot s C) = slot s (l C)) :
    pfOrderedAdBudget (liftTags ts) (slot s b) p L =
      pfOrderedAdBudget (pick s ts) b p l := by
  induction ts generalizing p L l with
  | nil =>
    simp only [liftTags, List.map_nil, pick, orderedAdBudget_nil]
    rw [hL b, slot_norm]
  | cons z ts ih =>
    rcases z with ⟨j,A⟩
    change pfOrderedAdBudget (slot j A :: liftTags ts) (slot s b) p L = _
    by_cases h : j = s
    · subst j
      have hpick : pick s ((s,A)::ts) = A :: pick s ts := by simp [pick]
      rw [hpick]
      rw [pfOrderedAdBudget_cons, pfOrderedAdBudget_cons]
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply ih
      intro C
      change L (pfAdPower (slot s A) (slot s C) q.val) =
        slot s (l (pfAdPower A C q.val))
      rw [adPower_slot, hL]
    · simp only [pick, if_neg h]
      rw [pfOrderedAdBudget_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        Nat.sub_zero, Fin.val_succ]
      have hid : L.comp (pfAdPowerLinear (slot j A) 0) = L := by ext C; rfl
      rw [hid, ih p L l hL]
      have hz (q : Fin p) :
          pfOrderedAdBudget (liftTags ts) (slot s b) (p-(q.val+1))
            (L.comp (pfAdPowerLinear (slot j A) (q.val+1))) = 0 := by
        rw [ih (p-(q.val+1)) _ 0]
        · exact orderedAdBudget_zero_action _ _ _
        · intro C
          change L (pfAdPower (slot j A) (slot s C) (q.val+1)) = slot s 0
          rw [adPower_other_slot j s h]
          simp only [map_zero, slot_zero]
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem orderedAdBudget_pick {N : ℕ} (ts : List (Tagged N)) (s : Fin N)
    (b : LocalMatrix) (p : ℕ) :
    pfOrderedAdBudget (liftTags ts) (slot s b) p LinearMap.id =
      pfOrderedAdBudget (pick s ts) b p LinearMap.id :=
  orderedAdBudget_pick_action ts s b p LinearMap.id LinearMap.id (by intro C; rfl)

theorem orderedPrefixBudget_snoc {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (x : Matrix I I ℂ) (p : ℕ) :
    orderedPrefixBudget (xs ++ [x]) p =
      orderedPrefixBudget xs p + pfOrderedAdBudget xs x p LinearMap.id := by
  have hs (ys : List (Matrix I I ℂ)) :
      orderedPrefixBudget ys p =
        ∑ j ∈ Finset.range ys.length,
          pfOrderedAdBudget (ys.take j) (ys.getD j 0) p LinearMap.id := by
    unfold orderedPrefixBudget
    exact (Finset.sum_range (fun j : ℕ =>
      pfOrderedAdBudget (ys.take j) (ys.getD j 0) p LinearMap.id)).symm
  rw [hs, hs, List.length_append, List.length_singleton, Finset.sum_range_succ]
  rw [List.take_append_length,
    List.getD_append_right xs [x] 0 xs.length (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getD_cons_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [List.take_append_of_le_length hj'.le, List.getD_append xs [x] 0 j hj']

theorem orderedPrefixBudget_liftTags {N : ℕ} (ts : List (Tagged N)) (p : ℕ) :
    orderedPrefixBudget (liftTags ts) p =
      ∑ s : Fin N, orderedPrefixBudget (pick s ts) p := by
  induction ts using List.reverseRecOn with
  | nil => simp [liftTags, pick, orderedPrefixBudget, pfOrderedAdBudget,
      pfOrderedCompositionWord, pfNestedCommList]
  | append_singleton ts z ih =>
    rcases z with ⟨q,b⟩
    have hstep (s : Fin N) :
        orderedPrefixBudget (pick s (ts ++ [(q,b)])) p =
          orderedPrefixBudget (pick s ts) p +
            (if q = s then pfOrderedAdBudget (pick q ts) b p LinearMap.id else 0) := by
      by_cases h : q = s
      · subst s
        simp [pick_append, pick, orderedPrefixBudget_snoc]
      · simp [pick_append, pick, h]
    rw [show liftTags (ts ++ [(q,b)]) = liftTags ts ++ [slot q b] by simp [liftTags]]
    rw [orderedPrefixBudget_snoc, orderedAdBudget_pick, ih]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    simp

theorem orderedPrefixBudget_interleaved (N k p : ℕ) (A B : LocalMatrix) :
    orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N A B) k) p =
      (N : ℝ) * orderedPrefixBudget (recursiveSuzukiGenerators [A,B] k) p := by
  rw [interleaved, ← liftTags_taggedSuzuki, orderedPrefixBudget_liftTags]
  simp only [pick_taggedSuzuki, pick_interleaved]
  simp

theorem comm_smul_both {I : Type} [Fintype I] (A B : Matrix I I ℂ) (a b : ℝ) :
    pfComm (a • A) (b • B) = (a*b) • pfComm A B := by
  simp only [pfComm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm a b]

theorem adPower_generator_smul {I : Type} [Fintype I] [_decidableI : DecidableEq I]
    (X B : Matrix I I ℂ) (n : ℕ) (a : ℝ) :
    pfAdPower (a • X) B n = a^n • pfAdPower X B n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pfAdPower_succ, ih]
    have h := comm_smul_both X (pfAdPower X B n) a (a^n)
    rw [h, pfAdPower_succ, pow_succ, mul_comm a (a^n)]

theorem composed_adPower_smul {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (n : ℕ) (a : ℝ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    L.comp (pfAdPowerLinear (a • X) n) =
      a^n • L.comp (pfAdPowerLinear X n) := by
  apply LinearMap.ext
  intro C
  change L (pfAdPower (a • X) C n) = a^n • L (pfAdPower X C n)
  rw [adPower_generator_smul, map_smul]

theorem orderedAdBudget_smul_action {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : ℕ) (a : ℝ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget xs B p (a • L) = |a| * pfOrderedAdBudget xs B p L := by
  unfold pfOrderedAdBudget
  simp only [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem orderedAdBudget_smul {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : ℕ) (a : ℝ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget (xs.map (fun X => a • X)) (a • B) p L =
      |a|^(p+1) * pfOrderedAdBudget xs B p L := by
  induction xs generalizing p L with
  | nil =>
    cases p <;> simp [orderedAdBudget_nil, map_smul, norm_smul, Real.norm_eq_abs]
  | cons X xs ih =>
    rw [List.map_cons, pfOrderedAdBudget_cons, pfOrderedAdBudget_cons, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [ih, composed_adPower_smul, orderedAdBudget_smul_action, abs_pow]
    have he : (p-q.val+1)+q.val = p+1 := by omega
    calc
      _ = (|a|^(p-q.val+1) * |a|^q.val) *
          ((q.val.factorial : ℝ)⁻¹ *
            pfOrderedAdBudget xs B (p-q.val) (L.comp (pfAdPowerLinear X q.val))) := by ring
      _ = _ := by rw [← pow_add, he]

theorem orderedPrefixBudget_smul {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (p : ℕ) (a : ℝ) :
    orderedPrefixBudget (xs.map (fun X => a • X)) p =
      |a|^(p+1) * orderedPrefixBudget xs p := by
  induction xs using List.reverseRecOn with
  | nil => simp [orderedPrefixBudget]
  | append_singleton xs X ih =>
    rw [List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [orderedPrefixBudget_snoc, orderedPrefixBudget_snoc, ih, orderedAdBudget_smul]
    ring

theorem orderedPrefixBudget_interleaved_smul (N k p : ℕ) (A B : LocalMatrix) (a : ℝ) :
    orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N (a • A) (a • B)) k) p =
      (N : ℝ) * |a|^(p+1) *
        orderedPrefixBudget (recursiveSuzukiGenerators [A,B] k) p := by
  rw [orderedPrefixBudget_interleaved]
  have hs : recursiveSuzukiGenerators [a • A,a • B] k =
      (recursiveSuzukiGenerators [A,B] k).map (fun X => a • X) := by
    simpa only [List.map_cons, List.map_nil] using! recursiveSuzukiGenerators_map_smul [A,B] k a
  rw [hs, orderedPrefixBudget_smul]
  ring

theorem interleaved_antiHermitian (N : ℕ) (A B : LocalMatrix)
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    ∀ X ∈ interleaved N A B, Xᴴ = -X := by
  intro X h
  change X ∈ (interleavedTags N A B).map (fun z => slot z.1 z.2) at h
  rcases List.mem_map.mp h with ⟨⟨j,C⟩,hTag,rfl⟩
  have hC : Cᴴ = -C := by
    change (j,C) ∈ (List.finRange N).flatMap (fun i => [(i,A),(i,B)]) at hTag
    rcases List.mem_flatMap.mp hTag with ⟨i,_,hPair⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hPair
    rcases hPair with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hA
    · exact hB
  change star (slot j C) = -slot j C
  rw [← slot_star]
  change slot j Cᴴ = -slot j C
  rw [hC]
  exact map_neg (slotHom j) C

theorem fourth_order_ordered_upper {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (t : ℝ) (r : ℕ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r) :
    ‖(recursiveSuzukiWord hs 1 t r).prod - NormedSpace.exp (t • hs.sum)‖ ≤
      orderedPrefixBudget (recursiveSuzukiGenerators hs 1) 4 * |t|^5 /
        (5 * (r : ℝ)^4) := by
  have h := recursive_suzuki_ordered_simulation_and_cost hs 1 r t hhs hr
  -- Normalize equality dictionaries before specializing to a concrete long list.
  have hd : (fun a b : I => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [hd] at h
  try dsimp only at h
  simpa only [Nat.cast_ofNat, show 2*(1+1) = 4 by decide, show 4+1 = 5 by decide] using! h.2.2

end TrotterOrderedBlockResearch
