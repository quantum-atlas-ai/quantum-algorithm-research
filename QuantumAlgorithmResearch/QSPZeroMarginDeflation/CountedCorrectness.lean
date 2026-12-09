module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedModel
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-! # Correctness of the executed autocorrelation/double-suffix program

The pair-to-lag bijection stays inside the finite input window.  The two suffix
accumulators implement the natural-subtraction weights of the literal profile
coefficients.  This proof uses the actual returned values and is independent of
any acceptance, positivity or arithmetic-cost certificate.
-/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators

private theorem ratSum_value (xs : List (RatRun ℚ)) :
    (ratSum xs).value = (xs.map RatRun.value).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratSum, ratBind, ratAdd, ih]

private theorem ratTraverse_value {α β : Type} (f : α → RatRun β) (xs : List α) :
    (ratTraverse f xs).value = xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratTraverse, ratBind, ratReturn, ih]

private theorem range_map_sum (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem range_map_ofFn {α : Type} (m : ℕ) (f : ℕ → α) :
    (List.range m).map f = List.ofFn (fun i : Fin m => f i.val) := by
  apply List.ext_getElem <;> simp

/-- Mathematical weighted-suffix sum; not an alternative executable program. -/
private def weightedLag (f : ℕ → ℚ) (m l : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, f k * ((k + 1 - l : ℕ) : ℚ)

private theorem weightedLag_succ (f : ℕ → ℚ) (m l : ℕ) :
    weightedLag f (m + 1) (l + 1) =
      weightedLag (fun k => f (k + 1)) m l := by
  unfold weightedLag
  rw [Finset.sum_range_succ']
  have hz : 0 + 1 - (l + 1) = 0 := by omega
  rw [hz]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k + 1 + 1 - (l + 1) = k + 1 - l := by omega
  rw [hk]

private theorem weightedLag_zero_succ (f : ℕ → ℚ) (m : ℕ) :
    weightedLag f (m + 1) 0 =
      f 0 + (∑ k ∈ Finset.range m, f (k + 1)) +
        weightedLag (fun k => f (k + 1)) m 0 := by
  unfold weightedLag
  simp only [Nat.sub_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.cast_add, Nat.cast_one, mul_one]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ac_rfl

private theorem suffix_range_value (m : ℕ) (f : ℕ → ℚ) :
    (convexSuffixRun ((List.range m).map f)).value =
      ((List.range m).map (weightedLag f m),
        (∑ k ∈ Finset.range m, f k), weightedLag f m 0) := by
  induction m generalizing f with
  | zero => simp [convexSuffixRun, ratReturn, weightedLag]
  | succ m ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    simp only [convexSuffixRun, ratBind, ratAdd, ratReturn]
    rw [ih]
    dsimp only [Prod.fst, Prod.snd]
    have hs : (∑ k ∈ Finset.range (m + 1), f k) =
        f 0 + ∑ k ∈ Finset.range m, f (k + 1) := by
      rw [Finset.sum_range_succ']
      exact add_comm _ _
    rw [hs, weightedLag_zero_succ]
    simp_rw [weightedLag_succ]

private def lagValue {n : ℕ} (p : Fin (n + 2) → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1 - k),
    p (Fin.ofNat (n + 2) i) * p (Fin.ofNat (n + 2) (i + k + 1))

/-- Both actual indices have their literal values on the visited range. -/
private theorem autocorrelation_indices_no_wrap (n k i : ℕ)
    (hk : k < n + 1) (hi : i < n + 1 - k) :
    (Fin.ofNat (n + 2) i).val = i ∧
      (Fin.ofNat (n + 2) (i + k + 1)).val = i + k + 1 := by
  constructor
  · change i % (n + 2) = i
    apply Nat.mod_eq_of_lt
    omega
  · change (i + k + 1) % (n + 2) = i + k + 1
    apply Nat.mod_eq_of_lt
    omega

private theorem autocorrelation_value (n : ℕ) (p : Fin (n + 2) → ℚ) :
    (convexAutocorrelationRun p).value =
      (List.range (n + 1)).map (lagValue p) := by
  unfold convexAutocorrelationRun
  rw [ratTraverse_value]
  apply List.map_congr_left
  intro k _
  rw [ratSum_value]
  simp only [List.map_map, Function.comp_def, ratMul]
  exact range_map_sum _ _

/-- A bijection from visited lag/index pairs to all strictly ordered input pairs. -/
private theorem pair_lag_sum (m : ℕ) (q : ℕ → ℚ) (l : ℕ) :
    (∑ k ∈ Finset.range m, ∑ i ∈ Finset.range (m - k),
      q i * q (i + k + 1) * ((k + 1 - l : ℕ) : ℚ)) =
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      if i < j then q i * q j * ((j - i - l : ℕ) : ℚ) else 0 := by
  classical
  rw [Finset.sum_sigma']
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range (m + 1))
    (fun i j => if i < j then q i * q j * ((j - i - l : ℕ) : ℚ) else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun ki _ => (ki.2, ki.2 + ki.1 + 1))
  · intro ki hki
    rcases ki with ⟨k, i⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hki
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro a ha b hb hab
    rcases a with ⟨k, i⟩
    rcases b with ⟨k', i'⟩
    have hi : i = i' := congrArg Prod.fst hab
    have hki : i + k + 1 = i' + k' + 1 := congrArg Prod.snd hab
    have hk : k = k' := by omega
    subst i'
    subst k'
    rfl
  · intro ij hij
    rcases ij with ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
    refine ⟨⟨j - i - 1, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · dsimp
      congr 1
      omega
  · intro ki _
    rcases ki with ⟨k, i⟩
    dsimp
    have hgap : i + k + 1 - i = k + 1 := by omega
    rw [hgap]

private theorem literal_coefficient_range (n : ℕ) (p : Fin (n + 2) → ℚ)
    (l : Fin (n + 1)) :
    convexProfileCoefficients p l =
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        if i < j then
          p (Fin.ofNat (n + 2) i) * p (Fin.ofNat (n + 2) j) *
            ((j - i - l.val : ℕ) : ℚ) else 0 := by
  classical
  have hfin (i : Fin (n + 2)) : Fin.ofNat (n + 2) i.val = i := by
    apply Fin.ext
    change i.val % (n + 2) = i.val
    exact Nat.mod_eq_of_lt i.isLt
  calc
    convexProfileCoefficients p l =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if i.val < j.val then
            p (Fin.ofNat (n + 2) i.val) * p (Fin.ofNat (n + 2) j.val) *
              ((j.val - i.val - l.val : ℕ) : ℚ) else 0 := by
      simp only [convexProfileCoefficients, hfin]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ∑ j : Fin (n + 2), if i < j.val then
          p (Fin.ofNat (n + 2) i) * p (Fin.ofNat (n + 2) j.val) *
            ((j.val - i - l.val : ℕ) : ℚ) else 0) (n + 2)]
      apply Finset.sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => if i < j then
        p (Fin.ofNat (n + 2) i) * p (Fin.ofNat (n + 2) j) *
          ((j - i - l.val : ℕ) : ℚ) else 0) (n + 2)

private theorem weightedLag_literal (n : ℕ) (p : Fin (n + 2) → ℚ)
    (l : Fin (n + 1)) :
    weightedLag (lagValue p) (n + 1) l.val = convexProfileCoefficients p l := by
  rw [literal_coefficient_range]
  unfold weightedLag lagValue
  simp_rw [Finset.sum_mul]
  exact pair_lag_sum (n + 1) (fun i => p (Fin.ofNat (n + 2) i)) l.val

/-- G10a: the executed rational autocorrelation and double-suffix program returns
exactly the literal finite profile coefficients, for arbitrary rational input. -/
theorem convex_coefficients_run_correct (n : ℕ) (p : Fin (n + 2) → ℚ) :
    (convexCoefficientsRun p).value = List.ofFn (convexProfileCoefficients p) := by
  change (convexSuffixRun (convexAutocorrelationRun p).value).value.1 = _
  rw [autocorrelation_value, suffix_range_value]
  dsimp only [Prod.fst]
  rw [range_map_ofFn]
  congr 1
  funext l
  exact weightedLag_literal n p l

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
