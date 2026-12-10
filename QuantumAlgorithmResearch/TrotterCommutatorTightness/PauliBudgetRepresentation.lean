import QuantumAlgorithmResearch.TrotterCommutatorTightness.OrderedBlockBudget
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterPauliBudgetResearch
open Matrix Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
open TrotterIntegralResearch TrotterPauliResearch TrotterOrderedBlockResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem orderedAdBudget_terminal_smul (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) (c : ℝ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget xs (c • B) p L = |c| * pfOrderedAdBudget xs B p L := by
  induction xs generalizing p L with
  | nil =>
    cases p <;> simp [orderedAdBudget_nil, map_smul, norm_smul, Real.norm_eq_abs]
  | cons X xs ih =>
    rw [pfOrderedAdBudget_cons, pfOrderedAdBudget_cons, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [ih]
    ring

private theorem sum_fin_nat (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f i.val) = ∑ i ∈ Finset.range n, f i := by
  classical
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  all_goals
    first
    | exact fun i _ => Finset.mem_range.mpr i.isLt
    | exact fun _ _ _ _ hij => Fin.ext hij
    | exact fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, by simp, rfl⟩
    | exact fun _ _ => rfl

private theorem triangle_to_range (p : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin (p+1), ∑ q : Fin (p-j.val+1), f j.val q.val) =
      ∑ j ∈ Finset.range (p+1), ∑ q ∈ Finset.range (p-j+1), f j q := by
  calc
    _ = ∑ j : Fin (p+1), ∑ q ∈ Finset.range (p-j.val+1), f j.val q := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_fin_nat (p-j.val+1) (f j.val)
    _ = _ := sum_fin_nat (p+1)
      (fun j => ∑ q ∈ Finset.range (p-j+1), f j q)

private theorem triangle_swap_four (p : ℕ) (hp : p ≤ 4) (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin (p+1), ∑ q : Fin (p-j.val+1), f j.val q.val) =
      ∑ q : Fin (p+1), ∑ j : Fin (p-q.val+1), f j.val q.val := by
  calc
    _ = ∑ j ∈ Finset.range (p+1), ∑ q ∈ Finset.range (p-j+1), f j q :=
      triangle_to_range p f
    _ = ∑ q ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p-q+1), f j q := by
      interval_cases p <;> norm_num [Finset.sum_range_succ] <;> abel
    _ = _ := (triangle_to_range p (fun q j => f j q)).symm

/-- Append the generator at its actual position: its adjoint acts first on the target. -/
theorem orderedAdBudget_snoc_upto_four (xs : List (Matrix I I ℂ))
    (X B : Matrix I I ℂ) (p : ℕ) (hp : p ≤ 4)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget (xs ++ [X]) B p L =
      ∑ q : Fin (p+1), (q.val.factorial : ℝ)⁻¹ *
        pfOrderedAdBudget xs (pfAdPower X B q.val) (p-q.val) L := by
  induction xs generalizing p B L with
  | nil =>
    simp only [List.nil_append, pfOrderedAdBudget_cons, orderedAdBudget_nil]
    rfl
  | cons Y xs ih =>
    rw [List.cons_append, pfOrderedAdBudget_cons]
    calc
      _ = ∑ j : Fin (p+1), (j.val.factorial : ℝ)⁻¹ *
          (∑ q : Fin (p-j.val+1), (q.val.factorial : ℝ)⁻¹ *
            pfOrderedAdBudget xs (pfAdPower X B q.val) (p-j.val-q.val)
              (L.comp (pfAdPowerLinear Y j.val))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (p := p-j.val) (B := B) (L := L.comp (pfAdPowerLinear Y j.val)) (by omega)]
      _ = ∑ q : Fin (p+1), (q.val.factorial : ℝ)⁻¹ *
          (∑ j : Fin (p-q.val+1), (j.val.factorial : ℝ)⁻¹ *
            pfOrderedAdBudget xs (pfAdPower X B q.val) (p-q.val-j.val)
              (L.comp (pfAdPowerLinear Y j.val))) := by
        let f : ℕ → ℕ → ℝ := fun j q =>
          (j.factorial : ℝ)⁻¹ * ((q.factorial : ℝ)⁻¹ *
            pfOrderedAdBudget xs (pfAdPower X B q) (p-(j+q))
              (L.comp (pfAdPowerLinear Y j)))
        calc
          _ = ∑ j : Fin (p+1), ∑ q : Fin (p-j.val+1), f j.val q.val := by
            simp only [f, Finset.mul_sum, Nat.sub_sub]
          _ = ∑ q : Fin (p+1), ∑ j : Fin (p-q.val+1), f j.val q.val :=
            triangle_swap_four p hp f
          _ = _ := by
            simp only [f, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            apply Finset.sum_congr rfl
            intro j _
            rw [Nat.sub_sub, Nat.add_comm q.val j.val]
            ring
      _ = _ := by simp only [pfOrderedAdBudget_cons]

#print axioms orderedAdBudget_terminal_smul
#print axioms orderedAdBudget_snoc_upto_four
def iY : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def pauliAxis (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![iX, iY, iZ] a

def pauliCommCoeff : Fin 3 → Fin 3 → ℝ :=
  !![0, -2, 2; 2, 0, -2; -2, 2, 0]

def pauliThird : Fin 3 → Fin 3 → Fin 3 :=
  !![0, 2, 1; 2, 1, 0; 1, 0, 2]

theorem pauli_comm (a b : Fin 3) :
    pfComm (pauliAxis a) (pauliAxis b) =
      pauliCommCoeff a b • pauliAxis (pauliThird a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliAxis, pauliCommCoeff, pauliThird,
      iX, iY, iZ, pfComm, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Algebra.smul_def, Matrix.cons_val_two] <;> ring

-- Reuse the existing repeated-adjoint target homogeneity at degree one.
-- Degree zero reduces definitionally; no named zero lemma is assumed.
private theorem pauli_comm_smul_right
    (X B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) :
    pfComm X (c • B) = c • pfComm X B := by
  simpa only [pfAdPower_succ, pfAdPower_zero] using (pfAdPower_smul X B 1 c)

def signedAxisPower (a b : Fin 3) : ℕ → ℝ × Fin 3
  | 0 => (1, b)
  | n + 1 =>
      let z := signedAxisPower a b n
      (z.1 * pauliCommCoeff a z.2, pauliThird a z.2)

theorem pauli_ad_signed (a b : Fin 3) (n : ℕ) :
    pfAdPower (pauliAxis a) (pauliAxis b) n =
      (signedAxisPower a b n).1 •
        pauliAxis (signedAxisPower a b n).2 := by
  induction n with
  | zero =>
      change pauliAxis b = (1 : ℝ) • pauliAxis b
      simp
  | succ n ih =>
      change pfAdPower (pauliAxis a) (pauliAxis b) (n + 1) =
        ((signedAxisPower a b n).1 *
          pauliCommCoeff a (signedAxisPower a b n).2) •
            pauliAxis (pauliThird a (signedAxisPower a b n).2)
      rw [pfAdPower_succ, ih, pauli_comm_smul_right,
        pauli_comm, smul_smul]

theorem pauli_ad_scaled_signed
    (a b : Fin 3) (n : ℕ) (c : ℝ) :
    pfAdPower (c • pauliAxis a) (pauliAxis b) n =
      (c ^ n * (signedAxisPower a b n).1) •
        pauliAxis (signedAxisPower a b n).2 := by
  rw [TrotterOrderedBlockResearch.adPower_generator_smul,
    pauli_ad_signed, smul_smul]

-- The exact terminal-scalar lemma is already reported compiled by the root:
-- orderedAdBudget_terminal_smul xs B p c L :
--   pfOrderedAdBudget xs (c • B) p L =
--     |c| * pfOrderedAdBudget xs B p L

theorem orderedAdBudget_pauli_signed
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (a b : Fin 3) (q p : ℕ) (c : ℝ)
    (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ) :
    pfOrderedAdBudget xs
        (pfAdPower (c • pauliAxis a) (pauliAxis b) q) p L =
      |c| ^ q * |(signedAxisPower a b q).1| *
        pfOrderedAdBudget xs
          (pauliAxis (signedAxisPower a b q).2) p L := by
  rw [pauli_ad_scaled_signed, orderedAdBudget_terminal_smul,
    abs_mul, abs_pow]

-- This profile is unscaled: the generator magnitude |c|^q is outside it.
-- In particular there is no factorial denominator in this definition.
def axisNormPower
    (a b : Fin 3) (q : ℕ) (v : Fin 3 → ℝ) : ℝ :=
  if q = 0 then v b
  else if a = b then 0
  else (2 : ℝ) ^ q *
    v (if q % 2 = 0 then b else pauliThird a b)

theorem orderedAdBudget_pauli_profile
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (a b : Fin 3) (q p : ℕ) (c : ℝ)
    (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ)
    (hq : q ≤ 4) :
    pfOrderedAdBudget xs
        (pfAdPower (c • pauliAxis a) (pauliAxis b) q) p L =
      |c| ^ q * axisNormPower a b q
        (fun d => pfOrderedAdBudget xs (pauliAxis d) p L) := by
  rw [orderedAdBudget_pauli_signed]
  interval_cases q <;> fin_cases a <;> fin_cases b <;>
    norm_num [axisNormPower, signedAxisPower,
      pauliCommCoeff, pauliThird, Matrix.cons_val_two, mul_assoc] <;> (left; rfl)

theorem iY_norm : ‖iY‖ = (1 : ℝ) := by
  have h : iYᴴ * iY = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [iY, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  have hn : ‖star iY * iY‖ = ‖iY‖ * ‖iY‖ := CStarRing.norm_star_mul_self
  change ‖iYᴴ * iY‖ = ‖iY‖ * ‖iY‖ at hn
  rw [h, norm_one] at hn
  nlinarith [norm_nonneg iY]

theorem pauliAxis_norm (a : Fin 3) :
    ‖pauliAxis a‖ = (1 : ℝ) := by
  rcases TrotterPauliResearch.pauli_generator_norms with ⟨hx, hz⟩
  fin_cases a <;> simp [pauliAxis, hx, iY_norm, hz]


theorem orderedAdBudget_degree_zero (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget xs B 0 L = ‖L B‖ := by
  induction xs generalizing L with
  | nil => simp [orderedAdBudget_nil]
  | cons X xs ih =>
    simp [pfOrderedAdBudget_cons, ih, pfAdPowerLinear, pfAdPower_zero]

#print axioms pauli_comm
#print axioms pauli_ad_signed
#print axioms orderedAdBudget_pauli_profile
#print axioms pauliAxis_norm
#print axioms orderedAdBudget_degree_zero


theorem orderedAdBudget_snoc_pauli
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ)) (a b : Fin 3)
    (p : ℕ) (hp : p ≤ 4) (c : ℝ)
    (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    pfOrderedAdBudget (xs ++ [c • pauliAxis a]) (pauliAxis b) p L =
      ∑ q : Fin (p+1), (q.val.factorial : ℝ)⁻¹ * |c|^q.val *
        axisNormPower a b q.val
          (fun d => pfOrderedAdBudget xs (pauliAxis d) (p-q.val) L) := by
  rw [orderedAdBudget_snoc_upto_four xs _ _ p hp L]
  apply Finset.sum_congr rfl
  intro q _
  rw [orderedAdBudget_pauli_profile xs a b q.val (p-q.val) c L (by omega)]
  ring

/-- Four three-axis profiles and the scaled fourth-degree prefix budget. -/
@[ext] structure AxisBudgetState where
  u1 : Fin 3 → ℝ
  u2 : Fin 3 → ℝ
  u3 : Fin 3 → ℝ
  u4 : Fin 3 → ℝ
  total : ℝ

def zeroState : AxisBudgetState := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩

def prefixState (xs : List (Matrix (Fin 2) (Fin 2) ℂ)) : AxisBudgetState where
  u1 := fun b => 12 * pfOrderedAdBudget xs (pauliAxis b) 1 LinearMap.id
  u2 := fun b => 288 * pfOrderedAdBudget xs (pauliAxis b) 2 LinearMap.id
  u3 := fun b => 10368 * pfOrderedAdBudget xs (pauliAxis b) 3 LinearMap.id
  u4 := fun b => 497664 * pfOrderedAdBudget xs (pauliAxis b) 4 LinearMap.id
  total := 11943936 * orderedPrefixBudget xs 4

/-- Every right-hand side reads the old state, including the budget accumulator. -/
def axisStep (s : AxisBudgetState) (a : Fin 3) (w : ℝ) : AxisBudgetState where
  u1 := fun b => if b = a then s.u1 b else s.u1 b + w
  u2 := fun b => if b = a then s.u2 b else
    s.u2 b + 2*w*s.u1 (pauliThird a b) + w^2
  u3 := fun b => if b = a then s.u3 b else
    s.u3 b + 3*w*s.u2 (pauliThird a b) + 3*w^2*s.u1 b + w^3
  u4 := fun b => if b = a then s.u4 b else
    s.u4 b + 4*w*s.u3 (pauliThird a b) + 6*w^2*s.u2 b +
      4*w^3*s.u1 (pauliThird a b) + w^4
  total := s.total + w*s.u4 a

theorem prefixState_nil : prefixState [] = zeroState := by
  apply AxisBudgetState.ext <;> simp [prefixState, zeroState, orderedAdBudget_nil,
    orderedPrefixBudget]

/-- Exact representation of the original norm budget after one appended Pauli generator. -/
theorem prefixState_snoc (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (a : Fin 3) (c : ℝ) :
    prefixState (xs ++ [c • pauliAxis a]) = axisStep (prefixState xs) a (24*|c|) := by
  apply AxisBudgetState.ext
  · funext b
    dsimp only [prefixState, axisStep]
    rw [orderedAdBudget_snoc_pauli xs a b 1 (by omega) c LinearMap.id]
    rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_one, Fin.sum_univ_two, axisNormPower,
        pauliThird, Matrix.cons_val_two, Nat.factorial,
        orderedAdBudget_degree_zero, pauliAxis_norm, mul_pow] <;> ring
  · funext b
    dsimp only [prefixState, axisStep]
    rw [orderedAdBudget_snoc_pauli xs a b 2 (by omega) c LinearMap.id]
    rw [Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
        axisNormPower, pauliThird, Matrix.cons_val_two, Nat.factorial,
        orderedAdBudget_degree_zero, pauliAxis_norm, mul_pow] <;> ring
  · funext b
    dsimp only [prefixState, axisStep]
    rw [orderedAdBudget_snoc_pauli xs a b 3 (by omega) c LinearMap.id]
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_four, axisNormPower, pauliThird, Matrix.cons_val_two,
        Nat.factorial, orderedAdBudget_degree_zero, pauliAxis_norm, mul_pow] <;> ring
  · funext b
    dsimp only [prefixState, axisStep]
    rw [orderedAdBudget_snoc_pauli xs a b 4 (by omega) c LinearMap.id]
    rw [Fin.sum_univ_five]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_four, Fin.sum_univ_five, axisNormPower, pauliThird,
        Matrix.cons_val_two, Nat.factorial,
        orderedAdBudget_degree_zero, pauliAxis_norm, mul_pow] <;> ring
  · dsimp only [prefixState, axisStep]
    rw [orderedPrefixBudget_snoc, orderedAdBudget_terminal_smul]
    ring

#print axioms orderedAdBudget_snoc_pauli
#print axioms prefixState_nil
#print axioms prefixState_snoc

def StateLE (s t : AxisBudgetState) : Prop :=
  (∀ b, s.u1 b ≤ t.u1 b) ∧
  (∀ b, s.u2 b ≤ t.u2 b) ∧
  (∀ b, s.u3 b ≤ t.u3 b) ∧
  (∀ b, s.u4 b ≤ t.u4 b) ∧
  s.total ≤ t.total

def StateNonneg (s : AxisBudgetState) : Prop := StateLE zeroState s

theorem stateLE_refl (s : AxisBudgetState) : StateLE s s :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
   fun _ => le_rfl, le_rfl⟩

theorem axisStep_mono (a : Fin 3)
    {s t : AxisBudgetState} {w W : ℝ}
    (hs : StateNonneg s) (hst : StateLE s t)
    (hw0 : 0 ≤ w) (hw : w ≤ W) :
    StateLE (axisStep s a w) (axisStep t a W) := by
  rcases hs with ⟨hs1, hs2, hs3, hs4, hsv⟩
  rcases hst with ⟨h1, h2, h3, h4, hv⟩
  have hW0 : 0 ≤ W := le_trans hw0 hw
  have ht1 (b : Fin 3) : 0 ≤ t.u1 b := le_trans (hs1 b) (h1 b)
  have ht2 (b : Fin 3) : 0 ≤ t.u2 b := le_trans (hs2 b) (h2 b)
  have ht3 (b : Fin 3) : 0 ≤ t.u3 b := le_trans (hs3 b) (h3 b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    by_cases hb : b = a
    · simpa [axisStep, hb] using h1 b
    · simp only [axisStep, if_neg hb]
      exact add_le_add (h1 b) hw
  · intro b
    by_cases hb : b = a
    · simpa [axisStep, hb] using h2 b
    · simp only [axisStep, if_neg hb]
      have h2b := h2 b
      have h1d := h1 (pauliThird a b)
      have hs1d := hs1 (pauliThird a b)
      have ht1d := ht1 (pauliThird a b)
      gcongr
  · intro b
    by_cases hb : b = a
    · simpa [axisStep, hb] using h3 b
    · simp only [axisStep, if_neg hb]
      have h3b := h3 b
      have h2d := h2 (pauliThird a b)
      have h1b := h1 b
      have hs2d := hs2 (pauliThird a b)
      have ht2d := ht2 (pauliThird a b)
      have hs1b := hs1 b
      have ht1b := ht1 b
      gcongr
  · intro b
    by_cases hb : b = a
    · simpa [axisStep, hb] using h4 b
    · simp only [axisStep, if_neg hb]
      have h4b := h4 b
      have h3d := h3 (pauliThird a b)
      have h2b := h2 b
      have h1d := h1 (pauliThird a b)
      have hs3d := hs3 (pauliThird a b)
      have ht3d := ht3 (pauliThird a b)
      have hs2b := hs2 b
      have ht2b := ht2 b
      have hs1d := hs1 (pauliThird a b)
      have ht1d := ht1 (pauliThird a b)
      gcongr
  · change s.total + w * s.u4 a ≤ t.total + W * t.u4 a
    exact add_le_add hv (mul_le_mul hw (h4 a) (hs4 a) hW0)

theorem axisStep_zero (a : Fin 3) (s : AxisBudgetState) :
    axisStep s a 0 = s := by
  apply AxisBudgetState.ext
  all_goals try (funext b)
  all_goals simp [axisStep]

theorem axisStep_nonneg (a : Fin 3)
    {s : AxisBudgetState} {w : ℝ}
    (hs : StateNonneg s) (hw : 0 ≤ w) :
    StateNonneg (axisStep s a w) := by
  change StateLE zeroState (axisStep s a w)
  have h := axisStep_mono a
    (s := zeroState) (t := s) (w := 0) (W := w)
    (stateLE_refl zeroState) hs (by norm_num) hw
  simpa only [axisStep_zero] using h

theorem axisStep_dom (a : Fin 3)
    {s t : AxisBudgetState} {w W : ℝ}
    (hs : StateNonneg s) (hst : StateLE s t)
    (hw0 : 0 ≤ w) (hw : w ≤ W) :
    StateNonneg (axisStep s a w) ∧
      StateLE (axisStep s a w) (axisStep t a W) :=
  ⟨axisStep_nonneg a hs hw0, axisStep_mono a hs hst hw0 hw⟩

def blockStep (s : AxisBudgetState) (w : ℝ) : AxisBudgetState :=
  axisStep (axisStep (axisStep (axisStep s 0 w) 2 w) 2 w) 0 w

theorem block_dom {s t : AxisBudgetState} {w W : ℝ}
    (hs : StateNonneg s) (hst : StateLE s t)
    (hw0 : 0 ≤ w) (hw : w ≤ W) :
    StateNonneg (blockStep s w) ∧
      StateLE (blockStep s w) (blockStep t W) := by
  obtain ⟨hs1, h1⟩ := axisStep_dom 0 hs hst hw0 hw
  obtain ⟨hs2, h2⟩ := axisStep_dom 2 hs1 h1 hw0 hw
  obtain ⟨hs3, h3⟩ := axisStep_dom 2 hs2 h2 hw0 hw
  obtain ⟨hs4, h4⟩ := axisStep_dom 0 hs3 h3 hw0 hw
  exact ⟨hs4, h4⟩

def S1 : AxisBudgetState :=
  ⟨![10, 20, 10], ![200, 200, 200],
   ![1750, 4250, 2500], ![35000, 50000, 65000], 181250⟩

def S2 : AxisBudgetState :=
  ⟨![20, 40, 20], ![800, 800, 800],
   ![15500, 32500, 17000], ![620000, 680000, 740000], 5362500⟩

def S3 : AxisBudgetState :=
  ⟨![36, 72, 36], ![2592, 2592, 2592],
   ![91788, 188148, 96360], ![6533856, 6937920, 7341984], 97364804⟩

def S4 : AxisBudgetState :=
  ⟨![46, 92, 46], ![4232, 4232, 4232],
   ![192898, 391118, 198220],
   ![17709176, 18236240, 18763304], 333883654⟩

def S5 : AxisBudgetState :=
  ⟨![56, 112, 56], ![6272, 6272, 6272],
   ![349208, 704488, 355280],
   ![39111296, 39791360, 40471424], 890656904⟩

/-- Literal checkpoints keep each certificate to one four-position block. -/
theorem cp1 : blockStep zeroState 5 = S1 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, zeroState, S1,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]

theorem cp2 : blockStep S1 5 = S2 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, S1, S2,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]

theorem cp3 : blockStep S2 8 = S3 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, S2, S3,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]

theorem cp4 : blockStep S3 5 = S4 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, S3, S4,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]

theorem cp5 : blockStep S4 5 = S5 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have he2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  apply AxisBudgetState.ext
  all_goals try (funext b; fin_cases b)
  all_goals norm_num [blockStep, axisStep, pauliThird, S4, S5,
    Matrix.cons_val_two, h02, h12, h20, h21, he2]

theorem endpoint_state :
    blockStep (blockStep (blockStep (blockStep
      (blockStep zeroState 5) 5) 8) 5) 5 = S5 := by
  rw [cp1, cp2, cp3, cp4, cp5]

theorem prefixState_append_block
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℝ) :
    prefixState (xs ++ pauliBlock c) =
      blockStep (prefixState xs) (12 * |c|) := by
  have hscale : (24 : ℝ) * |c / 2| = 12 * |c| := by
    norm_num [abs_div]
    ring
  have hblock :
      xs ++ pauliBlock c =
        (((xs ++ [(c / 2) • pauliAxis 0]) ++
          [(c / 2) • pauliAxis 2]) ++
          [(c / 2) • pauliAxis 2]) ++
          [(c / 2) • pauliAxis 0] := by
    simp [pauliBlock, pauliAxis, Matrix.cons_val_two,
      List.append_assoc]
  rw [hblock, prefixState_snoc, prefixState_snoc,
    prefixState_snoc, prefixState_snoc]
  simp only [hscale, blockStep]

theorem state_pauliWord (a : ℝ) :
    prefixState (pauliWord a) =
      blockStep
        (blockStep
          (blockStep
            (blockStep
              (blockStep zeroState (12 * |a|))
              (12 * |a|))
            (12 * |1 - 4 * a|))
          (12 * |a|))
        (12 * |a|) := by
  have hfirst :
      prefixState (pauliBlock a) =
        blockStep zeroState (12 * |a|) := by
    simpa only [List.nil_append, prefixState_nil] using
      (prefixState_append_block [] a)
  have hword :
      pauliWord a =
        (((pauliBlock a ++ pauliBlock a) ++
          pauliBlock (1 - 4 * a)) ++ pauliBlock a) ++ pauliBlock a := by
    simp only [pauliWord, List.append_assoc]
  rw [hword, prefixState_append_block, prefixState_append_block,
    prefixState_append_block, prefixState_append_block, hfirst]

#print axioms prefixState_append_block
#print axioms axisStep_mono
#print axioms block_dom
#print axioms endpoint_state
#print axioms state_pauliWord

/-- The twenty-position actual word is bounded by five monotone integer blocks. -/
theorem pauli_local_ordered_budget_scaled_le :
    11943936 * pauliLocalOrderedBudget ≤ 890656904 := by
  have ha := suzukiP_window_and_alpha
  have ha0 : 0 < suzukiP := by linarith [ha.1]
  have hc : 1 - 4*suzukiP ≤ 0 := by linarith [ha.1]
  have hu0 : 0 ≤ 12*|suzukiP| := by positivity
  have hu5 : 12*|suzukiP| ≤ (5 : ℝ) := by
    rw [abs_of_pos ha0]
    linarith [ha.2.1]
  have hv0 : 0 ≤ 12*|1-4*suzukiP| := by positivity
  have hv8 : 12*|1-4*suzukiP| ≤ (8 : ℝ) := by
    rw [abs_of_nonpos hc]
    linarith [ha.2.1]
  have hz := stateLE_refl zeroState
  obtain ⟨hn1, h1⟩ := block_dom hz hz hu0 hu5
  rw [cp1] at h1
  obtain ⟨hn2, h2⟩ := block_dom hn1 h1 hu0 hu5
  rw [cp2] at h2
  obtain ⟨hn3, h3⟩ := block_dom hn2 h2 hv0 hv8
  rw [cp3] at h3
  obtain ⟨hn4, h4⟩ := block_dom hn3 h3 hu0 hu5
  rw [cp4] at h4
  obtain ⟨_, h5⟩ := block_dom hn4 h4 hu0 hu5
  rw [cp5] at h5
  have hV := h5.2.2.2.2
  change (blockStep (blockStep (blockStep (blockStep
    (blockStep zeroState (12*|suzukiP|)) (12*|suzukiP|))
    (12*|1-4*suzukiP|)) (12*|suzukiP|)) (12*|suzukiP|)).total ≤
      (890656904 : ℝ) at hV
  rw [← state_pauliWord] at hV
  change 11943936 * orderedPrefixBudget (pauliWord suzukiP) 4 ≤ 890656904 at hV
  simpa only [pauliLocalOrderedBudget, recursive_pauli_generators] using hV

theorem pauli_local_ordered_budget_upper :
    pauliLocalOrderedBudget < 75 := by
  have h := pauli_local_ordered_budget_scaled_le
  linarith

#print axioms pauli_local_ordered_budget_scaled_le
#print axioms pauli_local_ordered_budget_upper

/-- Certified enclosure of the actual ordered 20-position budget. -/
theorem pauli_local_ordered_budget_enclosure :
    (9/200 : ℝ) ≤ pauliLocalOrderedBudget ∧ pauliLocalOrderedBudget < 75 :=
  ⟨pauli_local_ordered_budget_lower, pauli_local_ordered_budget_upper⟩

/-- A rational matching constant, without assuming the Python P2 identity. -/
theorem pauli_ordered_match_lower :
    (1/3400 : ℝ) ≤ pauliOrderedMatch := by
  have hb := pauli_local_ordered_budget_pos
  have hu := pauli_local_ordered_budget_upper
  have hp : Real.pi * pauliLocalOrderedBudget < 4 * 75 := by
    calc
      _ ≤ 4 * pauliLocalOrderedBudget :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb.le
      _ < _ := by linarith
  unfold pauliOrderedMatch
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hb)).mpr
  nlinarith

theorem pauli_ordered_majorant_nonneg (N : ℕ) (a t : ℝ) (r : ℕ) :
    0 ≤ pauliOrderedMajorant N a t r := by
  rw [pauli_ordered_majorant_eq]
  have hb := pauli_local_ordered_budget_pos
  positivity

/-- Same actual ordered budget, now with a fully numerical matching factor. -/
theorem actual_pauli_ordered_rational_two_sided
    (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (pauliOrderedMajorant N a t r / 3400) 1 ≤
      ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ∧
    ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ≤ pauliOrderedMajorant N a t r := by
  have h := actual_pauli_ordered_two_sided N a t r hN hr ht
  refine ⟨?_, h.2⟩
  apply le_trans (min_le_min_right 1 ?_) h.1
  have hm := mul_le_mul_of_nonneg_right pauli_ordered_match_lower
    (pauli_ordered_majorant_nonneg N a t r)
  nlinarith

/-- Explicit bound for the same actual block-scaled budget. -/
theorem pauli_ordered_majorant_upper (N : ℕ) (a t : ℝ) (r : ℕ) :
    pauliOrderedMajorant N a t r ≤
      (15 : ℝ) * N * |a|^5 * |t|^5 / (r : ℝ)^4 := by
  rw [pauli_ordered_majorant_eq]
  have h := pauli_local_ordered_budget_upper.le
  have hm := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (N : ℝ) * |a|^5 * |t|^5 / (5 * (r : ℝ)^4) by positivity)
  convert hm using 1 <;> ring

#print axioms pauli_local_ordered_budget_enclosure
#print axioms pauli_ordered_match_lower
#print axioms pauli_ordered_majorant_nonneg
#print axioms actual_pauli_ordered_rational_two_sided
#print axioms pauli_ordered_majorant_upper


end TrotterPauliBudgetResearch
