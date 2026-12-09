module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.KrausWorkspaceReadout
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Module interface to the FiniteMultiplicity Kraus family

This interface implements the fixed post-elimination family used by
the existing FiniteMultiplicity model. It retains its signed coherence
coefficient, complete fine family, and coarse success effect.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- Two diagonal success Kraus labels, followed by every high/low jump. -/
public abbrev LiftSuccessLabel (l m : ℕ) := Fin 2 ⊕ (Fin m × Fin l)

/-- Coherent block-diagonal success operator; signed real c is retained. -/
@[expose] public def liftCoherenceKraus (l m : ℕ) (κ p c : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => ((Real.sqrt p * c / κ : ℝ) : ℂ))
    (fun _ => ((Real.sqrt p : ℝ) : ℂ)))

/-- Remaining low-space diagonal contribution, possibly the zero operator. -/
@[expose] public def liftRemainderKraus (l m : ℕ) (κ p C e c : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun _ => ((Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ : ℝ) : ℂ))
    (fun _ => 0))

/-- A fixed computational-basis jump, not a direction-dependent reset. -/
@[expose] public def liftJumpKraus (l m : ℕ) (κ p e : ℝ) (j : Fin m) (i : Fin l) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.single (Sum.inr j) (Sum.inl i) ((Real.sqrt (p * e) / κ : ℝ) : ℂ)

/-- All success Kraus operators; none of their labels is an independent success flag. -/
@[expose] public def liftSuccessKraus (l m : ℕ) (κ p C e c : ℝ) (s : LiftSuccessLabel l m) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match s with
  | Sum.inl k => if k = 0 then liftCoherenceKraus l m κ p c
      else liftRemainderKraus l m κ p C e c
  | Sum.inr ji => liftJumpKraus l m κ p e ji.1 ji.2

/-- One diagonal failure operator completes the two spectral effects. -/
@[expose] public def liftFailureKraus (l m : ℕ) (κ p C : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun _ => ((Real.sqrt (1 - p * C / κ ^ 2) : ℝ) : ℂ))
    (fun _ => ((Real.sqrt (1 - p) : ℝ) : ℂ)))

/-- Fine outcomes retain every success label plus one failure label. -/
@[expose] public def liftAllKraus (l m : ℕ) (κ p C e c : ℝ) (o : Option (LiftSuccessLabel l m)) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match o with
  | none => liftFailureKraus l m κ p C
  | some s => liftSuccessKraus l m κ p C e c s

/-- The success flag groups all fine success labels; failure is false. -/
@[expose] public def liftSuccessFlag {l m : ℕ} (o : Option (LiftSuccessLabel l m)) : Bool := o.isSome

/-- Fixed index relabeling into the existing Instrument carrier, with no state preparation. -/
@[expose] public def liftSplitToFin (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  Matrix.reindex (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)) X

/-- Fine Kraus family reindexed for the existing finite-dimensional Instrument. -/
@[expose] public def liftKrausFin (l m : ℕ) (κ p C e c : ℝ) (o : Option (LiftSuccessLabel l m)) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  liftSplitToFin l m (liftAllKraus l m κ p C e c o)

/-- Expected success effect, to be derived from the concrete Kraus family. -/
@[expose] public def liftExpectedEffect (l m : ℕ) (κ p C : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => ((p * C / κ ^ 2 : ℝ) : ℂ))
    (fun _ => (p : ℂ)))

private theorem lift_effect_coefficients (m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (((Real.sqrt p * c / κ : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ : ℝ) : ℂ) ^ 2 =
      ((p * (C - (m : ℝ) * e) / κ ^ 2 : ℝ) : ℂ)) ∧
    (((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2 = ((p * e / κ ^ 2 : ℝ) : ℂ)) ∧
    ((Real.sqrt p : ℂ) ^ 2 = (p : ℂ)) := by
  have ha : 0 ≤ p * (C - (m : ℝ) * e - c ^ 2) := mul_nonneg hp (sub_nonneg.mpr hc)
  have hpe : 0 ≤ p * e := mul_nonneg hp he
  have hlow : (Real.sqrt p * c / κ) ^ 2 +
      (Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ) ^ 2 =
      p * (C - (m : ℝ) * e) / κ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hp, div_pow, Real.sq_sqrt ha]
    field_simp [ne_of_gt hκ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hlow
  · exact_mod_cast (show (Real.sqrt (p * e) / κ) ^ 2 = p * e / κ ^ 2 by
      rw [div_pow, Real.sq_sqrt hpe])
  · exact_mod_cast Real.sq_sqrt hp

private lemma lift_jump_effect (l m : ℕ) (κ p e : ℝ) (j : Fin m) (i : Fin l) :
    (liftJumpKraus l m κ p e j i)ᴴ * liftJumpKraus l m κ p e j i =
      Matrix.single (Sum.inl i) (Sum.inl i) (((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2) := by
  simp [liftJumpKraus, Matrix.conjTranspose_single, pow_two]

/-- The sum of the original jump effects is supported on the input low block. -/
public theorem lift_jump_effect_sum (l m : ℕ) (κ p e : ℝ) :
    (∑ j : Fin m, ∑ i : Fin l,
      (liftJumpKraus l m κ p e j i)ᴴ * liftJumpKraus l m κ p e j i) =
      Matrix.diagonal (Sum.elim
        (fun _ : Fin l => (m : ℂ) * ((Real.sqrt (p * e) / κ : ℝ) : ℂ) ^ 2)
        (fun _ : Fin m => 0)) := by
  simp_rw [lift_jump_effect]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply, nsmul_eq_mul]
  rename_i a b
  by_cases h : a = b
  · subst b; simp
  · have hz (x : Fin l) : ¬(x = a ∧ x = b) := by
      rintro ⟨ha, hb⟩
      exact h (ha.symm.trans hb)
    simp [hz, h]

set_option maxHeartbeats 1500000 in
private theorem lift_success_effect (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (∑ s, (liftSuccessKraus l m κ p C e c s)ᴴ * liftSuccessKraus l m κ p C e c s) =
      liftExpectedEffect l m κ p C := by
  obtain ⟨hlow, hjump, hpSq⟩ := lift_effect_coefficients m κ p C e c hκ hp he hc
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
  simp only [liftSuccessKraus, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [lift_jump_effect_sum]
  unfold liftCoherenceKraus liftRemainderKraus liftExpectedEffect
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  congr 1
  funext a
  cases a <;>
    simp only [Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal,
      mul_zero, add_zero, ← sq]
  · rw [hlow, hjump]
    push_cast
    ring
  · exact hpSq

/-- The original low and high block Kraus operators form a complete family. -/
public theorem lift_all_complete (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (liftAllKraus l m κ p C e c o)ᴴ * liftAllKraus l m κ p C e c o) = 1 := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hfl : (Real.sqrt (1 - p * C / κ ^ 2) : ℂ) ^ 2 =
      ((1 - p * C / κ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hκ2).mpr htni))
  have hfh : (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hp1)
  rw [Fintype.sum_option]
  simp only [liftAllKraus]
  rw [lift_success_effect l m κ p C e c hκ hp he hc]
  unfold liftFailureKraus liftExpectedEffect
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext a
  cases a <;>
    simp only [Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal, ← sq]
  · rw [hfl]; push_cast; ring
  · rw [hfh]; push_cast; ring

private lemma lift_pack_mul (l m : ℕ)
    (X Y : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSplitToFin l m (X * Y) = liftSplitToFin l m X * liftSplitToFin l m Y :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))).map_mul X Y

private lemma lift_pack_star (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftSplitToFin l m X)ᴴ = liftSplitToFin l m Xᴴ := rfl

private lemma lift_pack_sum (l m : ℕ) {A : Type*} [Fintype A]
    (f : A → Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    liftSplitToFin l m (∑ a, f a) = ∑ a, liftSplitToFin l m (f a) :=
  map_sum (Matrix.reindexAlgEquiv ℂ ℂ
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))) f Finset.univ

private lemma lift_pack_one (l m : ℕ) :
    liftSplitToFin l m (1 : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) = 1 :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))).map_one

/-- Completeness survives the fixed relabeling of the two blocks. -/
public theorem lift_packed_complete (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (liftKrausFin l m κ p C e c o)ᴴ * liftKrausFin l m κ p C e c o) = 1 := by
  simp only [liftKrausFin, lift_pack_star, ← lift_pack_mul, ← lift_pack_sum]
  rw [lift_all_complete l m κ p C e c hκ hp hp1 he hc htni, lift_pack_one]

/-- The original FiniteMultiplicity success and failure instrument in packed coordinates. -/
@[expose] public def liftInstrument (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument Bool (l + m) (l + m) :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (liftKrausFin l m κ p C e c)
    (lift_packed_complete l m κ p C e c hκ hp hp1 he hc htni)).coarsen liftSuccessFlag

private theorem lift_packed_success_effect (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (∑ o ∈ Finset.univ.filter (fun o : Option (LiftSuccessLabel l m) => liftSuccessFlag o = true),
      (liftKrausFin l m κ p C e c o)ᴴ * liftKrausFin l m κ p C e c o) =
      liftSplitToFin l m (liftExpectedEffect l m κ p C) := by
  rw [Finset.sum_filter, Fintype.sum_option]
  simp only [liftSuccessFlag, Option.isSome, Bool.false_eq_true, ite_false, ite_true, zero_add]
  simp only [liftKrausFin, liftAllKraus, lift_pack_star, ← lift_pack_mul, ← lift_pack_sum]
  rw [lift_success_effect l m κ p C e c hκ hp he hc]

/-- The two spectral populations determine the original success mass
on every joint input, including inputs on an untouched reference. -/
public theorem finite_multiplicity_amplified_mass_eq_populations
    (l m r : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin r × Fin (l + m)) (Fin r × Fin (l + m)) ℂ) :
    let f : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv
    Matrix.trace (ChannelAmplification
      ((liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true) r X) =
      ((p * C / κ ^ 2 : ℝ) : ℂ) *
        (∑ a : Fin r, ∑ i : Fin l, X (a, f (Sum.inl i)) (a, f (Sum.inl i))) +
      (p : ℂ) * (∑ a : Fin r, ∑ j : Fin m, X (a, f (Sum.inr j)) (a, f (Sum.inr j))) := by
  intro f
  have hMass := coarsened_kraus_reference_trace (liftKrausFin l m κ p C e c)
    (lift_packed_complete l m κ p C e c hκ hp hp1 he hc htni) liftSuccessFlag true X
  unfold liftInstrument
  refine hMass.trans ?_
  rw [lift_packed_success_effect l m κ p C e c hκ hp he hc]
  let L : ℂ := ((p * C / κ ^ 2 : ℝ) : ℂ)
  let d : Fin l ⊕ Fin m → ℂ := Sum.elim (fun _ => L) (fun _ => (p : ℂ))
  have hD : liftSplitToFin l m (liftExpectedEffect l m κ p C) =
      Matrix.diagonal (d ∘ f.symm) := by
    change (Matrix.diagonal d).submatrix f.symm f.symm = _
    exact Matrix.submatrix_diagonal_equiv d f.symm
  have hRow (a : Fin r) :
      Matrix.trace (liftSplitToFin l m (liftExpectedEffect l m κ p C) *
        Matrix.of (fun (i j : Fin (l + m)) => X (a,i) (a,j))) =
        L * (∑ i : Fin l, X (a,f (Sum.inl i)) (a,f (Sum.inl i))) +
        (p : ℂ) * (∑ j : Fin m, X (a,f (Sum.inr j)) (a,f (Sum.inr j))) := by
    rw [hD, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply]
    let g : Fin (l + m) → ℂ := fun i => d (f.symm i) * X (a,i) (a,i)
    change (∑ i, g i) = _
    rw [← f.sum_comp g]
    simp only [g, Equiv.symm_apply_apply, Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum]
  simp only [hRow, Finset.sum_add_distrib, ← Finset.mul_sum, L]

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
