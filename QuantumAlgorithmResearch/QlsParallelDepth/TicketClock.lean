module

public import QuantumAlgorithmResearch.QlsParallelDepth.SeedPreparation
public import QuantumAlgorithmResearch.QlsParallelDepth.ScheduledFilter
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!

A dyadic clock can select an LCU branch from a uniform register and
integer interval lengths. The lookup visits only retained labels, and
the clock does not require rotations by the square roots of individual
weights.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.GateVocabulary.GateVocab
open scoped Classical Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.TicketClock

/-- Look up the retained label of a ticket using a scan of the count
list. Out-of-range tickets take the zero branch. -/
def label {L : Type*} : List (L × ℕ) → ℕ → Option L
  | [], _ => none
  | (key, count) :: rest, ticket =>
    if ticket < count then some key else label rest (ticket - count)

private theorem read_label_sum {L M : Type*} [AddCommMonoid M]
    (f : L → M) (counts : List (L × ℕ)) (capacity : ℕ)
    (hcap : (counts.map Prod.snd).sum ≤ capacity) :
    (∑ t : Fin capacity, ((label counts t.val).map f).getD 0) =
      (counts.map fun (k, n) => n • f k).sum := by
  induction counts generalizing capacity with
  | nil => simp [label]
  | cons entry rest ih =>
    rcases entry with ⟨k, n⟩
    have hn : n ≤ capacity := by simpa using (Nat.le_add_right n _).trans hcap
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hrest : (rest.map Prod.snd).sum ≤ extra := by simpa using hcap
    rw [Fin.sum_univ_add]
    have hhead :
        (∑ i : Fin n, ((label ((k, n) :: rest) (i.castAdd extra).val).map f).getD 0) = n • f k := by
      simp [label]
    have htail :
        (∑ i : Fin extra, ((label ((k, n) :: rest) (i.natAdd n).val).map f).getD 0) =
          (rest.map fun (k, c) => c • f k).sum := by
      rw [← ih extra hrest]
      simp [label, Nat.not_lt.mpr (Nat.le_add_right _ _)]
    rw [hhead, htail]
    rfl

/-- The executed clock prefix has one Hadamard per ticket bit. -/
def word (bits : ℕ) : List (LocalQFTGate bits) := localHadamard bits

/-- An arbitrary input address is retained while the actual prefix acts
on the zero ticket register. -/
noncomputable def prepared {W : Type*} [DecidableEq W] (bits : ℕ) :
    Matrix (Fin (2 ^ bits) × W) W ℂ :=
  Matrix.of fun (ticket, w) j =>
    localProgramMatrix (word bits) ((bitVecEquiv bits).symm ticket) (ZeroStr bits) *
      (if w = j then 1 else 0)

/-- Outside a retained interval the success block is zero. Each ticket
otherwise uses the same signed branch block as its label. -/
noncomputable def selectBlock {L W : Type*} (bits : ℕ) (counts : List (L × ℕ))
    (branch : L → Matrix W W ℂ) : Matrix (Fin (2 ^ bits) × W) (Fin (2 ^ bits) × W) ℂ :=
  Matrix.of fun (l, i) (r, j) =>
    if l = r then ((label counts l.val).map branch).getD 0 i j else 0

/-- Preparation of a uniform ticket uses precisely the declared gate
word, with no point queries. -/
theorem word_resources (bits : ℕ) :
    GateCount (localProgramCircuit (word bits)) = bits ∧
      QueryCount (localProgramCircuit (word bits)) = 0 :=
  (localHadamard_actual_implementation bits).2.2.2

/-- Each ticket in the executable Hadamard frame has the same amplitude. -/
theorem prepared_entry {W : Type*} [DecidableEq W] (bits : ℕ)
    (r : Fin (2 ^ bits)) (i j : W) :
    prepared bits (W := W) (r, i) j =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ bits * (if i = j then 1 else 0) := by
  simp only [prepared, Matrix.of_apply, word, localProgramMatrix_localHadamard,
    hadamardN_apply_zero_right]

/-- Compressing the label-controlled success block through the actual
Hadamard ticket preparation produces the branch sum with the exact
dyadic interval weights. -/
theorem weighted_block {L W : Type*} [Fintype W] [DecidableEq W]
    (bits : ℕ) (counts : List (L × ℕ)) (branch : L → Matrix W W ℂ)
    (hcap : (counts.map Prod.snd).sum ≤ 2 ^ bits) :
    (prepared bits)ᴴ * selectBlock bits counts branch * prepared bits =
      ((2 : ℂ) ^ bits)⁻¹ • (counts.map fun (k, n) => n • branch k).sum := by
  let c := ((Real.sqrt 2 : ℂ)⁻¹) ^ bits
  have hc : star c * c = ((2 : ℂ) ^ bits)⁻¹ := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [c, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← mul_pow, ← mul_inv, hs, inv_pow]
  let M (t : Fin (2 ^ bits)) := ((label counts t.val).map branch).getD 0
  have hp : selectBlock bits counts branch * prepared bits =
      Matrix.of (fun (r, i) j => c * M r i j) := by
    ext ⟨r, i⟩ j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, selectBlock, prepared_entry]
    rw [Fintype.sum_eq_single r]
    · simp only [ite_true]
      rw [Fintype.sum_eq_single j]
      · simp [c, M, mul_comm]
      · intro k hk
        simp [hk]
    · intro t ht
      simp [Ne.symm ht]
  rw [Matrix.mul_assoc, hp]
  have hsum := read_label_sum branch counts (2 ^ bits) hcap
  rw [← hsum]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepared_entry, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  calc
    _ = ∑ r : Fin (2 ^ bits), (star c * c) * M r i j := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_eq_single i]
      · simp [c, mul_assoc]
      · intro k hk
        simp [hk]
    _ = _ := by rw [hc, Finset.mul_sum]

/-- The integers round down the ideal masses without overfilling the
uniform ticket register. -/
noncomputable def roundedCounts {n : ℕ} (bits : ℕ) (weights : Fin n → ℝ) :
    List (Fin n × ℕ) :=
  List.ofFn fun i => (i, ⌊(2 : ℝ) ^ bits * weights i⌋₊)

/-- Each executed normalized interval length is below its ideal weight,
with loss less than one ticket. -/
theorem round_error (bits : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    let v := (⌊(2 : ℝ) ^ bits * w⌋₊ : ℝ) / (2 : ℝ) ^ bits
    v ≤ w ∧ w - v < ((2 : ℝ) ^ bits)⁻¹ := by
  let d := (2 : ℝ) ^ bits
  have hd : 0 < d := by positivity
  have hf := Nat.floor_le (show 0 ≤ d * w from mul_nonneg hd.le hw)
  have hlt := Nat.lt_floor_add_one (d * w)
  refine ⟨(div_le_iff₀ hd).2 ?_, ?_⟩
  · calc
      _ ≤ d * w := hf
      _ = w * d := mul_comm _ _
  · change w - (⌊d * w⌋₊ : ℝ) / d < d⁻¹
    apply (mul_lt_mul_iff_of_pos_right hd).1
    rw [sub_mul, div_mul_cancel₀ _ hd.ne', inv_mul_cancel₀ hd.ne', mul_comm w d]
    linarith

/-- The accumulated rounded weights fit in the available ticket count
whenever the ideal LCU weights have total mass at most one. -/
theorem rounded_capacity {n : ℕ} (bits : ℕ) (weights : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (ht : ∑ i, weights i ≤ 1) :
    ((roundedCounts bits weights).map Prod.snd).sum ≤ 2 ^ bits := by
  simp only [roundedCounts, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  have hr : (∑ i, (⌊(2 : ℝ) ^ bits * weights i⌋₊ : ℝ)) ≤ (2 : ℝ) ^ bits := by
    calc
      _ ≤ ∑ i, (2 : ℝ) ^ bits * weights i :=
        Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (by positivity) (hw i))
      _ ≤ (2 : ℝ) ^ bits := by
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 : ℝ) ^ bits)
  exact_mod_cast hr

/-- Replacing the abstract PREP amplitudes by ticket counts changes the
success block by at most one ticket of norm for each retained label. -/
theorem rounded_block {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (bits : ℕ) (weight : Fin n → ℝ) (branch : Fin n → Matrix W W ℂ)
    (h0 : ∀ i, 0 ≤ weight i) (h1 : ∑ i, weight i ≤ 1) (hB : ∀ i, ‖branch i‖ ≤ 1) :
    let counts := roundedCounts bits weight
    let C := (prepared bits)ᴴ * selectBlock bits counts branch * prepared bits
    ‖C - ∑ i, (weight i : ℂ) • branch i‖ ≤ n * ((2 : ℝ) ^ bits)⁻¹ := by
  dsimp only
  rw [weighted_block bits _ branch (rounded_capacity bits weight h0 h1)]
  simp only [roundedCounts, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ((2 : ℝ) ^ bits)⁻¹ := Finset.sum_le_sum fun i _ => by
      have ⟨hr, he⟩ := round_error bits (weight i) (h0 i)
      have hs : (((2 : ℂ) ^ bits)⁻¹ • (⌊(2 : ℝ) ^ bits * weight i⌋₊ • branch i) -
        (weight i : ℂ) • branch i) =
          (((⌊(2 : ℝ) ^ bits * weight i⌋₊ : ℝ) / (2 : ℝ) ^ bits - weight i : ℝ) : ℂ) • branch i := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sub_smul, Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
          div_eq_mul_inv, mul_comm]
      rw [hs, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hr), neg_sub]
      exact (mul_le_of_le_one_right (sub_nonneg.2 hr) (hB i)).trans he.le
    _ = _ := by simp [nsmul_eq_mul]

/-- The ticket block is contractive if each controlled branch is
contractive and the total number of tickets fits the register. -/
theorem weighted_block_norm {L W : Type*} [Fintype W] [DecidableEq W]
    (bits : ℕ) (counts : List (L × ℕ)) (branch : L → Matrix W W ℂ)
    (hCap : (counts.map Prod.snd).sum ≤ 2 ^ bits) (hBranch : ∀ k, ‖branch k‖ ≤ 1) :
    ‖(prepared bits)ᴴ * selectBlock bits counts branch * prepared bits‖ ≤ 1 := by
  rw [weighted_block _ _ _ hCap, norm_smul, norm_inv, norm_pow]
  have hsum : ‖(counts.map fun (k, n) => n • branch k).sum‖ ≤ (counts.map Prod.snd).sum := by
    clear hCap
    induction counts with
    | nil => simp
    | cons entry rest ih =>
      rcases entry with ⟨k, n⟩
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hhead : ‖n • branch k‖ ≤ (n : ℝ) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
        exact mul_le_of_le_one_right (Nat.cast_nonneg n) (hBranch k)
      exact (norm_add_le _ _).trans (add_le_add hhead ih)
  have hcap' : ((counts.map Prod.snd).sum : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast hCap
  rw [Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hsum.trans hcap') (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

open SegmentProgram

/-- The ideal block of the dyadic ticket clock with the scheduled signed
walk branches. The integer intervals replace the rotation amplitudes. -/
noncomputable def scheduledBlock {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (h : ℝ) (u J bits : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
  let e := (Fintype.equivFin (↥s)).symm
  let w i := branchWeight h u m J (e i)
  let b i := branchBlock V (laneCount (u * m) (u * J)) (u * m) (e i)
  (prepared bits)ᴴ * selectBlock bits (roundedCounts bits w) b * prepared bits


/-- The ticket clock approximates the actual Bell-compensated SELECT
weights, with the signed physical walk branch unchanged. -/
theorem scheduled_rounded {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (h : ℝ) (u J bits : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 < u) (hm : 0 < m)
    (hV : V ∈ Matrix.unitaryGroup _ ℂ) :
    let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
    let n := Fintype.card (↥s)
    let labelAt : Fin n → ℤ := fun i => (Fintype.equivFin (↥s)).symm i
    let w (i : Fin n) := branchWeight h u m J (labelAt i)
    let branch (i : Fin n) := branchBlock V (laneCount (u * m) (u * J)) (u * m) (labelAt i)
    let C := (prepared bits)ᴴ * selectBlock bits (roundedCounts bits w) branch * prepared bits
    ‖C‖ ≤ 1 ∧ ‖C - selectSuccess V h u m J‖ ≤ n * ((2 : ℝ) ^ bits)⁻¹ := by
  let s := Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)
  let n := Fintype.card (↥s)
  let e : Fin n ≃ s := (Fintype.equivFin (↥s)).symm
  let w (i : Fin n) := branchWeight h u m J (e i)
  let branch (i : Fin n) := branchBlock V (laneCount (u * m) (u * J)) (u * m) (e i)
  have hraw := branchWeights_normalized h hh hh1 u m J hu
  have h0 : ∀ i, 0 ≤ w i := fun i => hraw.1 (e i)
  have h1 : ∑ i, w i ≤ 1 := by
    change ∑ i, branchWeight h u m J (e i) ≤ 1
    rw [Equiv.sum_comp e (fun k : ↥s => branchWeight h u m J k), Finset.sum_coe_sort]
    exact sub_nonneg.mp hraw.2.1
  have hnorm : ‖V‖ ≤ 1 := by
    have hv := Matrix.l2_opNorm_conjTranspose_mul_self V
    have he : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    rw [he, norm_one] at hv
    nlinarith [norm_nonneg V]
  have hB (i : Fin n) : ‖branch i‖ ≤ 1 := by
    let k := (e i : ℤ)
    have hk : k.natAbs ≤ u * J := by
      have hh := Finset.mem_Icc.mp (e i).property
      change -((u * J : ℕ) : ℤ) ≤ k ∧ k ≤ ((u * J : ℕ) : ℤ) at hh
      omega
    have hw : laneCount (u * m) k.natAbs ≤ laneCount (u * m) (u * J) := by
      unfold laneCount
      exact max_le_max_left 1 (Nat.div_le_div_right (by omega))
    change ‖branchBlock V (laneCount (u * m) (u * J)) (u * m) k‖ ≤ 1
    rw [ScheduledFilter.branchPower V _ _ _ (Nat.mul_pos hu hm) hw, norm_smul, norm_pow, norm_inv]
    have hdim : (1 : ℝ) ≤ Fintype.card (Fin (2 ^ m)) := by
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      exact one_le_pow₀ (by norm_num)
    have hfactor : ‖(Fintype.card (Fin (2 ^ m)) : ℂ)‖⁻¹ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ hdim
    have hdir : ‖if k < 0 then Vᴴ else V‖ ≤ 1 := by split <;> simpa [Matrix.l2_opNorm_conjTranspose] using hnorm
    calc
      _ ≤ 1 * ‖(if k < 0 then Vᴴ else V) ^ k.natAbs‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_nonneg.2 (norm_nonneg _)) hfactor) (norm_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hdir)
  have heval : (∑ i : Fin n, (w i : ℂ) • branch i) = selectSuccess V h u m J := by
    change (∑ i, (branchWeight h u m J (e i) : ℂ) •
      branchBlock V (laneCount (u * m) (u * J)) (u * m) (e i)) = _
    rw [Equiv.sum_comp e (fun k : ↥s => (branchWeight h u m J k : ℂ) •
      branchBlock V (laneCount (u * m) (u * J)) (u * m) k)]
    exact Finset.sum_coe_sort s (fun k : ℤ => (branchWeight h u m J k : ℂ) •
      branchBlock V (laneCount (u * m) (u * J)) (u * m) k)
  have hticket := rounded_block bits w branch h0 h1 hB
  rw [heval] at hticket
  exact ⟨weighted_block_norm bits _ branch (rounded_capacity bits w h0 h1) hB, hticket⟩

end QuantumAlgorithmResearch.QlsParallelDepth.TicketClock
