import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicSelectWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFiber
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! # The actual H / signed SELECT / H block

The Hadamards are literal paid gates. The full output identity retains every
selector failure; a corner identity is a consequence, not an input certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

private theorem fair_matrix {q N : ℕ} (label : Fin q → Fin N) :
    finiteCodeWordMatrix N (labelFairWord label) =
      localProgramMatrix (((List.finRange q).map label).map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  have go (ws : List (Fin N)) :
      finiteCodeWordMatrix N (ws.map (fun w => .h w.val)) =
        localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, finite_phase_word_cons, localProgramMatrix_cons, ih]
      congr 1
      ext x y
      simp only [finiteCodeMatrix, dif_pos w.isLt, localGateMatrix_h]
      exact wireGate_apply N w Hadamard x y
  simpa only [labelFairWord, List.map_map, Function.comp_def] using
    go ((List.finRange q).map label)

/-- The two emitted H words really are each other's adjoints, on the entire
physical space. No clean-work assumption is needed for this equality. -/
theorem fairWord_selfadjoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) :
    (finiteCodeWordMatrix N (labelFairWord label))ᴴ =
      finiteCodeWordMatrix N (labelFairWord label) := by
  rw [fair_matrix]
  ext x y
  rw [Matrix.conjTranspose_apply, localProgramMatrix_map_h _ ((List.nodup_finRange q).map hinj),
    localProgramMatrix_map_h _ ((List.nodup_finRange q).map hinj)]
  have hh (w : Fin N) : (starRingEnd ℂ) (Hadamard (y w) (x w)) = Hadamard (x w) (y w) :=
    congrArg (fun A : Matrix Bool Bool ℂ => A (x w) (y w)) hadamard_conjTranspose
  have hp (ws : List (Fin N)) :
      (starRingEnd ℂ) ((ws.map (fun w => Hadamard (y w) (x w))).prod) =
        (ws.map (fun w => Hadamard (x w) (y w))).prod := by
    induction ws with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons, List.prod_cons, map_mul, hh, ih]
  by_cases h : ∀ w : Fin N, w ∉ (List.finRange q).map label → x w = y w
  · have h' : ∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w :=
      fun w hw => (h w hw).symm
    simp only [if_pos h, if_pos h', RCLike.star_def, hp]
  · have h' : ¬∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w :=
      fun hh => h (fun w hw => (hh w hw).symm)
    rw [if_neg h', if_neg h]
    simp

def blockCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) : List FiniteGateCode :=
  labelFairWord label ++ selectCode label flag target ws e₀ e₁ e₂ (2 ^ q) ++ labelFairWord label

private theorem target_outside {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup) :
    target ∉ (List.finRange q).map label := fun h => hd.notMem (by simp [h])

private theorem flag_outside {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup) :
    flag ∉ (List.finRange q).map label := fun h => hd.of_cons.notMem (by simp [h])

private theorem work_outside {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (w : Fin N) (hw : w ∈ ws) : w ∉ (List.finRange q).map label := by
  intro hl
  exact (List.nodup_append.mp hd.of_cons.of_cons).2.2 w hl w hw rfl

/-- Full output of the actual block, with all selector amplitudes still present. -/
theorem blockCode_vector {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q),
        phaseSign (selectKind e₀ e₁ e₂ j.val) true (x target) •
          ApplyGate (finiteCodeWordMatrix N (labelFairWord label))
            (Qatlib.Foundations.PureStateMath.Ket (Function.update (labelFill label x j) target
              (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ j.val).val)))) := by
  have hH := labelFairWord_vector label hinj x hl
  rw [finite_phase_word_run] at hH
  rw [blockCode, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul, applyGate_mul,
    hH]
  change _ *ᵥ (_ *ᵥ (_ • ∑ j : Fin (2 ^ q), Qatlib.Foundations.PureStateMath.Ket (labelFill label x j))) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := selectCode_action label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2
    (labelFill label x j)
    ((labelFill_off label x j flag (flag_outside label flag target ws hd)).trans hf)
    (fun w hm => (labelFill_off label x j w (work_outside label flag target ws hd w hm)).trans
      (hc w hm))
  rw [labelFill_value label hinj,
    labelFill_off label x j target (target_outside label flag target ws hd)] at hj
  dsimp only [ApplyGate] at hj ⊢
  rw [hj, Matrix.mulVec_smul]

/-- Row amplitudes at a clean selector, deduced from the actual H column and
its proved adjoint. This does not assume a PREPARE oracle. -/
theorem fairWord_clean_row {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N) (hl : ∀ i, x (label i) = false)
    (y : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (labelFairWord label)) (Qatlib.Foundations.PureStateMath.Ket y) x =
      if (∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w)
      then ((Real.sqrt 2 : ℂ)⁻¹) ^ q else 0 := by
  have hc := labelFairWord_amplitude label hinj x hl y
  rw [finite_phase_word_run] at hc
  change (_ *ᵥ Qatlib.Foundations.PureStateMath.Ket x) y = _ at hc
  rw [mulVec_ket_apply] at hc
  have hs := congrArg (fun A : Matrix (Reg N) (Reg N) ℂ => A x y)
    (fairWord_selfadjoint label hinj)
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hs
  change (_ *ᵥ Qatlib.Foundations.PureStateMath.Ket y) x = _
  rw [mulVec_ket_apply, ← hs, hc]
  split <;> simp

/-- A branch's target entry, including the relative signs of J=XZ. -/
def branchEntry (k : Fin 4) (output input : Bool) : ℂ :=
  phaseSign k true input * if output = (input ^^ decide (2 ≤ k.val)) then 1 else 0

private theorem fair_mass (q : ℕ) :
    (((Real.sqrt 2 : ℂ)⁻¹) ^ q) * (((Real.sqrt 2 : ℂ)⁻¹) ^ q) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ := by
  rw [← mul_pow]
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← _root_.mul_inv_rev, ← pow_two, sqrt2_sq]
  rw [h2, inv_pow]
  norm_cast

/-- The physical zero-selector corner is the uniform mean of the signed target
branches. All other physical wires in this entry are those of the same input. -/
theorem blockCode_corner_sum {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ ws, x w = false) (output : Bool) :
    ApplyGate (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))
        (Qatlib.Foundations.PureStateMath.Ket x) (Function.update x target output) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 ^ q),
        branchEntry (selectKind e₀ e₁ e₂ j.val) output (x target) := by
  have ht := target_outside label flag target ws hd
  have hlt (i : Fin q) : label i ≠ target := by
    intro he
    exact ht (List.mem_map.mpr ⟨i, List.mem_finRange i, he⟩)
  have hout : ∀ i, (Function.update x target output) (label i) = false := by
    intro i
    rw [Function.update_of_ne (hlt i), hl]
  have off (j : Fin (2 ^ q)) (b : Bool) :
      (∀ w : Fin N, w ∉ (List.finRange q).map label →
        (Function.update (labelFill label x j) target b) w =
          (Function.update x target output) w) ↔ output = b := by
    constructor
    · intro h
      simpa using (h target ht).symm
    · intro h w hw
      by_cases he : w = target
      · subst w
        simpa using h.symm
      · rw [Function.update_of_ne he, Function.update_of_ne he, labelFill_off label x j w hw]
  have row (j : Fin (2 ^ q)) (b : Bool) :
      ApplyGate (finiteCodeWordMatrix N (labelFairWord label))
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (labelFill label x j) target b)) (Function.update x target output) =
      if output = b then ((Real.sqrt 2 : ℂ)⁻¹) ^ q else 0 := by
    simp only [fairWord_clean_row label hinj _ hout, off j b]
  rw [blockCode_vector label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 x hl hf hc]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [row]
  unfold branchEntry
  split
  · simp only [mul_one]
    rw [← mul_assoc, mul_comm _ (phaseSign _ _ _), mul_assoc, fair_mass]
    exact mul_comm _ _
  · simp

private theorem sum_prefix (K n : ℕ) (hn : n ≤ K) (c : ℂ) :
    (∑ j : Fin K, if j.val < n then c else 0) = (n : ℂ) * c := by
  rw [← Finset.sum_filter]
  simp [Fin.card_filter_val_lt, Nat.min_eq_right hn, nsmul_eq_mul]

/-- The actual little-endian numeric selector has exactly the four interval
multiplicities. Casts precede the signed subtraction in downstream coefficients. -/
theorem sum_selectKind (K e₀ e₁ e₂ : ℕ) (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂)
    (h2 : e₂ ≤ K) (v : Fin 4 → ℂ) :
    (∑ j : Fin K, v (selectKind e₀ e₁ e₂ j.val)) =
      (e₀ : ℂ) * v 0 + ((e₁ - e₀ : ℕ) : ℂ) * v 1 +
        ((e₂ - e₁ : ℕ) : ℂ) * v 2 + ((K - e₂ : ℕ) : ℂ) * v 3 := by
  have he (j : Fin K) : v (selectKind e₀ e₁ e₂ j.val) =
      v 3 + (if j.val < e₀ then v 0 - v 1 else 0) +
        (if j.val < e₁ then v 1 - v 2 else 0) +
        (if j.val < e₂ then v 2 - v 3 else 0) := by
    by_cases h0 : j.val < e₀
    · have h1 : j.val < e₁ := h0.trans_le h01
      have h2' : j.val < e₂ := h1.trans_le h12
      simp only [selectKind, if_pos h0, if_pos h1, if_pos h2']
      ring
    · by_cases h1 : j.val < e₁
      · have h2' : j.val < e₂ := h1.trans_le h12
        simp only [selectKind, if_neg h0, if_pos h1, if_pos h2']
        ring
      · by_cases h2' : j.val < e₂
        · simp only [selectKind, if_neg h0, if_neg h1, if_pos h2']
          ring
        · simp only [selectKind, if_neg h0, if_neg h1, if_neg h2']
          ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [sum_prefix K e₀ (h01.trans (h12.trans h2)), sum_prefix K e₁ (h12.trans h2),
    sum_prefix K e₂ h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub h01, Nat.cast_sub h12, Nat.cast_sub h2]
  ring

/-- The two signed coefficients are differences of cast nonnegative interval
counts, never truncated natural-number signed differences. -/
noncomputable def blockTargetMatrix (q e₀ e₁ e₂ : ℕ) : Matrix Bool Bool ℂ :=
  (((e₀ : ℂ) - ((e₁ - e₀ : ℕ) : ℂ)) / ((2 ^ q : ℕ) : ℂ)) • 1 +
    ((((e₂ - e₁ : ℕ) : ℂ) - ((2 ^ q - e₂ : ℕ) : ℂ)) / ((2 ^ q : ℕ) : ℂ)) •
      (PauliX * PauliZ)

/-- Exact physical corner of the actual paid H/SELECT/H word: (u/K)I+(v/K)J.
It applies to both target basis columns and arbitrary spectator data. -/
theorem blockCode_corner {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ ws, x w = false) (output : Bool) :
    ApplyGate (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))
        (Qatlib.Foundations.PureStateMath.Ket x) (Function.update x target output) =
      blockTargetMatrix q e₀ e₁ e₂ output (x target) := by
  rw [blockCode_corner_sum label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2 x hl hf hc,
    sum_selectKind (2 ^ q) e₀ e₁ e₂ h01 h12 h2
      (fun k => branchEntry k output (x target))]
  cases ht : x target <;> cases output <;>
    simp [branchEntry, phaseSign, blockTargetMatrix, Matrix.mul_apply,
      PauliX, PauliZ, permMatrix, div_eq_mul_inv] <;> ring

/-- The exact same block has two paid H layers surrounding the exact SELECT bill. -/
theorem blockCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    (blockCode label flag target ws e₀ e₁ e₂).length =
      2 * q + selectCost label e₀ e₁ e₂ (2 ^ q) := by
  simp only [blockCode, List.length_append, labelFairWord_length,
    selectCode_length label flag target ws hw]
  omega

theorem blockCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    finiteWordLegal N (blockCode label flag target ws e₀ e₁ e₂) = true := by
  have hh := labelFairWord_legal label
  have hs := selectCode_legal label flag target ws hd hw e₀ e₁ e₂ (2 ^ q)
  simpa only [blockCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro hh hs) hh

/-- Only the comparison workspace is fixed. The selector is arbitrary,
including the failure amplitudes produced by the first block call. -/
def CleanWorkFrame {N : ℕ} (flag : Fin N) (ws : List (Fin N)) (x : Reg N) : Prop :=
  x flag = false ∧ ∀ w ∈ ws, x w = false

private theorem frame_mul {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (U V : Matrix (Reg N) (Reg N) ℂ)
    (hU : ∀ x y, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y → U y x = 0)
    (hV : ∀ x y, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y → V y x = 0) :
    ∀ x y, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y → (U * V) y x = 0 := by
  intro x y hx hy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : CleanWorkFrame flag ws z
  · rw [hU z y hz hy, zero_mul]
  · rw [hV x z hx hz, mul_zero]

/-- The actual full block preserves zero flag/work even with an arbitrary
initial selector. Thus a later OAA call may reuse this frame without projecting
its selector failures away. This is a support identity, not an OAA error bound. -/
theorem blockCode_preserves_frame {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    ∀ x y : Reg N, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y →
      finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂) y x = 0 := by
  have hH : ∀ x y : Reg N, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y →
      finiteCodeWordMatrix N (labelFairWord label) y x = 0 := by
    intro x y hx hy
    rw [fair_matrix, localProgramMatrix_map_h _ ((List.nodup_finRange q).map hinj)]
    split
    · rename_i ho
      exact False.elim (hy ⟨(ho flag (flag_outside label flag target ws hd)).trans hx.1,
        fun w hm => (ho w (work_outside label flag target ws hd w hm)).trans (hx.2 w hm)⟩)
    · rfl
  have hS : ∀ x y : Reg N, CleanWorkFrame flag ws x → ¬CleanWorkFrame flag ws y →
      finiteCodeWordMatrix N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q)) y x = 0 := by
    intro x y hx hy
    let b := x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ (labelValue label x)).val)
    have hft : flag ≠ target := by intro he; subst flag; exact hd.notMem (by simp)
    have hc : CleanWorkFrame flag ws (Function.update x target b) := by
      constructor
      · rw [Function.update_of_ne hft]; exact hx.1
      · intro w hm
        have hwt : w ≠ target := by intro he; subst w; exact hd.notMem (by simp [hm])
        rw [Function.update_of_ne hwt]
        exact hx.2 w hm
    have hn : y ≠ Function.update x target b := fun he => hy (he.symm ▸ hc)
    dsimp only [b] at hn
    have hv := congrFun (selectCode_action label hinj flag target ws hd hw e₀ e₁ e₂
      h01 h12 h2 x hx.1 hx.2) y
    simpa only [ApplyGate, mulVec_ket_apply, Pi.smul_apply, smul_eq_mul,
      Qatlib.Foundations.PureStateMath.Ket, if_neg hn, mul_zero] using hv
  rw [blockCode, finiteWordMatrix_append, finiteWordMatrix_append]
  exact frame_mul flag ws _ _ hH (frame_mul flag ws _ _ hS hH)

/-- Legal/unitary semantics, exact and quadratic literal gate bills, zero
queries and the same-word physical corner, in one endpoint. -/
theorem block_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (blockCode label flag target ws e₀ e₁ e₂) = true ∧
      finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
      QueryCount (finiteCodeCircuit N (blockCode label flag target ws e₀ e₁ e₂)) = 0 ∧
      GateCount (finiteCodeCircuit N (blockCode label flag target ws e₀ e₁ e₂)) =
        2 * q + selectCost label e₀ e₁ e₂ (2 ^ q) ∧
      GateCount (finiteCodeCircuit N (blockCode label flag target ws e₀ e₁ e₂)) ≤
        2 * q + 12 * (1 + q * (32 * q + 1)) + 24 ∧
      ∀ x : Reg N, (∀ i, x (label i) = false) → x flag = false →
        (∀ w ∈ ws, x w = false) → ∀ output : Bool,
        ApplyGate (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))
          (Qatlib.Foundations.PureStateMath.Ket x) (Function.update x target output) =
            blockTargetMatrix q e₀ e₁ e₂ output (x target) := by
  have hlegal := blockCode_legal label flag target ws hd hw e₀ e₁ e₂
  have hcount := (finiteCodeCircuit_counts N (blockCode label flag target ws e₀ e₁ e₂)).2
  rw [blockCode_length label flag target ws hw] at hcount
  refine ⟨hlegal, (finite_code_word_determinant_invariant N _ hlegal).1,
    (finiteCodeCircuit_counts N _).1, hcount, ?_, ?_⟩
  · rw [hcount]
    have h := selectCost_le label e₀ e₁ e₂ (2 ^ q)
    omega
  · exact blockCode_corner label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
