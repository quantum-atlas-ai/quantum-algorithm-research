import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSelectModel
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.RandCompile.ReferenceModel

/-! The actual finite local tables implement the coherent three-label SELECT.
The tensor-product calculations below identify the interpreter's small tables;
they do not supply a register-sized gate to the local instruction language. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical BigOperators

theorem regPauliString_unitary (n : ℕ) (p : Fin n → Fin 4) :
    regPauliString n p ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  apply (relabelGate_mem_unitaryGroup (bitVecEquiv n) _).mp
  exact (local_pauli_string_contract_and_support n p).2.1

private theorem pauli_table_actual (p : Fin 4) (x y : Bool) :
    gaussianRatComplex (rationalPauliTable p x y) =
      localPauliMatrix p (boolEquivFin2 x) (boolEquivFin2 y) := by
  fin_cases p <;> cases x <;> cases y <;>
    norm_num [rationalPauliTable, gaussianRatComplex, localPauliMatrix,
      boolEquivFin2, pauliX, pauliY, pauliZ, Matrix.one_apply]
  all_goals split_ifs <;> norm_num [Fin.ext_iff] at *

private def singlePauli (n : ℕ) (w : Fin n) (p : Fin 4) :
    Matrix (Reg n) (Reg n) ℂ :=
  pauliProductDensity (fun i => if i = w then localPauliMatrix p else 1)

private theorem singlePauli_apply (n : ℕ) (w : Fin n) (p : Fin 4) (x y : Reg n) :
    singlePauli n w p x y =
      if ∀ i : Fin n, i ≠ w → x i = y i then
        localPauliMatrix p (boolEquivFin2 (x w)) (boolEquivFin2 (y w)) else 0 := by
  change (∏ i, (if i = w then localPauliMatrix p else 1)
    (boolEquivFin2 (x i)) (boolEquivFin2 (y i))) = _
  by_cases hs : ∀ i : Fin n, i ≠ w → x i = y i
  · rw [if_pos hs, Finset.prod_eq_single w]
    · simp
    · intro i _ hi
      rw [if_neg hi, hs i hi]
      simp only [Matrix.one_apply, ↓reduceIte]
    · simp
  · rw [if_neg hs]
    obtain ⟨i, hi, hxy⟩ : ∃ i, i ≠ w ∧ x i ≠ y i := by
      push Not at hs
      exact hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, boolEquivFin2.injective.ne hxy]

private theorem singlePauli_unitary (n : ℕ) (w : Fin n) (p : Fin 4) :
    singlePauli n w p ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  have he : singlePauli n w p = regPauliString n (fun i => if i = w then p else 0) := by
    unfold singlePauli regPauliString
    congr 1
    funext i
    by_cases hi : i = w <;> simp [hi, localPauliMatrix]
  rw [he]
  exact regPauliString_unitary _ _

private theorem select_mul {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I] (U V : J → Matrix I I ℂ) :
    select U * select V = select (fun j => U j * V j) := by
  ext ⟨j,x⟩ ⟨k,y⟩
  by_cases h : j = k
  · subst k
    simp [select, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]
  · simp [select, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, h]

private theorem select_one {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I] :
    select (fun _ : J => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨j,x⟩ ⟨k,y⟩
  by_cases h : j = k <;> simp [select, Matrix.one_apply, Prod.mk.injEq, h]

theorem localSelectMatrix_pauli (n : ℕ) (j : Fin 2) (w : Fin n) (p : Fin 4) :
    localSelectMatrix (.pauli j w p) =
      select (fun l => if l = explicitThreeLabelCode (some j)
        then singlePauli n w p else 1) := by
  ext ⟨l,x⟩ ⟨k,y⟩
  by_cases hl : l = k
  · subst k
    by_cases hj : l = explicitThreeLabelCode (some j)
    · simp [localSelectMatrix, rationalControlledPauliTable, select, hj,
        singlePauli_apply, pauli_table_actual]
    · by_cases hs : ∀ i : Fin n, i ≠ w → x i = y i
      · have he : x = y ↔ x w = y w := by
          constructor
          · intro h; rw [h]
          · intro h
            funext i
            by_cases hi : i = w
            · simpa [hi] using h
            · exact hs i hi
        change (if ∀ i : Fin n, i ≠ w → x i = y i then
          gaussianRatComplex (rationalControlledPauliTable j p (l, x w) (l, y w)) else 0) = _
        rw [if_pos hs]
        by_cases hw : x w = y w
        · have hxy := he.mpr hw
          simp [rationalControlledPauliTable, select, hj, hxy, gaussianRatComplex]
        · have hxy : x ≠ y := fun h => hw (he.mp h)
          simp [rationalControlledPauliTable, select, hj, hw, hxy, gaussianRatComplex]
      · have hxy : x ≠ y := by intro h; apply hs; intro i hi; rw [h]
        simp [localSelectMatrix, select, hj, hs, hxy]
  · simp [localSelectMatrix, rationalControlledPauliTable, select, hl,
      gaussianRatComplex]

theorem rationalRealSignPhase_actual (x : ℚ) :
    gaussianRatComplex (rationalRealSignPhase x) = coefficientPhase (x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, rationalRealSignPhase, gaussianRatComplex]
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  by_cases hn : x < 0
  · have hr : (x : ℝ) < 0 := by exact_mod_cast hn
    simp [rationalRealSignPhase, hn, gaussianRatComplex, coefficientPhase,
      Complex.norm_ratCast, abs_of_neg hr, hc]
  · have hr : 0 ≤ (x : ℝ) := by exact_mod_cast (le_of_not_gt hn)
    simp [rationalRealSignPhase, hn, gaussianRatComplex, coefficientPhase, hc,
      Complex.norm_ratCast, abs_of_nonneg hr]

theorem rationalImagSignPhase_actual (x : ℚ) :
    gaussianRatComplex (rationalImagSignPhase x) = coefficientPhase (Complex.I * (x : ℂ)) := by
  by_cases hx : x = 0
  · simp [hx, rationalImagSignPhase, gaussianRatComplex]
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hic : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hc
  by_cases hn : x < 0
  · have hr : (x : ℝ) < 0 := by exact_mod_cast hn
    simp [rationalImagSignPhase, hx, hn, gaussianRatComplex, coefficientPhase, hic,
      Complex.norm_ratCast, abs_of_neg hr, mul_div_assoc, hc]
  · have hr : 0 ≤ (x : ℝ) := by exact_mod_cast (le_of_not_gt hn)
    simp [rationalImagSignPhase, hx, hn, gaussianRatComplex, coefficientPhase, hic,
      Complex.norm_ratCast, abs_of_nonneg hr, hc]

private def labelPhase (c h d : ℚ) (l : Reg 2) : ℂ :=
  if l = explicitThreeLabelCode none then coefficientPhase (c : ℂ)
  else if l = explicitThreeLabelCode (some 0) then coefficientPhase (Complex.I * (h : ℂ))
  else if l = explicitThreeLabelCode (some 1) then coefficientPhase (d : ℂ)
  else 1

theorem localSelectMatrix_phase (n : ℕ) (c h d : ℚ) :
    localSelectMatrix (n := n) (.phase c h d) =
      select (fun l => labelPhase c h d l • (1 : Matrix (Reg n) (Reg n) ℂ)) := by
  have ht (l : Reg 2) :
      gaussianRatComplex (rationalSelectPhaseTable c h d l l) = labelPhase c h d l := by
    simp only [rationalSelectPhaseTable, ↓reduceIte, labelPhase]
    split_ifs
    · exact rationalRealSignPhase_actual c
    · exact rationalImagSignPhase_actual h
    · exact rationalRealSignPhase_actual d
    · norm_num [gaussianRatComplex]
  ext ⟨l,x⟩ ⟨k,y⟩
  by_cases hl : l = k
  · subst k
    by_cases hx : x = y
    · subst y
      simpa only [localSelectMatrix, select, Matrix.of_apply, ↓reduceIte,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one] using ht l
    · simp [localSelectMatrix, select, hx]
  · by_cases hx : x = y <;>
      simp [localSelectMatrix, rationalSelectPhaseTable, select, hl, hx, gaussianRatComplex]

private theorem labelPhase_unit (c h d : ℚ) (l : Reg 2) :
    labelPhase c h d l ∈ unitary ℂ := by
  have hp (z : ℂ) : coefficientPhase z ∈ unitary ℂ :=
    ⟨coefficientPhase_unit z, by simpa only [mul_comm] using coefficientPhase_unit z⟩
  unfold labelPhase
  split_ifs <;> first | exact hp _ | exact one_mem _

theorem localSelectMatrix_unitary {n : ℕ} (g : LocalSelectCode n) :
    localSelectMatrix g ∈ Matrix.unitaryGroup (Reg 2 × Reg n) ℂ := by
  cases g with
  | pauli j w p =>
      rw [localSelectMatrix_pauli]
      apply select_unitary
      intro l
      split_ifs
      · exact singlePauli_unitary n w p
      · exact one_mem _
  | phase c h d =>
      rw [localSelectMatrix_phase]
      exact select_unitary _ (fun l => Unitary.smul_mem_of_mem (labelPhase_unit c h d l) (one_mem _))

/-- Chronological matrix of the actual local instruction list. -/
def localSelectWordMatrix {n : ℕ} (codes : List (LocalSelectCode n)) :
    Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ :=
  (codes.reverse.map localSelectMatrix).prod

theorem localSelectCircuit_run {n : ℕ} (codes : List (LocalSelectCode n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2 × Reg n)) :
    Run 1 (localSelectCircuit codes) ψ = localSelectWordMatrix codes *ᵥ ψ := by
  induction codes generalizing ψ with
  | nil => simp [localSelectCircuit, localSelectWordMatrix]
  | cons g gs ih =>
      simpa [localSelectCircuit, localSelectWordMatrix, List.reverse_cons,
        List.prod_append, Matrix.mulVec_mulVec, ApplyGate] using ih (localSelectMatrix g *ᵥ ψ)

theorem localSelectWordMatrix_unitary {n : ℕ} (codes : List (LocalSelectCode n)) :
    localSelectWordMatrix codes ∈ Matrix.unitaryGroup (Reg 2 × Reg n) ℂ := by
  unfold localSelectWordMatrix
  apply Submonoid.list_prod_mem
  intro U hU
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hU
  exact localSelectMatrix_unitary g

private theorem word_append {n : ℕ} (xs ys : List (LocalSelectCode n)) :
    localSelectWordMatrix (xs ++ ys) = localSelectWordMatrix ys * localSelectWordMatrix xs := by
  simp [localSelectWordMatrix, List.reverse_append, List.prod_append]

private theorem pauli_block (n : ℕ) (j : Fin 2) (p : Fin n → Fin 4)
    (is : List (Fin n)) (his : is.Nodup) :
    localSelectWordMatrix (is.map (fun i => .pauli j i (p i))) =
      select (fun l => if l = explicitThreeLabelCode (some j) then
        pauliProductDensity (fun i => if i ∈ is then localPauliMatrix (p i) else 1) else 1) := by
  induction is with
  | nil => simp [localSelectWordMatrix, pauliProductDensity_one, select_one]
  | cons i is ih =>
      rw [List.nodup_cons] at his
      have hcons : localSelectWordMatrix ((i :: is).map (fun k => .pauli j k (p k))) =
          localSelectWordMatrix (is.map (fun k => .pauli j k (p k))) *
            localSelectMatrix (.pauli j i (p i)) := by
        simp [localSelectWordMatrix, List.reverse_cons, List.prod_append]
      rw [hcons, ih his.2, localSelectMatrix_pauli, select_mul]
      congr 1
      funext l
      by_cases hl : l = explicitThreeLabelCode (some j)
      · simp only [hl, ↓reduceIte, singlePauli, pauliProductDensity_mul]
        congr 1
        funext k
        by_cases hk : k = i
        · subst k
          simp [his.1]
        · simp [hk]
      · simp [hl]

private theorem pauli_full_block (n : ℕ) (j : Fin 2) (p : Fin n → Fin 4) :
    localSelectWordMatrix (List.ofFn (fun i : Fin n => .pauli j i (p i))) =
      select (fun l => if l = explicitThreeLabelCode (some j) then regPauliString n p else 1) := by
  simpa [List.map_ofFn, List.mem_ofFn, regPauliString] using
    pauli_block n j p (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id)

private def fullFamily (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) (l : Reg 2) :
    Matrix (Reg n) (Reg n) ℂ :=
  labelPhase c h d l • ((if l = explicitThreeLabelCode (some 1) then regPauliString n q else 1) *
    (if l = explicitThreeLabelCode (some 0) then regPauliString n p else 1))

private theorem full_word (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    localSelectWordMatrix (localPauliSelectCodes n p q c h d) =
      select (fullFamily n p q c h d) := by
  unfold localPauliSelectCodes
  rw [word_append, word_append, pauli_full_block, pauli_full_block]
  simp only [localSelectWordMatrix, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [localSelectMatrix_phase, select_mul, select_mul]
  congr 1
  funext l
  simp [fullFamily]

private theorem fullFamily_code (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ)
    (j : Option (Fin 2)) :
    fullFamily n p q c h d (explicitThreeLabelCode j) =
      phaseAbsorbed (rationalRescaledCoefficients c h d)
        (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)) j := by
  cases j with
  | none => simp [fullFamily, labelPhase, explicitThreeLabelCode, Matrix.vecCons_inj,
      phaseAbsorbed, rationalRescaledCoefficients, rationalRescaledUnitaries]
  | some j => fin_cases j <;> simp [fullFamily, labelPhase, explicitThreeLabelCode,
      Matrix.vecCons_inj, phaseAbsorbed, rationalRescaledCoefficients, rationalRescaledUnitaries]

theorem localLabelDataCode_injective (n : ℕ) : Function.Injective (localLabelDataCode n) := by
  have he : Function.Injective explicitThreeLabelCode := by decide
  intro x y h
  exact Prod.ext (he (congrArg (fun z : Reg 2 × Reg n => z.1) h))
    (congrArg (fun z : Reg 2 × Reg n => z.2) h)

private theorem localLabelDataPadding_isometry (n : ℕ) :
    (localLabelDataPadding n)ᴴ * localLabelDataPadding n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, localLabelDataPadding]
  rw [Finset.sum_eq_single (localLabelDataCode n i)]
  · simp [Matrix.one_apply, (localLabelDataCode_injective n).eq_iff]
  · intro x _ hx
    simp [hx]
  · simp

private theorem select_padding (n : ℕ)
    (F : Reg 2 → Matrix (Reg n) (Reg n) ℂ)
    (G : Option (Fin 2) → Matrix (Reg n) (Reg n) ℂ)
    (h : ∀ j, F (explicitThreeLabelCode j) = G j) :
    select F * localLabelDataPadding n = localLabelDataPadding n * select G := by
  ext ⟨l,x⟩ ⟨j,y⟩
  by_cases hl : l = explicitThreeLabelCode j
  · subst l
    simp [Matrix.mul_apply, select, localLabelDataPadding, localLabelDataCode,
      Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, ite_mul, h]
  · simp [Matrix.mul_apply, select, localLabelDataPadding, localLabelDataCode,
      Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, ite_mul, hl]

private theorem select_tensor {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I] (F : J → Matrix I I ℂ) (j : J) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    select F *ᵥ TensorState (Qatlib.Foundations.PureStateMath.Ket j) ψ = TensorState (Qatlib.Foundations.PureStateMath.Ket j) (F j *ᵥ ψ) := by
  ext ⟨l,x⟩
  by_cases hl : l = j
  · subst l
    simp [select, Matrix.mulVec, dotProduct, TensorState, Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type]
  · simp [select, Matrix.mulVec, dotProduct, TensorState, Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type, hl,
      mul_ite, ite_mul]

/-- The actual finite small-table word is the phase-absorbed Pauli SELECT,
with two local Pauli gates per data wire and one label phase gate. -/
theorem local_pauli_select_actual (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    let codes := localPauliSelectCodes n p q c h d
    let C := localSelectCircuit codes
    let E := localLabelDataPadding n
    let O := select (phaseAbsorbed (rationalRescaledCoefficients c h d)
      (rationalRescaledUnitaries (regPauliString n p) (regPauliString n q)))
    Function.Injective (localLabelDataCode n) ∧ Eᴴ * E = 1 ∧
    (∀ g : LocalSelectCode n, localSelectMatrix g ∈ Matrix.unitaryGroup (Reg 2 × Reg n) ℂ) ∧
    codes.length = 2 * n + 1 ∧ IsUnitaryCircuit C ∧ QueryCount C = 0 ∧
    GateCount C = 2 * n + 1 ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n),
      Run (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) C (E *ᵥ ψ) = E *ᵥ (O *ᵥ ψ)) ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) C
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ψ) =
          TensorState (Qatlib.Foundations.PureStateMath.Ket (![true, true] : Reg 2)) ψ) := by
  dsimp only
  have hlen : (localPauliSelectCodes n p q c h d).length = 2 * n + 1 := by
    simp [localPauliSelectCodes]
    omega
  have hunit (codes : List (LocalSelectCode n)) : IsUnitaryCircuit (localSelectCircuit codes) := by
    intro U hU
    obtain ⟨g, _, hg⟩ := List.mem_map.mp hU
    cases hg
    exact localSelectMatrix_unitary g
  have hcounts (codes : List (LocalSelectCode n)) :
      QueryCount (localSelectCircuit codes) = 0 ∧ GateCount (localSelectCircuit codes) = codes.length := by
    induction codes with
    | nil => simp [localSelectCircuit]
    | cons g gs ih => simpa [localSelectCircuit] using ih
  refine ⟨localLabelDataCode_injective n, localLabelDataPadding_isometry n,
    localSelectMatrix_unitary, hlen, hunit _, (hcounts _).1, (hcounts _).2.trans hlen, ?_, ?_⟩
  · intro ψ
    rw [localSelectCircuit_run, full_word]
    simpa only [Matrix.mulVec_mulVec] using congrArg
      (fun M : Matrix (Reg 2 × Reg n) (Option (Fin 2) × Reg n) ℂ => M *ᵥ ψ)
      (select_padding n _ _ (fullFamily_code n p q c h d))
  · intro ψ
    rw [localSelectCircuit_run, full_word, select_tensor]
    have hf : fullFamily n p q c h d (![true,true] : Reg 2) = 1 := by
      simp [fullFamily, labelPhase, explicitThreeLabelCode, Matrix.vecCons_inj]
    rw [hf, Matrix.one_mulVec]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
