import QuantumAlgorithmResearch.DenseHistory.SequentialTrials
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Reset by one computational-basis measurement and at most one fixed X
on each actual wire. The continuation is shared between the two branches.
The physical instrument comes from the observed program's Kraus leaves;
its forgotten map is proved equal to the earlier complete basis reset.
No fresh copy, global-permutation instruction, reset identity assumption,
or independence assumption is used. Control/address bit time remains separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix ComplexOrder

def wireResetZero (n : ℕ) : Fin (2 ^ n) := bitVecEquiv n (ZeroStr n)

noncomputable def wireResetX (n : ℕ) (j : Fin n) : Operator (2 ^ n) :=
  tensorPauliWireGate n j (relabelGate boolEquivFin2 PauliX)

def wireResetLabel (n : ℕ) (j : Fin n) (i : Fin (2 ^ n)) : Fin 2 :=
  boolEquivFin2 ((bitVecEquiv n).symm i j)

noncomputable def wireResetWires (n : ℕ) :
    List (Fin n) → ObservedCircuit (Fin (2 ^ n))
  | [] => .halt true
  | j :: js =>
    let tail := wireResetWires n js
    .measure 2 (wireResetLabel n j)
      (fun b => if b = 1 then .step (.gate (wireResetX n j)) tail else tail)

noncomputable def wireResetProgram (n : ℕ) : ObservedCircuit (Fin (2 ^ n)) :=
  wireResetWires n (List.ofFn id)

theorem wire_reset_measure_local (n : ℕ) (j : Fin n) (b : Fin 2) :
    Projector (Finset.univ.filter (fun i => wireResetLabel n j i = b)) =
      tensorPauliWireGate n j (Projector {b}) :=
  (tensorPauliWireGate_projector n j b).symm

/-- This is one fixed X on wire j, with identity support on every other wire. -/
theorem wire_reset_x_support (n : ℕ) (j : Fin n) (x y : Reg n) :
    wireResetX n j (bitVecEquiv n x) (bitVecEquiv n y) =
      if ∀ k, k ≠ j → x k = y k then PauliX (x j) (y j) else 0 := by
  have h := wireGate_apply n j PauliX x y
  simpa only [wireGate, wireResetX, relabelGate, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] using h

private theorem wire_reset_x_unitary (n : ℕ) (j : Fin n) :
    wireResetX n j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  tensorPauliWireGate_unitary n j _
    ((relabelGate_mem_unitaryGroup boolEquivFin2 _).mpr pauliX_unitary)

private theorem wire_reset_wires_wellFormed (n : ℕ) (js : List (Fin n)) :
    observedWellFormed (wireResetWires n js) := by
  induction js with
  | nil => trivial
  | cons j js ih =>
    intro b
    by_cases hb : b = 1
    · simpa only [wireResetWires, if_pos hb, observedWellFormed] using
        And.intro (wire_reset_x_unitary n j) ih
    · simpa only [wireResetWires, if_neg hb, observedWellFormed] using ih

theorem wire_reset_wellFormed (n : ℕ) : observedWellFormed (wireResetProgram n) :=
  wire_reset_wires_wellFormed n _

private theorem wire_reset_wires_leaf_count (n : ℕ) (js : List (Fin n)) :
    observedLeafCount (wireResetWires n js) = 2 ^ js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    norm_num [wireResetWires, observedLeafCount, Fin.sum_univ_two, ih, pow_succ] <;> omega

theorem wire_reset_leaf_count (n : ℕ) :
    observedLeafCount (wireResetProgram n) = 2 ^ n := by
  simp only [wireResetProgram, wire_reset_wires_leaf_count, List.length_ofFn]

private theorem wire_reset_leaves_cons (n : ℕ) (j : Fin n) (js : List (Fin n)) :
    observedKrausLeaves 1 (wireResetWires n (j :: js)) =
      (observedKrausLeaves 1 (wireResetWires n js)).map
        (fun l => l.prepend (tensorPauliWireGate n j (Projector {0})) 0 0 1 [(2, 0)]) ++
      (observedKrausLeaves 1 (wireResetWires n js)).map
        (fun l => (l.prepend (wireResetX n j) 0 1 0 []).prepend
          (tensorPauliWireGate n j (Projector {1})) 0 0 1 [(2, 1)]) := by
  norm_num [wireResetWires, observedKrausLeaves, List.ofFn_succ,
    List.map_map, Function.comp_def, wire_reset_measure_local]

private theorem wire_reset_wires_leaf_counts (n : ℕ) (js : List (Fin n)) :
    ∀ l ∈ observedKrausLeaves 1 (wireResetWires n js),
      l.accepted = true ∧ l.queries = 0 ∧ l.measurements = js.length ∧
        l.gates ≤ js.length := by
  induction js with
  | nil => simp [wireResetWires, observedKrausLeaves]
  | cons j js ih =>
    intro l hl
    rw [wire_reset_leaves_cons] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp hl
      subst l
      obtain ⟨ha, hq, hm, hg⟩ := ih t ht
      change t.accepted = true ∧ t.queries + 0 = 0 ∧
        t.measurements + 1 = js.length + 1 ∧ t.gates + 0 ≤ js.length + 1
      exact ⟨ha, by omega, by omega, by omega⟩
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp hl
      subst l
      obtain ⟨ha, hq, hm, hg⟩ := ih t ht
      change t.accepted = true ∧ t.queries + 0 + 0 = 0 ∧
        t.measurements + 0 + 1 = js.length + 1 ∧ t.gates + 1 + 0 ≤ js.length + 1
      exact ⟨ha, by omega, by omega, by omega⟩

theorem wire_reset_leaf_counts (n : ℕ)
    (i : Fin (observedLeafCount (wireResetProgram n))) :
    let l := observedLeaf 1 (wireResetProgram n) i
    l.accepted = true ∧ l.queries = 0 ∧ l.measurements = n ∧ l.gates ≤ n := by
  have hm : observedLeaf 1 (wireResetProgram n) i ∈
      observedKrausLeaves 1 (wireResetProgram n) := by
    unfold observedLeaf
    exact List.get_mem _ _
  simpa only [wireResetProgram, List.length_ofFn] using
    wire_reset_wires_leaf_counts n (List.ofFn id) _ hm

noncomputable def wireResetInstrument (n : ℕ) :
    Instrument (Fin (observedLeafCount (wireResetProgram n))) (2 ^ n) (2 ^ n) :=
  observedInstrument 1 (Submonoid.one_mem _) (wireResetProgram n) (wire_reset_wellFormed n)

noncomputable def wireResetMap (n : ℕ) : Operator (2 ^ n) →ₗ[ℂ] Operator (2 ^ n) :=
  (wireResetInstrument n).forget.map

/-! The following leaf positions use the actual binary choices. Their order
need not agree with the integer encoding of the original bitstring. -/

private noncomputable def wireResetLeaf (n : ℕ) :
    (js : List (Fin n)) → Reg n → Fin (observedLeafCount (wireResetWires n js))
  | [], _ => ⟨0, by simp [wireResetWires, observedLeafCount]⟩
  | j :: js, b =>
    ⟨(if b j then observedLeafCount (wireResetWires n js) else 0) +
        (wireResetLeaf n js b).val, by
      let t : ℕ := (wireResetLeaf n js b).val
      have hb : t < observedLeafCount (wireResetWires n js) := (wireResetLeaf n js b).isLt
      have hc : observedLeafCount (wireResetWires n (j :: js)) =
          observedLeafCount (wireResetWires n js) + observedLeafCount (wireResetWires n js) := by
        norm_num [wireResetWires, observedLeafCount, Fin.sum_univ_two]
      change (if b j then observedLeafCount (wireResetWires n js) else 0) + t < _
      rw [hc]
      split <;> omega⟩

private theorem wire_reset_leaf_agree (n : ℕ) (js : List (Fin n)) (b c : Reg n)
    (h : wireResetLeaf n js b = wireResetLeaf n js c) : ∀ j ∈ js, b j = c j := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hb := (wireResetLeaf n js b).isLt
    have hc := (wireResetLeaf n js c).isLt
    have he := congrArg Fin.val h
    simp only [wireResetLeaf] at he
    have hj : b j = c j := by
      cases hbj : b j <;> cases hcj : c j <;>
        simp_all only [Bool.false_eq_true, if_false, if_true, zero_add]
      all_goals omega
    have ht : wireResetLeaf n js b = wireResetLeaf n js c := by
      apply Fin.ext
      rw [hj] at he
      omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hj
    · exact ih ht k hk

private theorem wire_reset_leaf_bijective (n : ℕ) :
    Function.Bijective (wireResetLeaf n (List.ofFn id)) := by
  have hinj : Function.Injective (wireResetLeaf n (List.ofFn id)) := by
    intro b c he
    funext j
    exact wire_reset_leaf_agree n (List.ofFn id) b c he j
      (List.mem_ofFn.mpr ⟨j, rfl⟩)
  refine ⟨hinj, ?_⟩
  by_contra hs
  have hc := Fintype.card_lt_of_injective_not_surjective _ hinj hs
  rw [card_reg, Fintype.card_fin, wire_reset_wires_leaf_count, List.length_ofFn] at hc
  omega

private noncomputable def wireResetLeafEquiv (n : ℕ) :
    Reg n ≃ Fin (observedLeafCount (wireResetProgram n)) :=
  Equiv.ofBijective (wireResetLeaf n (List.ofFn id)) (wire_reset_leaf_bijective n)

private noncomputable def resetBitKraus (b : Bool) : Operator 2 :=
  (if b then relabelGate boolEquivFin2 PauliX else 1) * Projector {boolEquivFin2 b}

private theorem reset_bit_kraus_apply (b x y : Bool) :
    resetBitKraus b (boolEquivFin2 x) (boolEquivFin2 y) =
      if x = false ∧ y = b then 1 else 0 := by
  cases b <;> cases x <;> cases y <;>
    norm_num [resetBitKraus, relabelGate, PauliX, permMatrix, Projector,
      Matrix.mul_apply, Fin.sum_univ_two, boolEquivFin2]

private theorem wire_observed_leaf_some {D : ℕ} (p : ObservedCircuit (Fin D))
    (i : Fin (observedLeafCount p)) :
    (observedKrausLeaves 1 p)[i.val]? = some (observedLeaf 1 p i) := by
  rw [tensorPauliObservedLeaf_getElem]
  exact List.getElem?_eq_getElem (by rw [observedKrausLeaves_length]; exact i.isLt)

private theorem wire_reset_leaf_cons (n : ℕ) (j : Fin n) (js : List (Fin n)) (b : Reg n) :
    (observedLeaf 1 (wireResetWires n (j :: js)) (wireResetLeaf n (j :: js) b)).operator =
      (observedLeaf 1 (wireResetWires n js) (wireResetLeaf n js b)).operator *
        tensorPauliWireGate n j (resetBitKraus (b j)) := by
  have hroot := wire_observed_leaf_some (wireResetWires n (j :: js)) (wireResetLeaf n (j :: js) b)
  have htail := wire_observed_leaf_some (wireResetWires n js) (wireResetLeaf n js b)
  rw [wire_reset_leaves_cons] at hroot
  have hb := (wireResetLeaf n js b).isLt
  have hl := observedKrausLeaves_length (1 : Operator (2 ^ n)) (wireResetWires n js)
  cases hj : b j
  · have he :
        (observedLeaf 1 (wireResetWires n js) (wireResetLeaf n js b)).prepend
          (tensorPauliWireGate n j (Projector {0})) 0 0 1 [(2, 0)] =
        observedLeaf 1 (wireResetWires n (j :: js)) (wireResetLeaf n (j :: js) b) := by
      apply Option.some.inj
      simpa [wireResetLeaf, hj, List.getElem?_append, hl, hb, htail,
        tensorPauliObservedLeaf_getElem] using hroot
    rw [← he]
    simp [Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, resetBitKraus, hj, wireResetX, boolEquivFin2]
  · have he :
        ((observedLeaf 1 (wireResetWires n js) (wireResetLeaf n js b)).prepend
          (wireResetX n j) 0 1 0 []).prepend
            (tensorPauliWireGate n j (Projector {1})) 0 0 1 [(2, 1)] =
        observedLeaf 1 (wireResetWires n (j :: js)) (wireResetLeaf n (j :: js) b) := by
      apply Option.some.inj
      simpa [wireResetLeaf, hj, List.getElem?_append, hl, hb, htail,
        tensorPauliObservedLeaf_getElem] using hroot
    rw [← he]
    simp [Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, resetBitKraus, hj, wireResetX, boolEquivFin2,
      tensorPauliWireGate_mul, Matrix.mul_assoc]

private theorem wire_reset_leaf_operator_product (n : ℕ) (js : List (Fin n)) (b : Reg n) :
    (observedLeaf 1 (wireResetWires n js) (wireResetLeaf n js b)).operator =
      (js.reverse.map (fun j => tensorPauliWireGate n j (resetBitKraus (b j)))).prod := by
  induction js with
  | nil => simp [wireResetWires, wireResetLeaf, observedLeaf, observedKrausLeaves]
  | cons j js ih =>
    rw [wire_reset_leaf_cons, ih]
    simp [List.reverse_cons, List.prod_append]

private theorem wire_reset_product (n : ℕ) (js : List (Fin n)) (hjs : js.Nodup)
    (A : Fin n → Operator 2) :
    (js.reverse.map (fun j => tensorPauliWireGate n j (A j))).prod =
      tensorPauliProduct n (fun j => if j ∈ js then A j else 1) := by
  induction js with
  | nil => simp [tensorPauliProduct_one]
  | cons j js ih =>
    rw [List.nodup_cons] at hjs
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [ih hjs.2, tensorPauliWireGate, tensorPauliProduct_mul]
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      simp [hjs.1]
    · simp [hk]

private theorem wire_reset_tensor_kraus (n : ℕ) (b : Reg n) :
    tensorPauliProduct n (fun j => resetBitKraus (b j)) =
      resetKraus (wireResetZero n) (bitVecEquiv n b) := by
  ext i k
  let x := (bitVecEquiv n).symm i
  let y := (bitVecEquiv n).symm k
  have hentry : tensorPauliProduct n (fun j => resetBitKraus (b j)) i k =
      ∏ j, if x j = false ∧ y j = b j then (1 : ℂ) else 0 := by
    dsimp only [x, y]
    simp only [tensorPauliProduct, relabelGate, Matrix.reindex_apply,
      Matrix.submatrix_apply, pauliProductDensity, Matrix.of_apply]
    simp_rw [reset_bit_kraus_apply]
  rw [hentry]
  have hi : i = wireResetZero n ↔ x = ZeroStr n := by
    rw [← (bitVecEquiv n).symm.injective.eq_iff]
    simp [x, wireResetZero]
  have hk : k = bitVecEquiv n b ↔ y = b := by
    rw [← (bitVecEquiv n).symm.injective.eq_iff]
    simp [y]
  change _ = if i = wireResetZero n ∧ k = bitVecEquiv n b then 1 else 0
  simp only [hi, hk]
  by_cases hx : x = ZeroStr n
  · by_cases hy : y = b
    · simp [hx, hy, ZeroStr]
    · have hp : (∏ j, if x j = false ∧ y j = b j then (1 : ℂ) else 0) = 0 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hx, ZeroStr, hj])
      simpa [hx, hy] using hp
  · have hp : (∏ j, if x j = false ∧ y j = b j then (1 : ℂ) else 0) = 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      have hfalse : x j ≠ false := by simpa [ZeroStr] using hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hfalse])
    simpa [hx] using hp

private theorem wire_reset_actual_kraus (n : ℕ) (b : Reg n) :
    (observedLeaf 1 (wireResetProgram n) (wireResetLeafEquiv n b)).operator =
      resetKraus (wireResetZero n) (bitVecEquiv n b) := by
  change (observedLeaf 1 (wireResetWires n (List.ofFn id))
    (wireResetLeaf n (List.ofFn id) b)).operator = _
  rw [wire_reset_leaf_operator_product,
    wire_reset_product n (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id)]
  simpa [List.mem_ofFn] using wire_reset_tensor_kraus n b

/-- Every actual reset leaf is indexed by its measured input bit string.
This exposes the existing program calculation without making its internal
leaf-order encoding part of the public interface. -/
theorem wire_reset_leaf_encoding (n : ℕ) :
    ∃ e : Reg n ≃ Fin (observedLeafCount (wireResetProgram n)),
      ∀ b : Reg n,
        (observedLeaf 1 (wireResetProgram n) (e b)).operator =
          resetKraus (wireResetZero n) (bitVecEquiv n b) :=
  ⟨wireResetLeafEquiv n, wire_reset_actual_kraus n⟩

/-- The forgotten actual program equals the earlier full-basis reset, on every
operator, including unnormalized and nonpositive inputs. -/
theorem wire_reset_map_eq (n : ℕ) (A : Operator (2 ^ n)) :
    wireResetMap n A = resetMap (wireResetZero n) A := by
  change (wireResetInstrument n).forget.map A = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  have hs := (wireResetLeafEquiv n).sum_comp
    (fun i => (wireResetInstrument n).branch i A)
  rw [← hs]
  simp only [wireResetInstrument, observedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch,
    wire_reset_actual_kraus]
  have hb := (bitVecEquiv n).sum_comp
    (fun i => resetKraus (wireResetZero n) i * A * (resetKraus (wireResetZero n) i)ᴴ)
  rw [hb]
  change (∑ i, (basisReset (wireResetZero n)).branch i A) = _
  exact (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply (basisReset (wireResetZero n)) A).symm

/-- No product-state premise is needed to preserve all old reference records. -/
theorem wire_reset_reference_eq (n R : ℕ)
    (σ : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ) :
    tensorLeft (wireResetMap n) σ =
      TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero n))) (Matrix.traceLeft σ) := by
  have he : wireResetMap n = resetMap (wireResetZero n) := by
    apply LinearMap.ext
    exact wire_reset_map_eq n
  rw [he]
  exact reset_reference_eq _ _

end QuantumAlgorithmResearch.DenseHistory
