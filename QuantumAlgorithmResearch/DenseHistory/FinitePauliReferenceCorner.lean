import QuantumAlgorithmResearch.DenseHistory.FinitePauliCornerHermitian
import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceApproximation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
The reference PREPARE / actual SELECT corner on the actual fresh-auxiliary
frame. The physical sectors below are cleanInput on freshPoint, with the
original n data wires. Their identification with actual placed reference
leaves includes all comparison and PREPARE spare wires. The SELECT sector
identities are derived from select_lookup_basis, rather than supplied as a
successful-source hypothesis. Only positive mass is needed to identify the
reference PREPARE with its normalized target.

Reference PREPARE is a proof object, not a free circuit constructor. No full dirty-space SELECT Hermiticity
or fixed-alphabet implementation is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliReferenceCorner

open Matrix

open TaylorFiniteInstructions TaylorTreeAddresses
open FinitePauliSourceWord FinitePauliComparisonAction FinitePauliSelectAction
open FinitePauliSelectDiagonal FinitePauliCornerHermitian
open PauliDyadicWeights hiding labelWidth
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A physical label sector, including all zero comparison and spare wires. -/
noncomputable def sectorPoint (q n : ℕ) (x : Reg q) (d : Reg n) :
    Reg (wireCount q n) := cleanInput q n (freshPoint q n d) x

noncomputable def sectorFrame (q n : ℕ) (x : Reg q) :
    Matrix (Reg (wireCount q n)) (Reg n) ℂ :=
  Matrix.of (fun z d => Qatlib.Foundations.PureStateMath.Ket (sectorPoint q n x d) z)

theorem sectorPoint_label (q n : ℕ) (x : Reg q) (d : Reg n) :
    labelRead q n (sectorPoint q n x d)=x := by
  funext i
  have he : labelWire q n i=comparisonPlacement q n
      (⟨i.val,by have hi:=i.isLt; dsimp [prefixWidth]; omega⟩ : Fin (prefixWidth q)) := by
    apply Fin.ext
    rfl
  change cleanInput q n (freshPoint q n d) x (labelWire q n i)=x i
  rw [he]
  exact filledInput_label q n (freshPoint q n d) x false i

theorem sectorPoint_data (q n : ℕ) (x : Reg q) (d : Reg n) :
    dataRead q n (sectorPoint q n x d)=d := by
  funext i
  change filledInput q n (freshPoint q n d) x false (dataWire q n i)=d i
  rw [filledInput_data]
  exact freshPoint_data q n d i

theorem sectorPoint_injective (q n : ℕ) (x : Reg q) :
    Function.Injective (sectorPoint q n x) := by
  intro d e h
  have hh := congrArg (dataRead q n) h
  simpa only [sectorPoint_data] using hh

theorem sectorPoint_ne (q n : ℕ) (x y : Reg q) (hxy : x≠y) (d e : Reg n) :
    sectorPoint q n x d≠sectorPoint q n y e := by
  intro h
  apply hxy
  have hh := congrArg (labelRead q n) h
  simpa only [sectorPoint_label] using hh

/-- Physical equality uses both auxiliary cleanliness and the original data
reader; no resize or quotient of a physical wire index is used. -/
theorem freshPoint_of_aux_zero (q n : ℕ) (s : Reg (wireCount q n))
    (hs : ∀ w : Fin (wireCount q n),w.val<auxWidth q → s w=false) :
    s=freshPoint q n (dataRead q n s) := by
  funext w
  by_cases hw : w.val<auxWidth q
  · rw [freshPoint_aux q n _ w hw,hs w hw]
  · let i : Fin n := ⟨w.val-auxWidth q,by
      have hb:=w.isLt
      dsimp [wireCount] at hb
      omega⟩
    have he : w=dataWire q n i := by
      apply Fin.ext
      change w.val=auxWidth q+(w.val-auxWidth q)
      omega
    rw [he,freshPoint_data]
    rfl

theorem pickedOutput_fresh (q n : ℕ) (oe : Option (Entry n)) (d : Reg n) :
    pickedOutput q n oe (freshPoint q n d)=
      freshPoint q n (dataRead q n (pickedOutput q n oe (freshPoint q n d))) := by
  apply freshPoint_of_aux_zero
  intro w hw
  rw [pickedOutput_aux q n oe _ w hw,freshPoint_aux q n d w hw]

/-- Identification of an actual placed reference leaf, including its zero
PREPARE work wires, with the physical clean sector used by actual SELECT. -/
theorem reference_leaf_sector (q n : ℕ) (d : Reg n) (l : ℕ) :
    TaylorPreparationPlacement.leaf q 0 0 n (freshPoint q n d) l=
      sectorPoint q n (booleanWordEncode q l) d := by
  funext w
  by_cases hp : w.val<prefixWidth q
  · let i : Fin (prefixWidth q) := ⟨w.val,hp⟩
    have he : comparisonPlacement q n i=w := by apply Fin.ext; rfl
    rw [sectorPoint,← he]
    change TaylorPreparationPlacement.leaf q 0 0 n (freshPoint q n d) l
        (comparisonPlacement q n i)=filledInput q n (freshPoint q n d)
        (booleanWordEncode q l) false (comparisonPlacement q n i)
    rw [filledInput_prefix]
    by_cases hi : i.val<q
    · let j : Fin q := ⟨i.val,hi⟩
      have hj : comparisonPlacement q n i=TaylorPreparationPlacement.lengthWire q 0 0 n j := by
        apply Fin.ext
        exact (TaylorPreparationPlacement.placement_length q 0 0 n j).symm
      rw [hj]
      have h := congrFun (TaylorPreparationPlacement.leaf_length_bits q 0 0 n
        (freshPoint q n d) l) j
      simpa only [TaylorPreparationPlacement.readLength,prefixBits,booleanDAGInput,dif_pos hi] using h
    · rw [TaylorPreparationPlacement.leaf_comparison_zero q 0 0 n _ l _
        (show q≤(comparisonPlacement q n i).val by change q ≤ i.val; omega)
        (show (comparisonPlacement q n i).val<TaylorPreparationPlacement.compareWidth q from i.isLt)]
      simp [prefixBits,booleanDAGInput,hi]
  · rw [sectorPoint,cleanInput,filledInput_tail q n _ _ false w (by omega)]
    by_cases ha : w.val<auxWidth q
    · rw [freshPoint_aux q n d w ha]
      let i : Fin (q-2) := ⟨w.val-prefixWidth q,by
        dsimp [auxWidth,TaylorPreparationPlacement.bankOffset] at ha
        change w.val<TaylorPreparationPlacement.compareWidth q+(q-2) at ha
        change ¬w.val<TaylorPreparationPlacement.compareWidth q at hp
        change w.val-TaylorPreparationPlacement.compareWidth q<q-2
        omega⟩
      have he : TaylorPreparationPlacement.prepareWorkWire q 0 0 n i=w := by
        apply Fin.ext
        rw [TaylorPreparationPlacement.prepareWorkWire_val]
        change TaylorPreparationPlacement.compareWidth q+(w.val-prefixWidth q)=w.val
        change ¬w.val<TaylorPreparationPlacement.compareWidth q at hp
        change TaylorPreparationPlacement.compareWidth q+(w.val-TaylorPreparationPlacement.compareWidth q)=w.val
        omega
      rw [← he]
      exact TaylorPreparationPlacement.leaf_prepare_work_zero q 0 0 n _ l i
    · exact TaylorPreparationPlacement.leaf_bankData_retained q 0 0 n _ l w (by
        change auxWidth q≤w.val
        omega)

private theorem pointFrame_corner {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (f g : I → H) (M : Matrix H H ℂ) (i j : I) :
    compress (Matrix.of (fun y k => Qatlib.Foundations.PureStateMath.Ket (f k) y)) M
      (Matrix.of (fun y k => Qatlib.Foundations.PureStateMath.Ket (g k) y)) i j=M (f i) (g j) := by
  unfold compress
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Qatlib.Foundations.PureStateMath.Ket,
    apply_ite,star_one,star_zero]
  have hs : ∀ y : H,
      (∑ z : H,(if z=f i then (1:ℂ) else 0)*M z y)=M (f i) y :=
    fun y => sum_fiber_mul_left (f i) (fun z => M z y)
  simp only [hs]
  simpa only [mul_ite] using sum_fiber_mul_right (g j) (fun y => M (f i) y)

private theorem ket_column {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℂ) (i j : H) : ApplyGate M (Qatlib.Foundations.PureStateMath.Ket j) i=M i j := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- Literal actual SELECT column on this physical clean sector. -/
theorem select_sector_basis {n : ℕ} (p : Packet n) (x : Reg (labelWidth p)) (d : Reg n) :
    ApplyGate (FinitePauliSelectDiagonal.selectMatrix p)
      (Qatlib.Foundations.PureStateMath.Ket (sectorPoint (labelWidth p) n x d))=
      pickedPhase (labelWidth p) n p.entries[booleanWordLSBValue (labelWidth p) x]?
        (freshPoint (labelWidth p) n d) •
        Qatlib.Foundations.PureStateMath.Ket (sectorPoint (labelWidth p) n x
          (dataRead (labelWidth p) n
            (pickedOutput (labelWidth p) n p.entries[booleanWordLSBValue (labelWidth p) x]?
              (freshPoint (labelWidth p) n d)))) := by
  have h := select_lookup_basis p x (freshPoint (labelWidth p) n d)
  rw [pickedOutput_fresh] at h
  simpa only [runWord,run_reflectionCompile,FinitePauliSelectDiagonal.selectMatrix,sectorPoint] using h

/-- The actual SELECT retains labels exactly, so different raw labels have
zero cross-corner. This does not assert any dirty-space Hermitian extension. -/
theorem sector_cross {n : ℕ} (p : Packet n) (x y : Reg (labelWidth p)) (hxy : x≠y) :
    compress (sectorFrame (labelWidth p) n x) (FinitePauliSelectDiagonal.selectMatrix p)
      (sectorFrame (labelWidth p) n y)=0 := by
  ext i j
  simp only [sectorFrame]
  rw [pointFrame_corner]
  have h := congrFun (select_sector_basis p y j) (sectorPoint (labelWidth p) n x i)
  rw [ket_column] at h
  simpa only [Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,
    if_neg (sectorPoint_ne (labelWidth p) n x y hxy i _),mul_zero,Matrix.zero_apply] using h

/-- Its diagonal is the actual same-n signed Pauli decoder (or default I). -/
theorem sector_diagonal {n : ℕ} (p : Packet n) (x : Reg (labelWidth p)) :
    compress (sectorFrame (labelWidth p) n x) (FinitePauliSelectDiagonal.selectMatrix p)
      (sectorFrame (labelWidth p) n x)=
      pickedMatrix p.entries[booleanWordLSBValue (labelWidth p) x]? := by
  ext i j
  simp only [sectorFrame]
  rw [pointFrame_corner]
  have hs := congrFun (select_sector_basis p x j) (sectorPoint (labelWidth p) n x i)
  rw [ket_column] at hs
  have hd : dataRead (labelWidth p) n (freshPoint (labelWidth p) n j)=j := by
    funext w
    exact freshPoint_data (labelWidth p) n j w
  have hm := congrFun (pickedMatrix_column (labelWidth p) n
    p.entries[booleanWordLSBValue (labelWidth p) x]? (freshPoint (labelWidth p) n j)) i
  rw [hd,ket_column] at hm
  have he (d : Reg n) : sectorPoint (labelWidth p) n x i=sectorPoint (labelWidth p) n x d ↔ i=d :=
    (sectorPoint_injective (labelWidth p) n x).eq_iff
  simp only [Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,he] at hs hm
  exact hs.trans hm.symm

/-- The reference PREPARE frame is expanded using its actual placed leaves. -/
theorem reference_prepared_frame {n : ℕ} (p : Packet n) (hW : 0 < mass p) :
    referenceMatrix p*frame0 (labelWidth p) n=
      ∑ l : Fin (2^labelWidth p),TaylorReferenceLCU.amplitude (weights p) l •
        sectorFrame (labelWidth p) n (booleanWordEncode (labelWidth p) l.val) := by
  dsimp only [labelWidth] at *
  ext z d
  have h := congrFun (TaylorPreparationPlacement.reference_run_background (weights p) 0 0 n
    (freshPoint (labelWidth p) n d) hW) z
  dsimp only [labelWidth] at h
  rw [TaylorPreparationPlacement.placed_target_sum] at h
  simp_rw [reference_leaf_sector] at h
  simp only [freshPoint_cleanBackground] at h
  erw [Matrix.mul_apply]
  erw [Matrix.sum_apply]
  simpa only [referenceMatrix,frame0,sectorFrame,labelWidth,Matrix.mul_apply,Matrix.of_apply,
    ApplyGate,Matrix.mulVec,dotProduct,run_reflectionCompile,Finset.sum_apply,
    Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,TaylorReferenceLCU.amplitude,
    Qatlib.Foundations.PureStateMath.Ket,TaylorPreparationPlacement.wireCount,
    FinitePauliSourceWord.wireCount,FinitePauliSourceWord.auxWidth,
    Nat.mul_zero,Nat.add_zero] using h

private theorem encode_injective (q : ℕ) :
    Function.Injective (fun l : Fin (2^q) => booleanWordEncode q l.val) := by
  intro l k h
  apply Fin.ext
  have hv := congrArg (booleanWordLSBValue q) h
  simpa only [boolean_word_encode_value,Nat.mod_eq_of_lt l.isLt,Nat.mod_eq_of_lt k.isLt] using hv

private theorem compress_sum_diagonal {H I J : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : J → Matrix H I ℂ) (M : Matrix H H ℂ) (a : J → ℂ)
    (hoff : ∀ j k,j≠k → compress (F j) M (F k)=0) :
    compress (∑ j,a j • F j) M (∑ j,a j • F j)=
      ∑ j,(star (a j)*a j) • compress (F j) M (F j) := by
  have hexpand : compress (∑ j,a j • F j) M (∑ j,a j • F j)=
      ∑ j,∑ k,(star (a j)*a k) • compress (F j) M (F k) := by
    simp only [compress,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (a k) (star (a j))]
  rw [hexpand]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_eq_single j
  · intro k _ hkj
    rw [hoff j k (Ne.symm hkj),smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

noncomputable def referenceCorner {n : ℕ} (p : Packet n) : Matrix (Reg n) (Reg n) ℂ :=
  compress (frame0 (labelWidth p) n)
    ((referenceMatrix p)ᴴ*FinitePauliSelectDiagonal.selectMatrix p*referenceMatrix p)
    (frame0 (labelWidth p) n)

/-- Exact physical reference corner, including zero weights and raw padding
labels. All SELECT blocks are derived above from the actual emitted word. -/
theorem reference_probability_corner {n : ℕ} (p : Packet n) (hW : 0 < mass p) :
    referenceCorner p=
      ∑ l : Fin (2^labelWidth p),
        (((weights p).getD l.val 0:ℝ)/(mass p:ℝ):ℂ) • pickedMatrix p.entries[l.val]? := by
  have hc : referenceCorner p=
      compress (referenceMatrix p*frame0 (labelWidth p) n)
        (FinitePauliSelectDiagonal.selectMatrix p)
        (referenceMatrix p*frame0 (labelWidth p) n) := by
    simp only [referenceCorner,compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hc,reference_prepared_frame p hW,compress_sum_diagonal]
  · apply Finset.sum_congr rfl
    intro l _
    rw [sector_diagonal,TaylorReferenceLCU.amplitude_born,
      boolean_word_encode_value,Nat.mod_eq_of_lt l.isLt]
    rfl
  · intro l k hlk
    exact sector_cross p _ _ (fun h => hlk (encode_injective (labelWidth p) h))

private theorem lookup_sum {A B : Type*} [AddCommMonoid B] (f : Option A → B)
    (hzero : f none=0) (es : List A) (M : ℕ) (hcover : es.length≤M) :
    (∑ l : Fin M,f es[l.val]?)=(es.map (fun e => f (some e))).sum := by
  induction es generalizing M with
  | nil => simp [hzero]
  | cons e es ih =>
    cases M with
    | zero => simp only [List.length_cons] at hcover; omega
    | succ M =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,List.getElem?_cons_zero,Fin.val_succ,List.getElem?_cons_succ,
        List.map_cons,List.sum_cons]
      rw [ih M (by simpa only [List.length_cons,Nat.add_le_add_iff_right] using hcover)]

/-- The physical probability sum is exactly the cached finite signed Pauli
table divided by its own total natural mass; padded identity contributes zero. -/
theorem reference_table_corner {n : ℕ} (p : Packet n) (hW : 0 < mass p) :
    referenceCorner p=(p.entries.map (fun e =>
      (((weight e:ℝ)/(mass p:ℝ):ℝ):ℂ) • pickedMatrix (some e))).sum := by
  rw [reference_probability_corner p hW]
  let f : Option (Entry n) → Matrix (Reg n) (Reg n) ℂ := fun oe =>
    ((((oe.map weight).getD 0:ℝ)/(mass p:ℝ):ℝ):ℂ) • pickedMatrix oe
  have hw (l : ℕ) : (weights p).getD l 0=(p.entries[l]?.map weight).getD 0 := by
    simp only [weights,List.getD_eq_getElem?_getD,List.getElem?_map]
  simp_rw [hw]
  have hc : p.entries.length≤2^labelWidth p := by
    have hh := TaylorPrefixMasses.width_covers (weights p)
    simpa only [weights,List.length_map,labelWidth] using hh
  simpa [f,Complex.ofReal_div] using lookup_sum f (by simp [f]) p.entries _ hc

private theorem scaled_entry {n : ℕ} (p : Packet n) (hD : 0<p.denominator)
    (hW : 0 < mass p) (e : Entry n) :
    (scale p:ℝ) • ((((weight e:ℝ)/(mass p:ℝ):ℝ):ℂ) • pickedMatrix (some e))=
      (coefficient p.denominator e:ℝ) • pauliWordOp n (word e.tag) := by
  have hm : (mass p:ℚ)≠0 := by exact_mod_cast (ne_of_gt hW)
  have hd : (p.denominator:ℚ)≠0 := by exact_mod_cast (ne_of_gt hD)
  have hcoeff : scale p*((weight e:ℚ)/(mass p:ℚ))*
      (if negative e then (-1:ℚ) else 1)=coefficient p.denominator e := by
    rw [scale]
    calc
      ((mass p:ℚ)/p.denominator)*((weight e:ℚ)/(mass p:ℚ))*
          (if negative e then (-1:ℚ) else 1)=
          (if negative e then (-1:ℚ) else 1)*(weight e:ℚ)/p.denominator := by
        field_simp [hm,hd]
      _=coefficient p.denominator e := signed_weight _ hD e
  have hr : (scale p:ℝ)*((weight e:ℝ)/(mass p:ℝ))*
      (if negative e then (-1:ℝ) else 1)=(coefficient p.denominator e:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,apply_ite,
      Rat.cast_neg,Rat.cast_one] using congrArg (fun z : ℚ => (z:ℝ)) hcoeff
  ext i j
  simp only [pickedMatrix,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have hc : ((scale p:ℝ):ℂ)*(((weight e:ℝ)/(mass p:ℝ):ℝ):ℂ)*
      (if negative e then (-1:ℂ) else 1)=((coefficient p.denominator e:ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul,apply_ite,Complex.ofReal_neg,Complex.ofReal_one]
      using congrArg (fun z : ℝ => (z:ℂ)) hr
  calc
    _=(((scale p:ℝ):ℂ)*(((weight e:ℝ)/(mass p:ℝ):ℝ):ℂ)*
        (if negative e then (-1:ℂ) else 1))*pauliWordOp n (word e.tag) i j := by ring
    _=_ := by rw [hc]

/-- The actual packet scale times this actual reference corner reconstructs
the same packet's signed rational cut. Denominator positivity is finite input
admissibility and is proved by produce_denominator_pos for every real producer. -/
theorem scaled_reference_corner {n : ℕ} (p : Packet n) (hD : 0<p.denominator)
    (hW : 0 < mass p) :
    (scale p:ℝ) • referenceCorner p=reconstructedCut p := by
  rw [reference_table_corner p hW,reconstructedCut]
  have hs (es : List (Entry n)) :
      (scale p:ℝ) • (es.map (fun e =>
        (((weight e:ℝ)/(mass p:ℝ):ℝ):ℂ) • pickedMatrix (some e))).sum=
        (es.map (fun e => (coefficient p.denominator e:ℝ) •
          pauliWordOp n (word e.tag))).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,smul_add,scaled_entry p hD hW e,ih]
  exact hs p.entries

/-- The actual ordinary-word fresh corner approximates this exact physical
reference corner. The true frame is constructed here, not passed as a law. -/
theorem actual_corner_error {n : ℕ} (p : Packet n) (kH : ℕ) :
    ‖actualCorner p kH-referenceCorner p‖≤2*(1/(2:ℝ)^kH) := by
  exact FinitePauliSourceApproximation.compression_error p kH
    (frame0 (labelWidth p) n) (frame0_isometry (labelWidth p) n)

/-- Bias of the actual fresh-corner Hamiltonian relative to the same finite
reconstructed cut, before separately charged fixed-alphabet approximation. -/
theorem tildeHamiltonian_error {n : ℕ} (p : Packet n) (kH : ℕ)
    (hD : 0<p.denominator) (hW : 0 < mass p) :
    ‖tildeHamiltonian p kH-reconstructedCut p‖≤2*(scale p:ℝ)*(1/(2:ℝ)^kH) := by
  rw [← scaled_reference_corner p hD hW]
  exact FinitePauliSourceApproximation.scaled_compression_error p kH
    (frame0 (labelWidth p) n) (frame0_isometry (labelWidth p) n)

end QuantumAlgorithmResearch.DenseHistory.FinitePauliReferenceCorner
