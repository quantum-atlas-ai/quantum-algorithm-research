import QuantumAlgorithmResearch.DenseHistory.PauliFiniteInputEvolution
import QuantumAlgorithmResearch.DenseHistory.TaylorFrameReflection
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-!
Complete coordinates of the actual Pauli evolution initial embedding. The
actual source-bank seed is zero, the actual initialPoint has zero prefix and
banks, and the actual OAA scratchFrame appends zero scratch. The original n
data wires remain exactly where the actual layout puts them.

The point and its data-wire injection below are computable finite coordinate
data. Matrix frames are proof objects. No input-state action, successful
source law, equality of distinct parameter layouts, or per-round resetting
is assumed. This is an initialization/coordinate theorem, not a claim that
an approximate evolved old workspace is exactly reset.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteZeroFrame

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- m real old auxiliaries, n original data bits, w appended OAA work bits. -/
def zeroPoint (m n w : ℕ) (d : Reg n) : Reg (m+n+w) :=
  (regAppendEquiv (m+n) w).symm ((regAppendEquiv m n).symm (ZeroStr m,d),ZeroStr w)

/-- This is an actual original-data address; no reduction or resize is used. -/
def dataEmbedding (m n w : ℕ) : Fin n ↪ Fin (m+n+w) where
  toFun i := Fin.castAdd w (Fin.natAdd m i)
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change m+i.val=m+j.val at hv
    omega

@[simp] theorem dataEmbedding_val (m n w : ℕ) (i : Fin n) :
    (dataEmbedding m n w i).val=m+i.val := rfl

theorem zeroPoint_before (m n w : ℕ) (d : Reg n) (i : Fin m) :
    zeroPoint m n w d (Fin.castAdd w (Fin.castAdd n i))=false := by
  change ((regAppendEquiv m n
    (regAppendEquiv (m+n) w (zeroPoint m n w d)).1).1 i)=false
  simp only [zeroPoint,Equiv.apply_symm_apply,ZeroStr]

theorem zeroPoint_data (m n w : ℕ) (d : Reg n) (i : Fin n) :
    zeroPoint m n w d (dataEmbedding m n w i)=d i := by
  change ((regAppendEquiv m n
    (regAppendEquiv (m+n) w (zeroPoint m n w d)).1).2 i)=d i
  simp only [zeroPoint,Equiv.apply_symm_apply]

theorem zeroPoint_scratch (m n w : ℕ) (d : Reg n) (i : Fin w) :
    zeroPoint m n w d (Fin.natAdd (m+n) i)=false := by
  change (regAppendEquiv (m+n) w (zeroPoint m n w d)).2 i=false
  simp only [zeroPoint,Equiv.apply_symm_apply,ZeroStr]

theorem zeroPoint_injective (m n w : ℕ) : Function.Injective (zeroPoint m n w) := by
  intro d e h
  funext i
  have hi := congrFun h (dataEmbedding m n w i)
  simpa only [zeroPoint_data] using hi

theorem zeroPoint_before_range (m n w : ℕ) (d : Reg n) (i : Fin (m+n+w))
    (hi : i.val < m) : zeroPoint m n w d i=false := by
  let j : Fin m := ⟨i.val,hi⟩
  have he : Fin.castAdd w (Fin.castAdd n j)=i := by apply Fin.ext; rfl
  rw [← he]
  exact zeroPoint_before m n w d j

theorem zeroPoint_scratch_range (m n w : ℕ) (d : Reg n) (i : Fin (m+n+w))
    (hi : m+n ≤ i.val) : zeroPoint m n w d i=false := by
  let j : Fin w := ⟨i.val-(m+n),by have hb:=i.isLt; omega⟩
  have he : Fin.natAdd (m+n) j=i := by
    apply Fin.ext
    change m+n+(i.val-(m+n))=i.val
    omega
  rw [← he]
  exact zeroPoint_scratch m n w d j

/-- All non-data coordinates, including the appended work interval, are zero. -/
theorem zeroPoint_nondata (m n w : ℕ) (d : Reg n) (i : Fin (m+n+w))
    (hi : ¬(m ≤ i.val ∧ i.val < m+n)) : zeroPoint m n w d i=false := by
  by_cases hb : i.val < m
  · exact zeroPoint_before_range m n w d i hb
  · exact zeroPoint_scratch_range m n w d i (by omega)

/-- A complete computational coordinate formula on the entire physical word. -/
theorem zeroPoint_coordinate (m n w : ℕ) (d : Reg n) (i : Fin (m+n+w)) :
    zeroPoint m n w d i=
      if hi : m ≤ i.val ∧ i.val < m+n then d ⟨i.val-m,by omega⟩ else false := by
  by_cases hi : m ≤ i.val ∧ i.val < m+n
  · rw [dif_pos hi]
    let j : Fin n := ⟨i.val-m,by omega⟩
    have he : dataEmbedding m n w j=i := by
      apply Fin.ext
      change m+(i.val-m)=i.val
      omega
    have hd := zeroPoint_data m n w d j
    rw [he] at hd
    exact hd
  · rw [dif_neg hi]
    exact zeroPoint_nondata m n w d i hi

noncomputable def zeroFrame (m n w : ℕ) : Matrix (Reg (m+n+w)) (Reg n) ℂ :=
  Matrix.of (fun z d => Qatlib.Foundations.PureStateMath.Ket (zeroPoint m n w d) z)

theorem zeroFrame_ket (m n w : ℕ) (d : Reg n) :
    zeroFrame m n w *ᵥ Qatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (zeroPoint m n w d) := by
  funext z
  change (∑ e,zeroFrame m n w z e*(if e=d then (1:ℂ) else 0))=Qatlib.Foundations.PureStateMath.Ket (zeroPoint m n w d) z
  simpa only [zeroFrame,Matrix.of_apply] using
    sum_fiber_mul_right d (fun e => zeroFrame m n w z e)

/-- The actual bank background at the all-zero seed is itself all zero.
The proof reads all regions, including empty banks and empty data. -/
theorem background_zero (q K a n : ℕ) :
    TaylorReferenceLCU.background q K a n (ZeroStr a) (ZeroStr n)=
      ZeroStr (TaylorSelectStage.wireCount q K a n) := by
  apply (TaylorStageAction.stageReadEquiv q K a n).injective
  rw [TaylorReferenceLCU.background,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rfl
  · apply Prod.ext
    · funext i
      rfl
    · apply Prod.ext
      · funext s b
        rfl
      · funext i
        rfl

theorem auxPattern_zero (q K a : ℕ) :
    TaylorFrameReflection.auxPattern q K a (ZeroStr a)=
      ZeroStr (TaylorFrameReflection.auxWidth q K a) := by
  unfold TaylorFrameReflection.auxPattern TaylorActualLCU.initialPoint
  rw [background_zero]
  funext i
  simp [TaylorPreparationPlacement.cleanBackground,ZeroStr]

/-- Coordinates of the actual point, from the real public initialPoint
reader theorem; this is not a new initial-state promise. -/
theorem initialPoint_zero_coordinates (q K a n : ℕ) (d : Reg n) :
    regAppendEquiv (TaylorFrameReflection.auxWidth q K a) n
        (TaylorActualLCU.initialPoint q K a n (ZeroStr a) d)=
      (ZeroStr (TaylorFrameReflection.auxWidth q K a),d) := by
  rw [TaylorFrameReflection.initialPoint_coordinates,auxPattern_zero]

theorem initialPoint_zero (q K a n : ℕ) (d : Reg n) :
    TaylorActualLCU.initialPoint q K a n (ZeroStr a) d=
      (regAppendEquiv (TaylorFrameReflection.auxWidth q K a) n).symm
        (ZeroStr (TaylorFrameReflection.auxWidth q K a),d) := by
  apply (regAppendEquiv (TaylorFrameReflection.auxWidth q K a) n).injective
  rw [initialPoint_zero_coordinates,Equiv.apply_symm_apply]

/-- Complete rectangular frame identity, with each actual width kept.
No identification of frames with different K or coefficient packets is made. -/
theorem scratch_initialFrame_zero (weights : List ℕ) (K a n : ℕ) :
    TaylorCoherentOAA.scratchFrame (TaylorPrefixMasses.width weights) K a n *
        TaylorReferenceLCU.initialFrame weights K a n (ZeroStr a)=
      zeroFrame (TaylorFrameReflection.auxWidth (TaylorPrefixMasses.width weights) K a) n
        (TaylorFrameReflection.scratchWidth (TaylorPrefixMasses.width weights) K a) := by
  ext z d
  simp only [Matrix.mul_apply,TaylorCoherentOAA.scratchFrame,TaylorQueryPrefixLift.cleanFrame,
    TaylorReferenceLCU.initialFrame,Matrix.of_apply]
  change (∑ x,
    Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv
      (TaylorFrameReflection.auxWidth (TaylorPrefixMasses.width weights) K a+n)
      (TaylorFrameReflection.scratchWidth (TaylorPrefixMasses.width weights) K a)).symm
        (x,ZeroStr (TaylorFrameReflection.scratchWidth (TaylorPrefixMasses.width weights) K a))) z *
      (if x=TaylorActualLCU.initialPoint (TaylorPrefixMasses.width weights) K a n (ZeroStr a) d
        then (1:ℂ) else 0))= _
  rw [sum_fiber_mul_right]
  simp only [initialPoint_zero,zeroFrame,Matrix.of_apply,zeroPoint]

def oldAux {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) : ℕ :=
  TaylorFrameReflection.auxWidth (FinitePauliEvolution.outerWidth p T s)
    (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p)

def oaaWork {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) : ℕ :=
  TaylorFrameReflection.scratchWidth (FinitePauliEvolution.outerWidth p T s)
    (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p)

def point {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) (d : Reg n) :
    FinitePauliEvolution.Extended p T s := zeroPoint (oldAux p T s) n (oaaWork p T s) d

def dataWire {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) :
    Fin n ↪ Fin (TaylorFrameReflection.extendedWidth (FinitePauliEvolution.outerWidth p T s)
      (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p) n) :=
  dataEmbedding (oldAux p T s) n (oaaWork p T s)

theorem dataWire_val {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) (i : Fin n) :
    (dataWire p T s i).val=oldAux p T s+i.val := rfl

theorem physicalWidth_eq {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ) :
    TaylorFrameReflection.extendedWidth (FinitePauliEvolution.outerWidth p T s)
      (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p) n=
        oldAux p T s+n+oaaWork p T s := rfl

theorem embeddingFrame_eq_zeroFrame {n : ℕ} (p : PauliDyadicWeights.Packet n)
    (T : ℚ) (s : ℕ) :
    PauliFiniteInputEvolution.embeddingFrame p T s=
      zeroFrame (oldAux p T s) n (oaaWork p T s) := by
  exact scratch_initialFrame_zero (FinitePauliEvolution.table p T s)
    (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p) n

theorem embeddingFrame_entry {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ)
    (z : FinitePauliEvolution.Extended p T s) (d : Reg n) :
    PauliFiniteInputEvolution.embeddingFrame p T s z d=Qatlib.Foundations.PureStateMath.Ket (point p T s d) z := by
  rw [embeddingFrame_eq_zeroFrame]
  rfl

theorem embeddingFrame_ket {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ)
    (d : Reg n) : PauliFiniteInputEvolution.embeddingFrame p T s *ᵥ Qatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (point p T s d) := by
  rw [embeddingFrame_eq_zeroFrame]
  exact zeroFrame_ket (oldAux p T s) n (oaaWork p T s) d

theorem point_data {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ)
    (d : Reg n) (i : Fin n) : point p T s d (dataWire p T s i)=d i :=
  zeroPoint_data (oldAux p T s) n (oaaWork p T s) d i

theorem point_nondata {n : ℕ} (p : PauliDyadicWeights.Packet n) (T : ℚ) (s : ℕ)
    (d : Reg n)
    (i : Fin (TaylorFrameReflection.extendedWidth (FinitePauliEvolution.outerWidth p T s)
      (FinitePauliEvolution.truncation p T s) (FinitePauliEvolution.sourceAux p) n))
    (hi : ¬(oldAux p T s ≤ i.val ∧ i.val < oldAux p T s+n)) : point p T s d i=false :=
  zeroPoint_nondata (oldAux p T s) n (oaaWork p T s) d i hi

/-- Concrete input producer, with exactly its actual T-dependent packet and
the same internal total-evolution precision s+1. -/
def finitePoint (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (d : Reg n) : PauliFiniteInputEvolution.Extended n R hRn T s h J :=
  point (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1) d

def finiteDataWire (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    Fin n ↪ Fin (PauliFiniteInputEvolution.wireCount n R hRn T s h J) :=
  dataWire (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1)

theorem finiteFrame_entry (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (z : PauliFiniteInputEvolution.Extended n R hRn T s h J) (d : Reg n) :
    PauliFiniteInputEvolution.embeddingFrame
        (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1) z d=
      Qatlib.Foundations.PureStateMath.Ket (finitePoint n R hRn T s h J d) z :=
  embeddingFrame_entry _ T (s+1) z d

theorem finiteFrame_ket (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (d : Reg n) :
    PauliFiniteInputEvolution.embeddingFrame
        (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1) *ᵥ Qatlib.Foundations.PureStateMath.Ket d=
      Qatlib.Foundations.PureStateMath.Ket (finitePoint n R hRn T s h J d) :=
  embeddingFrame_ket _ T (s+1) d

theorem finitePoint_data (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (d : Reg n) (i : Fin n) :
    finitePoint n R hRn T s h J d (finiteDataWire n R hRn T s h J i)=d i :=
  point_data _ T (s+1) d i

theorem finitePoint_nondata (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (d : Reg n) (i : Fin (PauliFiniteInputEvolution.wireCount n R hRn T s h J))
    (hi : ¬∃ j : Fin n,finiteDataWire n R hRn T s h J j=i) :
    finitePoint n R hRn T s h J d i=false := by
  apply point_nondata
  intro hd
  apply hi
  let j : Fin n := ⟨i.val-oldAux (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1),by omega⟩
  refine ⟨j,?_⟩
  apply Fin.ext
  change oldAux (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1)+
    (i.val-oldAux (PauliFiniteInputEvolution.dataPacket n R hRn T s h J) T (s+1))=i.val
  omega

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteZeroFrame
