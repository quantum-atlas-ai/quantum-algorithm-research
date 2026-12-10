import QuantumAlgorithmResearch.DenseHistory.FinitePauliSelectDiagonal
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Hermitian clean corner of the actual finite Pauli source. The actual placed
PREPARE acts only on label/spare wires. Its explicit context expansion from
the all-fresh-auxiliary frame has every comparison node and flag zero, so
the actual clean-restriction self-adjoint SELECT theorem applies to its
whole output, including arbitrary coherent label/spare amplitudes.

The resulting corner is F0-adjoint * (P-adjoint S P) * F0 for the same actual
ordinary word and the actual all-aH-zero/original-n-data frame. No dirty-space
Hermiticity, normalized-corner success law or ideal PREPARE premise is used.
The actual source is unitary by its actual known-gate legality, giving the
corner contraction. Multiplication by the actual packet scale gives a
Hermitian Htilde of norm at most that scale.

No corner approximation to the rounded Hamiltonian,
compiler-bias, source-port or original-H approximation is asserted here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliCornerHermitian

open Matrix Qatlib
open TaylorFiniteInstructions TaylorTreeAddresses
open FinitePauliSourceWord FinitePauliComparisonAction FinitePauliSelectAction
open PauliDyadicWeights hiding labelWidth
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- All aH auxiliary bits are actually false; the original n data bits remain. -/
def freshPoint (q n : ℕ) (d : Reg n) : Reg (wireCount q n) := fun w =>
  if hw : w.val<auxWidth q then false
  else d ⟨w.val-auxWidth q,by have hb := w.isLt; dsimp [wireCount] at hb; omega⟩

theorem freshPoint_aux (q n : ℕ) (d : Reg n) (w : Fin (wireCount q n))
    (hw : w.val<auxWidth q) : freshPoint q n d w=false := dif_pos hw

theorem freshPoint_data (q n : ℕ) (d : Reg n) (i : Fin n) :
    freshPoint q n d (dataWire q n i)=d i := by
  change (if h : auxWidth q+i.val<auxWidth q then false
    else d ⟨auxWidth q+i.val-auxWidth q,by have hi := i.isLt; omega⟩)=d i
  rw [dif_neg (by omega)]
  congr 1
  apply Fin.ext
  change auxWidth q+i.val-auxWidth q=i.val
  omega

theorem freshPoint_injective (q n : ℕ) : Function.Injective (freshPoint q n) := by
  intro d e h
  funext i
  have hi := congrFun h (dataWire q n i)
  simpa only [freshPoint_data] using hi

theorem freshPoint_append (q n : ℕ) (d : Reg n) :
    regAppendEquiv (auxWidth q) n (freshPoint q n d)=(ZeroStr (auxWidth q),d) := by
  apply Prod.ext
  · funext i
    rw [regAppendEquiv_apply_fst]
    exact freshPoint_aux q n d _ i.isLt
  · funext i
    rw [regAppendEquiv_apply_snd]
    exact freshPoint_data q n d i

/-- F0 is the actual fresh-prefix point-column frame on the physical wires. -/
noncomputable def frame0 (q n : ℕ) : Matrix (Reg (wireCount q n)) (Reg n) ℂ :=
  Matrix.of (fun z d => Qatlib.Foundations.PureStateMath.Ket (freshPoint q n d) z)

/-- Coordinate comparison with the usual fresh auxiliary fiber. This is a
proof-side row reader, not an extra physical register transform. -/
theorem frame0_coordinate (q n : ℕ) (z : Reg (wireCount q n)) (d : Reg n) :
    frame0 q n z d=encodingFiber (ZeroStr (auxWidth q))
      (regAppendEquiv (auxWidth q) n z) d := by
  have he : z=freshPoint q n d ↔
      regAppendEquiv (auxWidth q) n z=(ZeroStr (auxWidth q),d) := by
    constructor
    · intro h
      rw [h,freshPoint_append]
    · intro h
      exact (regAppendEquiv (auxWidth q) n).injective (h.trans (freshPoint_append q n d).symm)
  simp only [frame0,Matrix.of_apply,Qatlib.Foundations.PureStateMath.Ket,encodingFiber_apply,he]

theorem frame0_ket (q n : ℕ) (d : Reg n) : frame0 q n *ᵥ Qatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (freshPoint q n d) := by
  funext z
  change (∑ i,frame0 q n z i*(if i=d then (1:ℂ) else 0))=Qatlib.Foundations.PureStateMath.Ket (freshPoint q n d) z
  rw [sum_fiber_mul_right]
  rfl

theorem frame0_isometry (q n : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame0 q n) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext d e
  simp only [frame0,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  have hs (z : Reg (wireCount q n)) : star (Qatlib.Foundations.PureStateMath.Ket (freshPoint q n d) z)=Qatlib.Foundations.PureStateMath.Ket (freshPoint q n d) z :=
    by simp [Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [hs]
  unfold Qatlib.Foundations.PureStateMath.Ket
  rw [sum_fiber_mul_left]
  by_cases hde : d=e
  · subst e
    simp
  · have hne : freshPoint q n d≠freshPoint q n e := fun h => hde (freshPoint_injective q n h)
    simp only [hne,if_false,Matrix.one_apply_ne hde]

def comparisonClean (q n : ℕ) (s : Reg (wireCount q n)) : Prop :=
  ∀ w : Fin (wireCount q n), q≤w.val → w.val<prefixWidth q → s w=false

def labelWire (q n : ℕ) (i : Fin q) : Fin (wireCount q n) := ⟨i.val,by
  have hi := i.isLt
  dsimp [wireCount,auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth]
  omega⟩

def labelRead (q n : ℕ) (s : Reg (wireCount q n)) : Reg q := fun i => s (labelWire q n i)

/-- Exact recognition of the actual cleanInput coordinate description. -/
theorem cleanInput_self (q n : ℕ) (s : Reg (wireCount q n)) (hs : comparisonClean q n s) :
    cleanInput q n s (labelRead q n s)=s := by
  funext w
  by_cases hw : ∃ i : Fin (prefixWidth q), comparisonPlacement q n i=w
  · obtain ⟨i,rfl⟩ := hw
    change filledInput q n s (labelRead q n s) false (comparisonPlacement q n i)=_
    rw [filledInput_prefix]
    by_cases hi : i.val<q
    · simp only [prefixBits,booleanDAGInput,dif_pos hi,labelRead]
      congr 1
    · have hz : s (comparisonPlacement q n i)=false := hs _ (by change q ≤ i.val; omega) i.isLt
      simp [prefixBits,booleanDAGInput,hi,hz]
  · exact (wire_context_extend (prefixWidth q) (wireCount q n) (comparisonPlacement q n) s).2.1 _ w hw

theorem freshPoint_comparisonClean (q n : ℕ) (d : Reg n) : comparisonClean q n (freshPoint q n d) := by
  intro w hlo hhi
  apply freshPoint_aux
  dsimp [prefixWidth,auxWidth,TaylorPreparationPlacement.bankOffset,TaylorPreparationPlacement.compareWidth] at *
  omega

/-- Actual PREPARE wire context, retaining the complete outside background. -/
noncomputable def contextLabel (q n : ℕ) (s : Reg (wireCount q n))
    (u : Reg (physicalWidth q)) : Reg (wireCount q n) :=
  wireContextExtend (TaylorPreparationPlacement.placement q 0 0 n) s u

theorem contextLabel_label (q n : ℕ) (s : Reg (wireCount q n)) (u : Reg (physicalWidth q))
    (i : Fin q) : labelRead q n (contextLabel q n s u) i=u (outputWire q i) := by
  have h := (wire_context_extend (physicalWidth q) (wireCount q n)
    (TaylorPreparationPlacement.placement q 0 0 n) s).1 u (outputWire q i)
  have he : TaylorPreparationPlacement.placement q 0 0 n (outputWire q i)=labelWire q n i := by
    apply Fin.ext
    exact TaylorPreparationPlacement.placement_length q 0 0 n i
  exact (congrArg (fun w : Fin (wireCount q n) =>
    wireContextExtend (TaylorPreparationPlacement.placement q 0 0 n) s u w) he).symm.trans h

theorem contextLabel_data (q n : ℕ) (s : Reg (wireCount q n)) (u : Reg (physicalWidth q))
    (i : Fin n) : dataRead q n (contextLabel q n s u) i=dataRead q n s i := by
  have hout := TaylorPreparationPlacement.bankData_outside q 0 0 n (dataWire q n i)
    (show TaylorPreparationPlacement.bankOffset q≤(dataWire q n i).val by change auxWidth q≤auxWidth q+i.val; omega)
  exact (wire_context_extend (physicalWidth q) (wireCount q n)
    (TaylorPreparationPlacement.placement q 0 0 n) s).2.1 u _ hout

/-- PREPARE touches no comparison node/flag even for arbitrary local u. -/
theorem contextLabel_comparisonClean (q n : ℕ) (s : Reg (wireCount q n))
    (hs : comparisonClean q n s) (u : Reg (physicalWidth q)) :
    comparisonClean q n (contextLabel q n s u) := by
  intro w hlo hhi
  have hout := TaylorPreparationPlacement.comparison_outside q 0 0 n w hlo hhi
  have hc := (wire_context_extend (physicalWidth q) (wireCount q n)
    (TaylorPreparationPlacement.placement q 0 0 n) s).2.1 u w hout
  exact hc.trans (hs w hlo hhi)

theorem cleanInput_contextLabel (q n : ℕ) (s : Reg (wireCount q n))
    (hs : comparisonClean q n s) (u : Reg (physicalWidth q)) :
    cleanInput q n (contextLabel q n s u) (labelRead q n (contextLabel q n s u))=
      contextLabel q n s u :=
  cleanInput_self q n _ (contextLabel_comparisonClean q n s hs u)

theorem freshPoint_cleanBackground (q n : ℕ) (d : Reg n) :
    TaylorPreparationPlacement.cleanBackground q 0 0 n (freshPoint q n d)=freshPoint q n d := by
  funext w
  change (if w.val<auxWidth q then false else freshPoint q n d w)=freshPoint q n d w
  by_cases hw : w.val<auxWidth q <;> simp [freshPoint,hw]

noncomputable def localPreparedState {n : ℕ} (p : Packet n) (kH : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (labelWidth p))) :=
  Run 1 (reflectionCompile ((TaylorPreparationError.automaticInstructions (weights p) kH).map interpret))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))

noncomputable def prepareMatrix {n : ℕ} (p : Packet n) (kH : ℕ) :
    Matrix (Reg (wireCount (labelWidth p) n)) (Reg (wireCount (labelWidth p) n)) ℂ :=
  reflectionProgramMatrix ((prepare p kH).map interpret)

/-- Exact expansion of the actual P/F0 column, not an ideal prepared target. -/
theorem prepare_fresh_expansion {n : ℕ} (p : Packet n) (kH : ℕ) (d : Reg n) :
    ApplyGate (prepareMatrix p kH) (Qatlib.Foundations.PureStateMath.Ket (freshPoint (labelWidth p) n d))=
      ∑ u : Reg (physicalWidth (labelWidth p)),localPreparedState p kH u •
        Qatlib.Foundations.PureStateMath.Ket (contextLabel (labelWidth p) n (freshPoint (labelWidth p) n d) u) := by
  have h := TaylorPreparationPlacement.automatic_run_background (weights p) kH 0 0 n
    (freshPoint (labelWidth p) n d)
  have hc : TaylorPreparationPlacement.cleanBackground (TaylorPrefixMasses.width (weights p)) 0 0 n
      (freshPoint (labelWidth p) n d)=freshPoint (labelWidth p) n d :=
    freshPoint_cleanBackground (labelWidth p) n d
  rw [hc] at h
  simpa only [prepareMatrix,prepare,run_reflectionCompile,wireContextEmbed,contextLabel,
    localPreparedState,labelWidth] using h

/-- The same physical reference PREPARE used in the full operator-error bridge. -/
noncomputable def referenceMatrix {n : ℕ} (p : Packet n) :
    Matrix (Reg (wireCount (labelWidth p) n)) (Reg (wireCount (labelWidth p) n)) ℂ :=
  reflectionProgramMatrix (TaylorPreparationPlacement.referenceSteps (weights p) 0 0 n)

/-- Reusable exact reference column on F0. Positive mass is used only for
identifying this actual reference word with its normalized target state. -/
theorem reference_fresh_expansion {n : ℕ} (p : Packet n) (d : Reg n) (hW : 0<(weights p).sum) :
    ApplyGate (referenceMatrix p) (Qatlib.Foundations.PureStateMath.Ket (freshPoint (labelWidth p) n d))=
      ∑ u : Reg (physicalWidth (labelWidth p)),TaylorPreparationError.targetState (weights p) u •
        Qatlib.Foundations.PureStateMath.Ket (contextLabel (labelWidth p) n (freshPoint (labelWidth p) n d) u) := by
  have h := TaylorPreparationPlacement.reference_run_background (weights p) 0 0 n
    (freshPoint (labelWidth p) n d) hW
  have hc : TaylorPreparationPlacement.cleanBackground (TaylorPrefixMasses.width (weights p)) 0 0 n
      (freshPoint (labelWidth p) n d)=freshPoint (labelWidth p) n d :=
    freshPoint_cleanBackground (labelWidth p) n d
  rw [hc] at h
  simpa only [referenceMatrix,run_reflectionCompile,wireContextEmbed,contextLabel,labelWidth] using h

/-- The real P/F0 column lies in the clean-comparison range where actual S
and actual S-adjoint agree. No matrix-action law is supplied as an input. -/
theorem select_prepare_fresh_selfAdjoint {n : ℕ} (p : Packet n) (kH : ℕ) (d : Reg n) :
    ApplyGate (FinitePauliSelectDiagonal.selectMatrix p)
      (ApplyGate (prepareMatrix p kH) (Qatlib.Foundations.PureStateMath.Ket (freshPoint (labelWidth p) n d)))=
      ApplyGate (FinitePauliSelectDiagonal.selectMatrix p)ᴴ
        (ApplyGate (prepareMatrix p kH) (Qatlib.Foundations.PureStateMath.Ket (freshPoint (labelWidth p) n d))) := by
  conv_lhs => arg 2; rw [prepare_fresh_expansion]
  conv_rhs => arg 2; rw [prepare_fresh_expansion]
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro u _
  have h := FinitePauliSelectDiagonal.select_clean_selfAdjoint p
    (labelRead (labelWidth p) n (contextLabel (labelWidth p) n (freshPoint (labelWidth p) n d) u))
    (contextLabel (labelWidth p) n (freshPoint (labelWidth p) n d) u)
  rw [cleanInput_contextLabel (labelWidth p) n _ (freshPoint_comparisonClean (labelWidth p) n d) u] at h
  exact congrArg (fun ψ => localPreparedState p kH u • ψ) h

theorem select_prepared_frame {n : ℕ} (p : Packet n) (kH : ℕ) :
    FinitePauliSelectDiagonal.selectMatrix p *
        (prepareMatrix p kH * frame0 (labelWidth p) n)=
      (FinitePauliSelectDiagonal.selectMatrix p)ᴴ *
        (prepareMatrix p kH * frame0 (labelWidth p) n) := by
  ext z d
  have h := select_prepare_fresh_selfAdjoint p kH d
  simp only [← frame0_ket (labelWidth p) n d] at h
  simp only [ApplyGate,Matrix.mulVec_mulVec] at h
  have hz := congrFun h z
  simpa [Matrix.mul_assoc,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hz

noncomputable def ordinaryMatrix {n : ℕ} (p : Packet n) (kH : ℕ) :
    Matrix (Reg (wireCount (labelWidth p) n)) (Reg (wireCount (labelWidth p) n)) ℂ :=
  reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret)

/-- Full matrix of the same actual source word: actual P-adjoint S P. -/
theorem ordinaryMatrix_sandwich {n : ℕ} (p : Packet n) (kH : ℕ) :
    ordinaryMatrix p kH=(prepareMatrix p kH)ᴴ*FinitePauliSelectDiagonal.selectMatrix p*prepareMatrix p kH := by
  simp only [ordinaryMatrix,FinitePauliSourceWord.ordinary,List.map_append,reflectionProgramMatrix_append]
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ (prepare_legal p kH)]
  simp only [prepareMatrix,FinitePauliSelectDiagonal.selectMatrix,Matrix.mul_assoc]

noncomputable def actualCorner {n : ℕ} (p : Packet n) (kH : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  compress (frame0 (labelWidth p) n) (ordinaryMatrix p kH) (frame0 (labelWidth p) n)

theorem corner_prepared_frame {n : ℕ} (p : Packet n) (kH : ℕ) :
    actualCorner p kH=compress (prepareMatrix p kH * frame0 (labelWidth p) n)
      (FinitePauliSelectDiagonal.selectMatrix p) (prepareMatrix p kH * frame0 (labelWidth p) n) := by
  rw [actualCorner,ordinaryMatrix_sandwich]
  simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Actual fresh corner Hermiticity; no assertion that dirty S or U is Hermitian. -/
theorem actualCorner_hermitian {n : ℕ} (p : Packet n) (kH : ℕ) : (actualCorner p kH).IsHermitian := by
  change (actualCorner p kH)ᴴ=actualCorner p kH
  simp only [corner_prepared_frame]
  let G := prepareMatrix p kH * frame0 (labelWidth p) n
  let S := FinitePauliSelectDiagonal.selectMatrix p
  have hS : S*G=Sᴴ*G := select_prepared_frame p kH
  change (Gᴴ*S*G)ᴴ=Gᴴ*S*G
  calc
    (Gᴴ*S*G)ᴴ=Gᴴ*(Sᴴ*G) := by simp only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _=Gᴴ*(S*G) := congrArg (fun X => Gᴴ*X) hS.symm
    _=Gᴴ*S*G := (Matrix.mul_assoc _ _ _).symm

theorem ordinaryMatrix_unitary {n : ℕ} (p : Packet n) (kH : ℕ) :
    ordinaryMatrix p kH ∈ Matrix.unitaryGroup (Reg (wireCount (labelWidth p) n)) ℂ :=
  reflectionProgramMatrix_unitary _ (ordinary_legal p kH)

theorem actualCorner_norm_le_one {n : ℕ} (p : Packet n) (kH : ℕ) : ‖actualCorner p kH‖≤1 :=
  l2_norm_compress_le_one (frame0_isometry (labelWidth p) n) (ordinaryMatrix_unitary p kH)
    (frame0_isometry (labelWidth p) n)

/-- The real Hamiltonian induced by the same actual word and actual packet scale. -/
noncomputable def tildeHamiltonian {n : ℕ} (p : Packet n) (kH : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  (PauliDyadicWeights.scale p:ℝ) • actualCorner p kH

theorem tildeHamiltonian_hermitian {n : ℕ} (p : Packet n) (kH : ℕ) :
    (tildeHamiltonian p kH).IsHermitian :=
  (actualCorner_hermitian p kH).smul (show IsSelfAdjoint (PauliDyadicWeights.scale p:ℝ) by simp [IsSelfAdjoint])

theorem tildeHamiltonian_norm_le_scale {n : ℕ} (p : Packet n) (kH : ℕ) :
    ‖tildeHamiltonian p kH‖≤(PauliDyadicWeights.scale p:ℝ) := by
  have hq : (0:ℚ)≤PauliDyadicWeights.scale p := by unfold PauliDyadicWeights.scale; positivity
  have ha : (0:ℝ)≤(PauliDyadicWeights.scale p:ℝ) := (Rat.cast_nonneg (K := ℝ)).2 hq
  rw [tildeHamiltonian,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (actualCorner_norm_le_one p kH) ha).trans_eq (mul_one _)

end QuantumAlgorithmResearch.DenseHistory.FinitePauliCornerHermitian
