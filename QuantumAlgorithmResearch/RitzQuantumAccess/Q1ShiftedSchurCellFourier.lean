import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSignedPrep
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The Fourier word acts IN PLACE on the
original low-m longitudinal source wires. No original k copy is retained.
The public endpoint is the actual physical cell address, with every other
source bit, both row tags, and all old/new clean work retained. No material
mask, energy Gram, inverse-root or factory claim is made in this module. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellFourier
open Qatlib Matrix
open ShiftedSchurPhaseContext
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps
  ShiftedSchurSignedPrep.phaseSteps

abbrev width (m qw b qe s : ℕ) := ShiftedSchurSignedPrep.width m qw b qe s

/-- The original physical k wires, not an independently prepared address. -/
def cellWires (m qw b qe s : ℕ) : Fin m ↪ Fin (width m qw b qe s) :=
  ⟨(fun j => ⟨j.val,by
    have := j.isLt
    have := le_actualSourceWidth m qw b qe s
    change j.val < actualSourceWidth m qw b qe s+2+m
    omega⟩),by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (width m qw b qe s) => z.val) h⟩

noncomputable def cellSteps (m qw b qe s : ℕ) : List (ReflectionGate (width m qw b qe s)) :=
  (q1LSBQFTSteps m).map (knownWireGateMap (cellWires m qw b qe s))

/-- The signed reference column, followed by the actual positive cell QFT. -/
noncomputable def steps (m qw b qe s : ℕ) : List (ReflectionGate (width m qw b qe s)) :=
  ShiftedSchurSignedPrep.steps m qw b qe s ++ cellSteps m qw b qe s

private theorem lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem padded_word (m : ℕ) (k : Fin (2^m)) :
    booleanWordEncode (m+1) k.val = Fin.snoc (booleanWordLSBFromNat m k.val) false := by
  apply lsb_injective (m+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc m k.val
    (Fin.snoc (booleanWordLSBFromNat m k.val) false)).2.1
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Bool.false_eq_true,ite_false,zero_mul,
    add_zero] at hs
  have hw := (boolean_word_lsb_from_nat_and_castSucc m k.val (fun _ => false)).1
  rw [Nat.mod_eq_of_lt k.isLt] at hw
  rw [hs,hw,boolean_word_encode_value,Nat.mod_eq_of_lt]
  have h : 2^m < 2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  exact k.isLt.trans h

private theorem padded_high (m w : ℕ) (hw : w=m+1) (k : Fin (2^m))
    (i : Fin w) (hi : i.val=m) : booleanWordEncode w k.val i=false := by
  subst w
  rw [padded_word]
  have he : i=Fin.last m := Fin.ext hi
  rw [he,Fin.snoc_last]

private theorem literal_outside (m : ℕ) (k q l : Fin (2^m)) (e : Fin 2)
    (j : Fin (q1NodalGreenInputWidth (2^m).size)) (hj : m ≤ j.val) :
    q1NodalGreenInput (2^m) k l (0,e) j =
      q1NodalGreenInput (2^m) q l (0,e) j := by
  unfold q1NodalGreenInput
  by_cases h : j.val < (2^m).size
  · rw [dif_pos h,dif_pos h]
    have hn : (2^m).size=m+1 := Nat.size_pow
    have hm : j.val=m := by omega
    have he (r : Fin (2^m)) :
        booleanWordEncode (2^m).size r.val ⟨j.val,h⟩=false := by
      exact padded_high m (2^m).size hn r ⟨j.val,h⟩ hm
    rw [he k,he q]
  · rw [dif_neg h,dif_neg h]

private theorem extend_old_apply (A m : ℕ) (old : Reg (A+2))
    (j : Fin (A+2+m)) :
    extendOld A m old j = if h : j.val<A+2 then old ⟨j.val,h⟩ else false := by
  unfold extendOld
  by_cases hj : j.val<A+2
  · have he : j=oldPrefix A m ⟨j.val,hj⟩ := Fin.ext rfl
    rw [dif_pos hj]
    exact (congrArg (wireContextExtend (oldPrefix A m) (fun _ => false) old) he).trans
      ((wire_context_extend _ _ _ _).1 old ⟨j.val,hj⟩)
  · rw [dif_neg hj]
    apply (wire_context_extend _ _ _ _).2.1
    rintro ⟨i,hi⟩
    have hv := congrArg (fun z : Fin (A+2+m) => z.val) hi
    have := i.isLt
    change i.val=j.val at hv
    omega

private theorem frame_apply (I C w b : ℕ)
    (v : Reg (ShiftedSchurSearchPrep.sourceWidth I C w b)) (lo hi : Bool)
    (j : Fin (ShiftedSchurSearchPrep.width I C w b)) :
    ShiftedSchurSearchPrep.fullFrame I C w b v lo hi j =
      if h : j.val<ShiftedSchurSearchPrep.sourceWidth I C w b then v ⟨j.val,h⟩
      else if j.val=ShiftedSchurSearchPrep.sourceWidth I C w b then lo else hi := by
  by_cases hj : j.val<ShiftedSchurSearchPrep.sourceWidth I C w b
  · have he : j=ShiftedSchurSearchPrep.searchWires I C w b ⟨j.val,hj⟩ := Fin.ext rfl
    rw [dif_pos hj]
    exact (congrArg (ShiftedSchurSearchPrep.fullFrame I C w b v lo hi) he).trans
      (ShiftedSchurSearchPrep.frame_source I C w b v lo hi ⟨j.val,hj⟩)
  · rw [dif_neg hj]
    unfold ShiftedSchurSearchPrep.fullFrame
    have hout : ¬∃ i, ShiftedSchurSearchPrep.searchWires I C w b i=j := by
      rintro ⟨i,hi⟩
      have hv := congrArg (fun z : Fin (ShiftedSchurSearchPrep.width I C w b) => z.val) hi
      have := i.isLt
      change i.val=j.val at hv
      omega
    rw [(wire_context_extend _ _ _ _).2.1 _ _ hout]

/-- Crucially, the extra literal padding bit m is zero for every k<2^m.
All remaining source, tag and work wires are independent of k. -/
theorem extendedInput_outside (m qw b qe s : ℕ) (k q l : Fin (2^m)) (e : Fin 2)
    (lo hi : Bool) (j : Fin (width m qw b qe s)) (hj : m ≤ j.val) :
    extendedInput m qw b qe s k l e lo hi j =
      extendedInput m qw b qe s q l e lo hi j := by
  unfold extendedInput
  rw [extend_old_apply,extend_old_apply]
  split_ifs with hold
  · dsimp only [ShiftedSchurSearchPrep.fullInput]
    rw [frame_apply,frame_apply]
    split_ifs with hsource
    · dsimp only [booleanDAGInput]
      split_ifs with hinput hwork
      · exact literal_outside m k q l e ⟨j.val,hinput⟩ hj
      · rfl
      · rfl
    · rfl
    · rfl
  · rfl

theorem extendedInput_read (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (lo hi : Bool) (j : Fin m) :
    extendedInput m qw b qe s k l e lo hi (cellWires m qw b qe s j)=lowK m k j := by
  have hr := actual_phase_readback m qw b qe s k l e lo hi
  let i : Fin (q1NodalNewNodePhaseWidth m) := ⟨j.val,by
    have := j.isLt
    unfold q1NodalNewNodePhaseWidth
    omega⟩
  have he : actualPhaseWires m qw b qe s i=cellWires m qw b qe s j := by
    apply Fin.ext
    simp only [actualPhaseWires,phaseWires,cellWires,i,dif_pos j.isLt,
      Function.Embedding.coeFn_mk]
  have hv := congrFun hr i
  simpa only [he,i,q1ShiftedSchurPhaseInput,dif_pos j.isLt] using hv

/-- Replacing the low physical frequency bits changes precisely the literal
k label. The former k is not retained in any spectator or scratch wire. -/
theorem replace_original_k (m qw b qe s : ℕ) (k q l : Fin (2^m)) (e : Fin 2)
    (lo hi : Bool) :
    wireContextExtend (cellWires m qw b qe s)
      (extendedInput m qw b qe s k l e lo hi) (lowK m q) =
      extendedInput m qw b qe s q l e lo hi := by
  funext j
  by_cases hj : j.val < m
  · let i : Fin m := ⟨j.val,hj⟩
    have he : j=cellWires m qw b qe s i := Fin.ext rfl
    rw [he,(wire_context_extend _ _ _ _).1,extendedInput_read]
  · have hout : ¬∃ i, cellWires m qw b qe s i=j := by
      rintro ⟨i,hi⟩
      have hv := congrArg (fun z : Fin (width m qw b qe s) => z.val) hi
      have := i.isLt
      change i.val=j.val at hv
      omega
    rw [(wire_context_extend _ _ _ _).2.1 _ _ hout]
    exact extendedInput_outside m qw b qe s k q l e lo hi j (by omega)

private noncomputable def lowEquiv (m : ℕ) : Reg m ≃ Fin (2^m) where
  toFun := q1LSBQFTIndex m
  invFun := lowK m
  left_inv x := lsb_injective m
    ((lowK_value m (q1LSBQFTIndex m x)).trans ((q1_lsb_qft_positive_matrix m).2.1 x))
  right_inv k := Fin.ext
    (((q1_lsb_qft_positive_matrix m).2.1 (lowK m k)).trans (lowK_value m k))

private theorem local_qft_ket (m : ℕ) (k : Fin (2^m)) :
    Run 1 (reflectionCompile (q1LSBQFTSteps m)) (Qatlib.Foundations.PureStateMath.Ket (lowK m k)) =
      ∑ q : Fin (2^m), QFTMatrix (2^m) q k • Qatlib.Foundations.PureStateMath.Ket (lowK m q) := by
  have h := q1_lsb_qft_positive_matrix m
  rw [h.2.2.2.2]
  calc
    _ = ∑ x : Reg m, (ApplyGate (q1LSBQFTTarget m) (Qatlib.Foundations.PureStateMath.Ket (lowK m k))) x • Qatlib.Foundations.PureStateMath.Ket x :=
      state_ket_expansion _
    _ = _ := by
      apply Fintype.sum_equiv (lowEquiv m)
      intro x
      have hx : lowK m (q1LSBQFTIndex m x)=x := (lowEquiv m).left_inv x
      have hk : q1LSBQFTIndex m (lowK m k)=k := (lowEquiv m).right_inv k
      change (ApplyGate (q1LSBQFTTarget m) (Qatlib.Foundations.PureStateMath.Ket (lowK m k))) x • Qatlib.Foundations.PureStateMath.Ket x =
        QFTMatrix (2^m) (q1LSBQFTIndex m x) k • Qatlib.Foundations.PureStateMath.Ket (lowK m (q1LSBQFTIndex m x))
      rw [hx]
      congr 1
      change (q1LSBQFTTarget m *ᵥ Qatlib.Foundations.PureStateMath.Ket (lowK m k)) x=_
      rw [mulVec_ket_apply]
      change QFTMatrix (2^m) (q1LSBQFTIndex m x) (q1LSBQFTIndex m (lowK m k))=_
      rw [hk]

private theorem embed_sum_smul {a L : ℕ} {J : Type} [Fintype J]
    (f : Fin a ↪ Fin L) (Z : Reg L) (c : J → ℂ) (x : J → Reg a) :
    wireContextEmbed f Z (∑ q, c q • Qatlib.Foundations.PureStateMath.Ket (x q)) =
      ∑ q, c q • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f Z (x q)) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (∑ y : Reg a, (c q • Qatlib.Foundations.PureStateMath.Ket (x q)) y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f Z y)) =
      c q • wireContextEmbed f Z (Qatlib.Foundations.PureStateMath.Ket (x q)) by
    simp only [wireContextEmbed,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]]
  rw [wire_context_ket]

/-- Actual positive cell Fourier execution on the original k wires. Every
q on the right is a physical cell label in the original source frame. -/
theorem cell_clean_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (lo hi : Bool) :
    Run 1 (reflectionCompile (cellSteps m qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e lo hi)) =
      ∑ q : Fin (2^m), QFTMatrix (2^m) q k •
        Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e lo hi) := by
  let f := cellWires m qw b qe s
  let Z := extendedInput m qw b qe s k l e lo hi
  have hself : wireContextExtend f Z (lowK m k)=Z := by
    exact replace_original_k m qw b qe s k k l e lo hi
  have hp := wire_context_program m (width m qw b qe s) f Z (q1LSBQFTSteps m)
    (q1_lsb_qft_resources.1 m).1 (Qatlib.Foundations.PureStateMath.Ket (lowK m k))
  rw [wire_context_ket,hself,local_qft_ket,embed_sum_smul] at hp
  simpa only [f,Z,replace_original_k,cellSteps] using hp

theorem cell_resources (m qw b qe s : ℕ) :
    reflectionLegal (cellSteps m qw b qe s) ∧
      (cellSteps m qw b qe s).length=q1LSBQFTGateBudget m ∧
      QueryCount (reflectionCompile (cellSteps m qw b qe s))=0 ∧
      GateCount (reflectionCompile (cellSteps m qw b qe s))=q1LSBQFTGateBudget m := by
  have h := q1_lsb_qft_resources.1 m
  have hlen : (cellSteps m qw b qe s).length=q1LSBQFTGateBudget m := by
    rw [cellSteps,List.length_map,h.2.2.2.1]
  exact ⟨knownWireMapList_legal _ _ h.1,hlen,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen⟩

theorem resources (m qw b qe s : ℕ) :
    let p := ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s
    let L := (booleanDAGSteps p.graph p.output).length
    reflectionLegal (steps m qw b qe s) ∧
      (steps m qw b qe s).length=2*L+6*b+12*m+11+q1LSBQFTGateBudget m ∧
      QueryCount (reflectionCompile (steps m qw b qe s))=0 ∧
      GateCount (reflectionCompile (steps m qw b qe s))=
        2*L+6*b+12*m+11+q1LSBQFTGateBudget m ∧
      reflectionProgramMatrix (steps m qw b qe s) ∈ Matrix.unitaryGroup (Reg (width m qw b qe s)) ℂ := by
  have hs := ShiftedSchurSignedPrep.resources m qw b qe s
  have hc := cell_resources m qw b qe s
  have hl : reflectionLegal (steps m qw b qe s) := by
    rw [steps,reflectionLegal_append]
    exact ⟨hs.1,hc.1⟩
  have hlen : (steps m qw b qe s).length=
      2*(booleanDAGSteps (ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s).graph
        (ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s).output).length+
        6*b+12*m+11+q1LSBQFTGateBudget m := by
    rw [steps,List.length_append,hs.2.1,hc.2.1]
  exact ⟨hl,hlen,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen,reflectionProgramMatrix_unitary _ hl⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellFourier
