import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepClean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseClean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseResources
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhaseContext
open Matrix
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

/-- The local phase word acts in the actual outside background. It returns
that entire background, including the clean local copy bank. -/
theorem context_clean_run (m L : ℕ)
    (e : Fin (q1NodalNewNodePhaseWidth m) ↪ Fin L) (Z : Reg L)
    (k : Reg m) (b0 b1 : Bool)
    (hread : (fun i => Z (e i))=q1ShiftedSchurPhaseInput m k ![b0,b1]) :
    let w := Complex.exp (((Real.pi/(2:ℝ)^m*(booleanWordLSBValue m k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile ((q1ShiftedSchurPhaseSteps m).map (knownWireGateMap e)))
      (Qatlib.Foundations.PureStateMath.Ket Z) = (if b1 then Complex.I*w else if b0 then w^2 else 1) • Qatlib.Foundations.PureStateMath.Ket Z := by
  classical
  let x := q1ShiftedSchurPhaseInput m k ![b0,b1]
  let c := if b1 then Complex.I*Complex.exp
      (((Real.pi/(2:ℝ)^m*(booleanWordLSBValue m k : ℝ) : ℝ) : ℂ)*Complex.I)
    else if b0 then (Complex.exp
      (((Real.pi/(2:ℝ)^m*(booleanWordLSBValue m k : ℝ) : ℝ) : ℂ)*Complex.I))^2 else 1
  have hx : wireContextExtend e Z x=Z := by
    funext j
    by_cases hj : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := hj
      rw [(wire_context_extend _ _ e Z).1]
      exact (congrFun hread i).symm
    · exact (wire_context_extend _ _ e Z).2.1 x j hj
  have he : wireContextEmbed e Z (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket Z :=
    (wire_context_ket e Z x).trans (congrArg Qatlib.Foundations.PureStateMath.Ket hx)
  have hc : wireContextEmbed e Z (c • Qatlib.Foundations.PureStateMath.Ket x)=c • Qatlib.Foundations.PureStateMath.Ket Z := by
    calc
      _ = c • wireContextEmbed e Z (Qatlib.Foundations.PureStateMath.Ket x) := by
        simp only [wireContextEmbed,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
      _ = _ := congrArg (fun psi => c • psi) he
  have hp := wire_context_program _ L e Z (q1ShiftedSchurPhaseSteps m)
    (q1_shifted_schur_phase_resources m).1 (Qatlib.Foundations.PureStateMath.Ket x)
  rw [he] at hp
  exact hp.trans ((congrArg (wireContextEmbed e Z)
    (q1_shifted_schur_phase_clean_run m k b0 b1)).trans hc)

/-- Old physical prefix, with m newly allocated copy bits at the end. -/
def oldPrefix (A m : ℕ) : Fin (A+2) ↪ Fin (A+2+m) :=
  ⟨(fun j => ⟨j.val,by have := j.isLt; omega⟩),by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (A+2+m) => z.val) h⟩

/-- The phase word reads original low-m k bits, fresh end-copy bits, and
the two actual PREP row tags. Original l/e and source padding are spectators. -/
def phaseWires (A m : ℕ) (hm : m ≤ A) :
    Fin (q1NodalNewNodePhaseWidth m) ↪ Fin (A+2+m) :=
  ⟨(fun i => if h0 : i.val < m then ⟨i.val,by omega⟩
    else if h1 : i.val < 2*m then ⟨A+2+(i.val-m),by omega⟩
    else if i.val=2*m then ⟨A,by omega⟩ else ⟨A+1,by omega⟩),by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    unfold q1NodalNewNodePhaseWidth at hi hj
    dsimp only at h
    split_ifs at h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega⟩

def lowK (m : ℕ) (k : Fin (2^m)) : Reg m :=
  fun j => booleanWordEncode (m+1) k.val j.castSucc

theorem lowK_value (m : ℕ) (k : Fin (2^m)) : booleanWordLSBValue m (lowK m k)=k.val := by
  have h := (boolean_word_lsb_from_nat_and_castSucc m k.val
    (booleanWordEncode (m+1) k.val)).2.2
  change booleanWordLSBValue m (lowK m k)=_ at h
  rw [h,boolean_word_encode_value]
  have hk : k.val < 2^(m+1) := by rw [pow_succ]; omega
  rw [Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt k.isLt]

noncomputable def extendOld (A m : ℕ) (old : Reg (A+2)) : Reg (A+2+m) :=
  wireContextExtend (oldPrefix A m) (fun _ => false) old

theorem phase_readback (A m : ℕ) (hm : m ≤ A) (old : Reg (A+2))
    (k : Reg m) (b0 b1 : Bool)
    (hk : ∀ j : Fin m, old ⟨j.val,by have := j.isLt; omega⟩=k j)
    (hlo : old ⟨A,by omega⟩=b0) (hhi : old ⟨A+1,by omega⟩=b1) :
    (fun i => extendOld A m old (phaseWires A m hm i))=
      q1ShiftedSchurPhaseInput m k ![b0,b1] := by
  funext i
  unfold extendOld q1ShiftedSchurPhaseInput
  by_cases h0 : i.val < m
  · rw [dif_pos h0]
    have he : phaseWires A m hm i=oldPrefix A m ⟨i.val,by omega⟩ := by
      apply Fin.ext
      simp only [phaseWires,dif_pos h0,oldPrefix,Function.Embedding.coeFn_mk]
    rw [he,(wire_context_extend _ _ _ _).1]
    exact hk ⟨i.val,h0⟩
  · rw [dif_neg h0]
    by_cases h1 : i.val < 2*m
    · rw [if_pos h1]
      have hout : ¬∃ j, oldPrefix A m j=phaseWires A m hm i := by
        rintro ⟨j,h⟩
        have hv := congrArg (fun z : Fin (A+2+m) => z.val) h
        simp only [oldPrefix,phaseWires,dif_neg h0,dif_pos h1,
          Function.Embedding.coeFn_mk] at hv
        have := j.isLt
        omega
      exact (wire_context_extend _ _ _ _).2.1 old _ hout
    · rw [if_neg h1]
      by_cases h2 : i.val=2*m
      · rw [if_pos h2]
        have he : phaseWires A m hm i=oldPrefix A m ⟨A,by omega⟩ := by
          apply Fin.ext
          simp only [phaseWires,dif_neg h0,dif_neg h1,if_pos h2,oldPrefix,
            Function.Embedding.coeFn_mk]
        rw [he,(wire_context_extend _ _ _ _).1]
        exact hlo
      · rw [if_neg h2]
        have he : phaseWires A m hm i=oldPrefix A m ⟨A+1,by omega⟩ := by
          apply Fin.ext
          simp only [phaseWires,dif_neg h0,dif_neg h1,if_neg h2,oldPrefix,
            Function.Embedding.coeFn_mk]
        rw [he,(wire_context_extend _ _ _ _).1]
        exact hhi

abbrev actualSourceWidth (m qw b qe s : ℕ) : ℕ :=
  ShiftedSchurSearchPrep.sourceWidth (q1NodalGreenInputWidth (2^m).size)
    (ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s).nodes
    (ShiftedSchurWeightPair.width qw) b

theorem le_actualSourceWidth (m qw b qe s : ℕ) : m ≤ actualSourceWidth m qw b qe s := by
  dsimp only [actualSourceWidth,ShiftedSchurSearchPrep.sourceWidth,q1NodalGreenInputWidth]
  rw [Nat.size_pow]
  omega

def actualPhaseWires (m qw b qe s : ℕ) :
    Fin (q1NodalNewNodePhaseWidth m) ↪ Fin (actualSourceWidth m qw b qe s+2+m) :=
  phaseWires (actualSourceWidth m qw b qe s) m (le_actualSourceWidth m qw b qe s)

noncomputable def extendedInput (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (b0 b1 : Bool) : Reg (actualSourceWidth m qw b qe s+2+m) :=
  let old := ShiftedSchurSearchPrep.fullInput (N := 2^m) (n := Nat.size (2^m))
    (qw := qw) (b := b) (qe := qe) (s := s)
    (q1NodalGreenInput (2^m) k l (0,e)) (fun _ => false) b0 b1
  extendOld (actualSourceWidth m qw b qe s) m old

private theorem padded_low (m w : ℕ) (hw : w=m+1) (k : Fin (2^m))
    (i : Fin w) (hi : i.val < m) :
    booleanWordEncode w k.val i=lowK m k ⟨i.val,hi⟩ := by
  subst w
  exact congrArg (booleanWordEncode (m+1) k.val)
    (show i=(⟨i.val,hi⟩ : Fin m).castSucc from Fin.ext rfl)

/-- Literal source padding, original input and fresh row tags are connected
to the actual phase word. No k/copy/tag readback promise is supplied. -/
theorem actual_phase_readback (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (b0 b1 : Bool) :
    (fun i => extendedInput m qw b qe s k l e b0 b1 (actualPhaseWires m qw b qe s i)) =
      q1ShiftedSchurPhaseInput m (lowK m k) ![b0,b1] := by
  unfold extendedInput actualPhaseWires
  apply phase_readback
  · intro j
    let I := q1NodalGreenInputWidth (2^m).size
    let C := (ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s).nodes
    let w := ShiftedSchurWeightPair.width qw
    have hj : j.val < I := by
      dsimp only [I,q1NodalGreenInputWidth]
      rw [Nat.size_pow]
      have := j.isLt
      omega
    let js : Fin (ShiftedSchurSearchPrep.sourceWidth I C w b) := ⟨j.val,by
      unfold ShiftedSchurSearchPrep.sourceWidth
      omega⟩
    have he : (⟨j.val,by have := j.isLt; have := le_actualSourceWidth m qw b qe s; omega⟩ :
        Fin (actualSourceWidth m qw b qe s+2)) =
        ShiftedSchurSearchPrep.searchWires I C w b js := by apply Fin.ext; rfl
    rw [he,ShiftedSchurSearchPrep.fullInput,ShiftedSchurSearchPrep.frame_source]
    change booleanDAGInput I C (ShiftedSchurBracketStep.inputWidth w b)
      (q1NodalGreenInput (2^m) k l (0,e)) (fun _ => false) ⟨j.val,by
        unfold ShiftedSchurSearchPrep.sourceWidth at js
        exact js.isLt⟩ = lowK m k j
    dsimp only [booleanDAGInput]
    rw [dif_pos hj]
    change q1NodalGreenInput (2^m) k l (0,e) ⟨j.val,hj⟩=lowK m k j
    have hlow : j.val < (2^m).size := by rw [Nat.size_pow]; have := j.isLt; omega
    dsimp only [q1NodalGreenInput]
    rw [dif_pos hlow]
    exact padded_low m (2^m).size Nat.size_pow k ⟨j.val,hlow⟩ j.isLt
  · exact ShiftedSchurSearchPrep.frame_low _ _ _ _ _ _ _
  · exact ShiftedSchurSearchPrep.frame_high _ _ _ _ _ _ _

theorem actual_phase_clean_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (b0 b1 : Bool) :
    let Z := extendedInput m qw b qe s k l e b0 b1
    let w := Complex.exp (((Real.pi/(2:ℝ)^m*(k.val:ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile ((q1ShiftedSchurPhaseSteps m).map
      (knownWireGateMap (actualPhaseWires m qw b qe s)))) (Qatlib.Foundations.PureStateMath.Ket Z) =
      (if b1 then Complex.I*w else if b0 then w^2 else 1) • Qatlib.Foundations.PureStateMath.Ket Z := by
  have h := context_clean_run m _ (actualPhaseWires m qw b qe s)
    (extendedInput m qw b qe s k l e b0 b1) (lowK m k) b0 b1
    (actual_phase_readback m qw b qe s k l e b0 b1)
  dsimp only at h ⊢
  rw [lowK_value] at h
  exact h

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhaseContext
