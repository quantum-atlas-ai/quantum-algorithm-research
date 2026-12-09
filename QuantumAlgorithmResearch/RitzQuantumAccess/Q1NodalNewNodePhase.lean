import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodePhaseData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The same actual negative dyadic CP word, including its complete relative phase. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem np_rz_ket (n : ℕ) (w : Fin n) (θ : ℝ) (z : Reg n) :
    ApplyGate (wireGate n w (Rz θ)) (Qatlib.Foundations.PureStateMath.Ket z) =
      (if z w then Complex.exp ((θ : ℂ)*Complex.I) else 1) • Qatlib.Foundations.PureStateMath.Ket z := by
  rw [applyGate_wireGate_ket]
  cases h : z w
  · have hup : Function.update z w false = z := by
      simpa only [h] using Function.update_eq_self w z
    simp [Rz,hup]
  · have hup : Function.update z w true = z := by
      simpa only [h] using Function.update_eq_self w z
    simp [Rz,hup]

private theorem np_cp_ket (n : ℕ) (a c : Fin n) (k : ℕ) (neg : Bool)
    (hac : a ≠ c) (z : Reg n) :
    ApplyGate (reflectionProgramMatrix (q1LSBQFTGateSteps n (.cp a c k neg))) (Qatlib.Foundations.PureStateMath.Ket z) =
      (if z (Fin.rev a) && z (Fin.rev c) then
        Complex.exp ((dyadicPhaseAngle k neg : ℂ)*Complex.I) else 1) • Qatlib.Foundations.PureStateMath.Ket z := by
  have hrev : Fin.rev a ≠ Fin.rev c := fun h => hac (Fin.rev_injective h)
  simp only [q1LSBQFTGateSteps, reflectionProgramMatrix, reflectionGateMatrix,
    Matrix.one_mul, applyGate_mul, np_rz_ket, reflectionApplyGate_smul,
    applyGate_cnotGate_ket n (Fin.rev a) (Fin.rev c) hrev, smul_smul]
  have hi := cnotUpdate_involutive n (Fin.rev a) (Fin.rev c) hrev z
  change Function.update (Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a)))
    (Fin.rev c) ((Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a))) (Fin.rev c) ^^
      (Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a))) (Fin.rev a)) = z at hi
  rw [hi]
  simp only [Function.update_self]
  have hneg : dyadicPhaseAngle (k+1) (!neg) = -dyadicPhaseAngle (k+1) neg := by
    cases neg <;> simp [dyadicPhaseAngle]
  have hcancel : Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) *
      Complex.exp ((dyadicPhaseAngle (k+1) (!neg) : ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add,hneg,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]
  have htwice : (dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I +
      (dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I =
        (dyadicPhaseAngle k neg : ℂ)*Complex.I := by
    cases neg <;> simp [dyadicPhaseAngle,pow_succ] <;> field_simp <;> ring
  have hdouble : Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) *
      Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) =
        Complex.exp ((dyadicPhaseAngle k neg : ℂ)*Complex.I) := by
    rw [← Complex.exp_add,htwice]
  cases ha : z (Fin.rev a) <;> cases hc : z (Fin.rev c) <;> simp [hcancel,hdouble]

private theorem np_distinct (n : ℕ) (a : Fin 2) (j : Fin n) :
    q1NodalNewNodePhaseFrequencyWire n a j ≠ q1NodalNewNodePhaseParityWire n a := by
  intro h
  have hv := congrArg Fin.val h
  have ha := a.isLt
  have hj := j.isLt
  dsimp [q1NodalNewNodePhaseFrequencyWire,q1NodalNewNodePhaseParityWire] at hv
  nlinarith

private theorem np_dyadic (n : ℕ) (j : Fin n) :
    dyadicPhaseAngle (n+1-j.val) true = -Real.pi/(2:ℝ)^n*(2:ℝ)^j.val := by
  have hj := j.isLt
  have hp : (2:ℝ)^(n+1-j.val)*(2:ℝ)^j.val=2*(2:ℝ)^n := by
    rw [←pow_add,Nat.sub_add_cancel (by omega : j.val≤n+1),pow_succ]
    ring
  have he : (2:ℝ)^(n+1-j.val)=2*(2:ℝ)^n/(2:ℝ)^j.val :=
    (eq_div_iff (by positivity : (2:ℝ)^j.val≠0)).mpr hp
  simp only [dyadicPhaseAngle,ite_true]
  rw [he]
  field_simp

private noncomputable def npBitAngle (n : ℕ) (a : Fin 2) (j : Fin n)
    (x : Reg (q1NodalNewNodePhaseWidth n)) : ℝ :=
  -Real.pi/(2:ℝ)^n *
    ((if x (q1NodalNewNodePhaseFrequencyWire n a j) then 1 else 0)*(2:ℝ)^j.val) *
    (if x (q1NodalNewNodePhaseParityWire n a) then 1 else 0)

private theorem np_bit_basis (n : ℕ) (a : Fin 2) (j : Fin n)
    (x : Reg (q1NodalNewNodePhaseWidth n)) :
    ApplyGate (reflectionProgramMatrix (q1NodalNewNodePhaseBitSteps n a j)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Complex.exp ((npBitAngle n a j x : ℂ)*Complex.I) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hd := np_distinct n a j
  have hr : Fin.rev (q1NodalNewNodePhaseFrequencyWire n a j) ≠
      Fin.rev (q1NodalNewNodePhaseParityWire n a) := fun h => hd (Fin.rev_injective h)
  have h := np_cp_ket (q1NodalNewNodePhaseWidth n)
    (Fin.rev (q1NodalNewNodePhaseFrequencyWire n a j))
    (Fin.rev (q1NodalNewNodePhaseParityWire n a)) (n+1-j.val) true hr x
  simp only [Fin.rev_rev] at h
  rw [q1NodalNewNodePhaseBitSteps,h,np_dyadic]
  cases hf : x (q1NodalNewNodePhaseFrequencyWire n a j) <;>
    cases hp : x (q1NodalNewNodePhaseParityWire n a) <;>
    simp [npBitAngle,hf,hp]

private theorem np_bit_matrix (n : ℕ) (a : Fin 2) (j : Fin n) :
    reflectionProgramMatrix (q1NodalNewNodePhaseBitSteps n a j)=
      Matrix.diagonal (fun x => Complex.exp ((npBitAngle n a j x : ℂ)*Complex.I)) := by
  ext x y
  have h := congrFun (np_bit_basis n a j y) x
  by_cases hxy : x=y
  · subst y
    simpa only [ApplyGate,mulVec_ket_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,
      Matrix.diagonal_apply,ite_true,mul_one] using h
  · simpa only [ApplyGate,mulVec_ket_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,
      Matrix.diagonal_apply,if_neg hxy,mul_zero] using h

private theorem np_flat_matrix {L : ℕ} {A : Type*}
    (gs : A → List (ReflectionGate L)) (θ : A → Reg L → ℝ)
    (h : ∀ a, reflectionProgramMatrix (gs a)=
      Matrix.diagonal (fun x => Complex.exp ((θ a x : ℂ)*Complex.I))) (l : List A) :
    reflectionProgramMatrix (l.flatMap gs)=Matrix.diagonal (fun x =>
      Complex.exp ((((l.map (fun a => θ a x)).sum : ℝ):ℂ)*Complex.I)) := by
  induction l with
  | nil => simp [reflectionProgramMatrix]
  | cons a l ih =>
    rw [List.flatMap_cons,reflectionProgramMatrix_append,ih,h,Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring

private theorem np_decode (n : ℕ) (x : Reg n) :
    (booleanWordLSBValue n x : ℝ)=∑ j : Fin n, (if x j then (1:ℝ) else 0)*(2:ℝ)^j.val := by
  simp only [boolean_word_lsb_value,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> norm_num

private theorem np_axis_angle (n : ℕ) (a : Fin 2)
    (x : Reg (q1NodalNewNodePhaseWidth n)) :
    ((List.finRange n).map (fun j => npBitAngle n a j x)).sum =
      -Real.pi/(2:ℝ)^n *
        (booleanWordLSBValue n (q1NodalNewNodePhaseFrequency n x a) : ℝ) *
        (if q1NodalNewNodePhaseParity n x a then 1 else 0) := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  simp only [npBitAngle]
  rw [←Finset.sum_mul,←Finset.mul_sum,np_decode]
  rfl

private theorem np_full_matrix (n : ℕ) :
    reflectionProgramMatrix (q1NodalNewNodePhaseSteps n)=q1NodalNewNodePhaseTarget n := by
  rw [q1NodalNewNodePhaseSteps]
  rw [np_flat_matrix
    (fun a => (List.finRange n).flatMap (q1NodalNewNodePhaseBitSteps n a))
    (fun a x => ((List.finRange n).map (fun j => npBitAngle n a j x)).sum)
    (fun a => np_flat_matrix (q1NodalNewNodePhaseBitSteps n a) (npBitAngle n a)
      (np_bit_matrix n a) (List.finRange n)) (List.finRange 2)]
  congr 1
  funext x
  unfold q1NodalNewNodePhaseRawValue
  congr 1
  rw [←List.ofFn_eq_map,List.sum_ofFn,Fin.sum_univ_two,np_axis_angle,np_axis_angle]
  simp only [q1NodalNewNodePhaseRawAngle]
  push_cast
  ring

/-- The full actual matrix has the original raw negative offset phase; p00 is fixed. -/
theorem q1_nodal_new_node_phase_matrix :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1NodalNewNodePhaseSteps n)=q1NodalNewNodePhaseTarget n ∧
    (∀ x : Reg (q1NodalNewNodePhaseWidth n),
      q1NodalNewNodePhaseParity n x 0=false →
      q1NodalNewNodePhaseParity n x 1=false →
      Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
          (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
        (reflectionCompile (q1NodalNewNodePhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x) := by
  intro n
  refine ⟨np_full_matrix n,?_⟩
  intro x h0 h1
  rw [run_reflectionCompile,np_full_matrix,q1NodalNewNodePhaseTarget,applyGate_diagonal_ket]
  simp [q1NodalNewNodePhaseRawValue,q1NodalNewNodePhaseRawAngle,h0,h1]

private theorem np_bit_legal (n : ℕ) (a : Fin 2) (j : Fin n) :
    reflectionLegal (q1NodalNewNodePhaseBitSteps n a j) := by
  simp [q1NodalNewNodePhaseBitSteps,q1LSBQFTGateSteps,reflectionLegal,reflectionGateLegal,
    rz_unitary,np_distinct n a j]

private theorem np_legal (n : ℕ) : reflectionLegal (q1NodalNewNodePhaseSteps n) := by
  intro g hg
  rw [q1NodalNewNodePhaseSteps] at hg
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hg
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
  exact np_bit_legal n a j g hj

private theorem np_flat_length {A B : Type*} (gs : A → List B) (m : ℕ)
    (h : ∀ a, (gs a).length=m) (l : List A) : (l.flatMap gs).length=l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons]
    ring

private theorem np_length (n : ℕ) : (q1NodalNewNodePhaseSteps n).length=10*n := by
  rw [q1NodalNewNodePhaseSteps,np_flat_length _ (n*5)]
  · simp only [List.length_finRange]
    omega
  · intro a
    rw [np_flat_length _ 5 (fun _ => rfl)]
    simp only [List.length_finRange]

private theorem np_zero_target : q1NodalNewNodePhaseTarget 0=1 := by
  unfold q1NodalNewNodePhaseTarget
  rw [←Matrix.diagonal_one]
  congr 1
  funext x
  simp [q1NodalNewNodePhaseRawValue,q1NodalNewNodePhaseRawAngle,boolean_word_lsb_value]

/-- Every actual CP primitive, its full width and the empty boundary word are charged. -/
theorem q1_nodal_new_node_phase_resources :
  (∀ n : ℕ,
    let gs := q1NodalNewNodePhaseSteps n
    reflectionLegal gs ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodePhaseWidth n)) ℂ ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      gs.length=10*n ∧ q1NodalNewNodePhaseWidth n=2*n+2) ∧
  q1NodalNewNodePhaseSteps 0=[] ∧
  q1NodalNewNodePhaseTarget 0=1 := by
  refine ⟨?_,rfl,np_zero_target⟩
  intro n
  exact ⟨np_legal n,reflectionProgramMatrix_unitary _ (np_legal n),
    queryCount_reflectionCompile _,gateCount_reflectionCompile _,np_length n,rfl⟩

private theorem np_label_frequency (n : ℕ) (k : Fin (2^n) × Fin (2^n))
    (p : Fin 2 × Fin 2) (a : Fin 2) :
    q1NodalNewNodePhaseFrequency n (q1NodalNewNodePhaseLabelWord n k p) a =
      (![booleanWordLSBFromNat n k.1.val,booleanWordLSBFromNat n k.2.val] : Fin 2 → Reg n) a := by
  fin_cases a
  · change q1NodalNewNodePhaseFrequency n (q1NodalNewNodePhaseLabelWord n k p) 0=
      booleanWordLSBFromNat n k.1.val
    funext j
    simp only [q1NodalNewNodePhaseFrequency,q1NodalNewNodePhaseFrequencyWire,
      q1NodalNewNodePhaseLabelWord,Fin.val_zero,zero_mul,zero_add,dif_pos j.isLt]
  · change q1NodalNewNodePhaseFrequency n (q1NodalNewNodePhaseLabelWord n k p) 1=
      booleanWordLSBFromNat n k.2.val
    funext j
    have h0 : ¬n+j.val<n := by omega
    have h1 : n+j.val<2*n := by have := j.isLt; omega
    simp only [q1NodalNewNodePhaseFrequency,q1NodalNewNodePhaseFrequencyWire,
      q1NodalNewNodePhaseLabelWord,Fin.val_one,one_mul,dif_neg h0,dif_pos h1,
      Nat.add_sub_cancel_left]

private theorem np_label_parity (n : ℕ) (k : Fin (2^n) × Fin (2^n))
    (p : Fin 2 × Fin 2) (a : Fin 2) :
    q1NodalNewNodePhaseParity n (q1NodalNewNodePhaseLabelWord n k p) a=
      decide ((![p.1,p.2] : Fin 2 → Fin 2) a=1) := by
  fin_cases a
  · change q1NodalNewNodePhaseParity n (q1NodalNewNodePhaseLabelWord n k p) 0=
      decide (p.1=1)
    have h0 : ¬2*n<n := by omega
    simp [q1NodalNewNodePhaseParity,q1NodalNewNodePhaseParityWire,
      q1NodalNewNodePhaseLabelWord,h0]
  · change q1NodalNewNodePhaseParity n (q1NodalNewNodePhaseLabelWord n k p) 1=
      decide (p.2=1)
    have h0 : ¬2*n+1<n := by omega
    have h1 : ¬2*n+1<2*n := by omega
    simp [q1NodalNewNodePhaseParity,q1NodalNewNodePhaseParityWire,
      q1NodalNewNodePhaseLabelWord,h0,h1]

private theorem np_label_decode (n : ℕ) (k : Fin (2^n)) :
    booleanWordLSBValue n (booleanWordLSBFromNat n k.val)=k.val := by
  have h := (boolean_word_lsb_from_nat_and_castSucc n k.val (fun _ => false)).1
  simpa only [Nat.mod_eq_of_lt k.isLt] using h

private theorem np_label_angle (n : ℕ) (k : Fin (2^n) × Fin (2^n)) (d : Fin 3) :
    q1NodalNewNodePhaseRawAngle n (q1NodalNewNodePhaseInput n k d)=
      q1NodalNewNodeColumnAngle (2^n) k d := by
  unfold q1NodalNewNodePhaseInput q1NodalNewNodePhaseRawAngle
  rw [np_label_frequency,np_label_frequency,np_label_parity,np_label_parity]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,np_label_decode]
  fin_cases d <;>
    norm_num [q1NodalNewNodeColumnAngle,q1DetailIndex] <;> ring

/-- The actual original Fin3 column word carries exactly the retained negative offset phase. -/
theorem q1_nodal_new_node_phase_original_column :
  ∀ (n : ℕ) (k : Fin (2^n) × Fin (2^n)) (d : Fin 3),
    let x := q1NodalNewNodePhaseInput n k d
    q1NodalNewNodePhaseRawValue n x=q1NodalNewNodeColumnPhase (2^n) k d ∧
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
        (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
      (reflectionCompile (q1NodalNewNodePhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=
      q1NodalNewNodeColumnPhase (2^n) k d • Qatlib.Foundations.PureStateMath.Ket x := by
  intro n k d
  dsimp only
  have hp : q1NodalNewNodePhaseRawValue n (q1NodalNewNodePhaseInput n k d)=
      q1NodalNewNodeColumnPhase (2^n) k d := by
    unfold q1NodalNewNodePhaseRawValue q1NodalNewNodeColumnPhase
    rw [np_label_angle]
  refine ⟨hp,?_⟩
  rw [run_reflectionCompile,np_full_matrix,q1NodalNewNodePhaseTarget,applyGate_diagonal_ket,hp]

end QuantumAlgorithmResearch.RitzQuantumAccess
