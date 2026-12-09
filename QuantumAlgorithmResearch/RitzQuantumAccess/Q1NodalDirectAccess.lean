import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccessGeneralData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamily
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalFrequencyRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual direct-family access transported to the original reduced nodal correction. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalDirectEntryProgram q1NodalDirectEntryResult

private theorem na_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem na_pad (n : ℕ) (k : Fin (2^n)) :
    booleanWordEncode (n+1) k.val = Fin.snoc (booleanWordLSBFromNat n k.val) false := by
  apply na_lsb_injective (n+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc n k.val
    (Fin.snoc (booleanWordLSBFromNat n k.val) false)).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ite_false, zero_mul,
    add_zero] at hs
  have hw := (boolean_word_lsb_from_nat_and_castSucc n k.val (fun _ => false)).1
  rw [Nat.mod_eq_of_lt k.isLt] at hw
  rw [hs, hw, boolean_word_encode_value, Nat.mod_eq_of_lt]
  have h : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  exact k.isLt.trans h

private theorem na_pad_low (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val<n) :
    booleanWordEncode w k.val i = booleanWordLSBFromNat n k.val ⟨i.val,hi⟩ := by
  subst w
  rw [na_pad]
  have he : i=(⟨i.val,hi⟩ : Fin n).castSucc := Fin.ext rfl
  simpa only [Fin.snoc_castSucc] using
    congrArg (Fin.snoc (booleanWordLSBFromNat n k.val) false : Reg (n+1)) he

private theorem na_pad_high (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val=n) : booleanWordEncode w k.val i=false := by
  subst w
  rw [na_pad]
  have he : i=Fin.last n := Fin.ext hi
  rw [he,Fin.snoc_last]

private def naRaw (n : ℕ) (k : Fin (2^n) × Fin (2^n)) : Reg (2*(2^n).size) :=
  booleanWordAdderInput (2^n).size (booleanWordEncode (2^n).size k.1.val)
    (booleanWordEncode (2^n).size k.2.val)

private def naInput (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    Reg (q1NodalDirectAccessWidth n p) :=
  q1ComputedMeanInput (q1NodalDirectAccessProgram n p)
    (q1TailInput (2*(2^n).size) (naRaw n a.2) (q1FormedEntryBits (0,0) a.1))

private theorem na_alias_first (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.castAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.1.val) (decide (a.1.1.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).1 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem na_alias_second (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.natAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.2.val) (decide (a.1.2.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).2 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem na_selected (n p : ℕ) (a : Q1AliasCoords (2^n))
    (i : Fin (q1NodalQFTWidth n)) :
    naInput n p a (q1NodalDirectAccessDataWires n p i) = q1NodalQFTAliasWord n a i := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [na_alias_first]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp (disch := omega) [naInput, q1NodalDirectAccessDataWires, q1ComputedMeanInput,
        q1TailInput, q1FormedEntryBits, Fin.ext_iff]
    · have hk := k.isLt
      have hne : k.val≠n := by omega
      have hne' : k.val≠2*n+1 := by omega
      have hin : k.val<2*(2^n).size+4 := by omega
      have hraw : k.val<2*(2^n).size := by omega
      have hw : k.val<(2^n).size := by omega
      simp [naInput,naRaw,q1NodalDirectAccessDataWires,q1ComputedMeanInput,q1TailInput,
        booleanWordAdderInput,hne,hne',hin,hraw,hw]
      exact na_pad_low n _ hs _ _ hk
  · rw [na_alias_second]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have he : n+1+n=2*n+1 := by omega
      have hn : 2*n+1≠n := by omega
      simp (disch := omega) [naInput,q1NodalDirectAccessDataWires,q1ComputedMeanInput,
        q1TailInput,q1FormedEntryBits,Fin.ext_iff,he,hn]
    · have hk := k.isLt
      have hne : k.val+(n+1)≠n := by omega
      have hne' : k.val+(n+1)≠2*n+1 := by omega
      have hin : k.val+(n+1)<2*(2^n).size+4 := by omega
      have hraw : k.val+(n+1)<2*(2^n).size := by omega
      have hw : ¬k.val+(n+1)<(2^n).size := by omega
      have hd : k.val+(n+1)-(2^n).size=k.val := by omega
      simp [naInput,naRaw,q1NodalDirectAccessDataWires,q1ComputedMeanInput,q1TailInput,
        booleanWordAdderInput,hne,hne',hin,hraw,hw,hd]
      exact na_pad_low n _ hs _ _ hk

private theorem na_outside (n p : ℕ) (a : Q1AliasCoords (2^n))
    (j : Fin (q1NodalDirectAccessWidth n p))
    (hj : ¬ ∃ i, q1NodalDirectAccessDataWires n p i=j) : naInput n p a j=false := by
  have hfirst : ¬j.val<n := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalDirectAccessDataWires, show j.val≠n by omega, show j.val≠2*n+1 by omega]
  have hsecond : ¬(n+1≤j.val ∧ j.val<2*n+1) := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalDirectAccessDataWires, show j.val≠n by omega, show j.val≠2*n+1 by omega]
  have halias1 : j.val ≠ 2*(2^n).size+2 := by
    intro hv
    apply hj
    refine ⟨⟨n,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalDirectAccessDataWires] using hv.symm
  have halias2 : j.val ≠ 2*(2^n).size+3 := by
    intro hv
    apply hj
    refine ⟨⟨2*n+1,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalDirectAccessDataWires, show 2*n+1≠n by omega] using hv.symm
  rw [Nat.size_pow] at halias1 halias2
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases h0 : j.val=n
  · have hin : n<2*(2^n).size+4 := by omega
    have hraw : n<2*(2^n).size := by omega
    have hw : n<(2^n).size := by omega
    simp only [naInput,naRaw,q1ComputedMeanInput,q1TailInput,booleanWordAdderInput,h0,
      dif_pos hin,dif_pos hraw,dif_pos hw]
    exact na_pad_high n _ hs _ _ rfl
  by_cases h1 : j.val=2*n+1
  · have hin : 2*n+1<2*(2^n).size+4 := by omega
    have hraw : 2*n+1<2*(2^n).size := by omega
    have hw : ¬2*n+1<(2^n).size := by omega
    have hd : 2*n+1-(2^n).size=n := by omega
    simp only [naInput,naRaw,q1ComputedMeanInput,q1TailInput,booleanWordAdderInput,h1,
      dif_pos hin,dif_pos hraw,dif_neg hw,hd]
    exact na_pad_high n _ hs _ _ rfl
  by_cases h2 : j.val=2*(n+1)
  · simp (disch := omega) [naInput,q1ComputedMeanInput,q1TailInput,
      Nat.size_pow,q1FormedEntryBits,h2]
  by_cases h3 : j.val=2*(n+1)+1
  · simp (disch := omega) [naInput,q1ComputedMeanInput,q1TailInput,
      Nat.size_pow,q1FormedEntryBits,h3]
  have hout : ¬j.val<2*(n+1)+4 := by omega
  simp [naInput,q1ComputedMeanInput,Nat.size_pow,hout]

private theorem na_input_word (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    naInput n p a = wireContextExtend (q1NodalDirectAccessDataWires n p)
      (fun _ => false) (q1NodalQFTAliasWord n a) := by
  funext j
  by_cases hj : ∃ i, q1NodalDirectAccessDataWires n p i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1]
    exact na_selected n p a i
  · rw [(wire_context_extend _ _ _ _).2.1 _ _ hj]
    exact na_outside n p a j hj

private abbrev naTailE (M m : ℕ) (p : BooleanDAGWord (M+4) m) := q1TailMatrixLabelInject M m p
private def naTailB (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :=
  q1ComputedMeanInput p (q1TailInput M s (fun _ => false))
private theorem na_tail_at (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) ((naTailE M m p) j) = q1FormedEntryBits i k j := by
  change (if hj : M+j.val < M+4 then q1TailInput M s (q1FormedEntryBits i k) ⟨M+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬M+j.val < M := by omega
  simp (disch := omega) [q1TailInput,hn]
private theorem na_tail_input (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (naTailE M m p) (naTailB M m p s) i k = q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (naTailE M m p) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,na_tail_at]
  · rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).2.1 _ j hj]
    by_cases hm : j.val < M+4
    · have hb : j.val < M := by
        by_contra hn
        let t : Fin 4 := ⟨j.val-M,by omega⟩
        apply hj
        refine ⟨t,?_⟩
        apply Fin.ext
        change M+(j.val-M)=j.val
        omega
      simp [naTailB,q1ComputedMeanInput,q1TailInput,hm,hb]
    · simp [naTailB,q1ComputedMeanInput,hm]
/-- Literal family success states equal the designated QFT alias states, wire by wire. -/
theorem q1_nodal_direct_access_ports :
  ∀ n p : ℕ,
  q1NodalDirectAccessFamilyFrame n p =
    q1NodalQFTLiftAliasFrame n (q1NodalDirectAccessDataWires n p) (fun _ => false) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalDirectAccessNodeFrame n p) := by
  intro n p
  refine ⟨?_, (q1_nodal_qft_lift n _ (q1NodalDirectAccessDataWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.1⟩
  ext x a
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalDirectEntryThresholdBits p) :=
    q1NodalDirectAccessProgram n p
  change (if x=q1EntryLabelInput (naTailE (2*((2:ℕ)^n).size)
      (q1NodalDirectEntryThresholdBits p) P)
    (naTailB (2*((2:ℕ)^n).size) (q1NodalDirectEntryThresholdBits p)
      P (naRaw n a.2)) (0,0) a.1 then (1:ℂ) else 0) = _
  rw [na_tail_input]
  change (if x=naInput n p a then (1:ℂ) else 0) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (q1NodalDirectAccessDataWires n p) (fun _ => false)
      (q1NodalQFTAliasWord n a)) x
  rw [na_input_word]
  rfl

/-- The complete actual word pays both QFT directions and all tail arithmetic gates. -/
theorem q1_nodal_direct_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalDirectEntryNodeBound (2^n) p
  let m := q1NodalDirectEntryThresholdBits p
  let gs := q1NodalDirectAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalDirectAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*C+16*m^2+30*m+11+10*(n+1)^2 ∧
    q1NodalDirectAccessWidth n p ≤ 2*(2^n).size+4+C+(4*m+1) := by
  intro n p
  dsimp only
  have hd := q1_nodal_direct_entry_resources (2^n) p
  dsimp only at hd
  have hn : (q1NodalDirectAccessProgram n p).nodes ≤ q1NodalDirectEntryNodeBound (2^n) p :=
    hd.2.2.2.1
  have ht := q1_tail_matrix_resources (2*(2^n).size) (q1NodalDirectEntryThresholdBits p)
    (q1NodalDirectAccessProgram n p)
  dsimp only at ht
  have hq := q1_nodal_qft_lift n _ (q1NodalDirectAccessDataWires n p) (fun _ => false)
  have hqi : (q1NodalQFTLiftAdjointSteps n (q1NodalDirectAccessDataWires n p)).length =
      2*q1LSBQFTGateBudget (n+1) :=
    (gateCount_reflectionCompile _).symm.trans hq.2.2.2.2.1
  have hqf : (q1NodalQFTLiftSteps n (q1NodalDirectAccessDataWires n p)).length =
      2*q1LSBQFTGateBudget (n+1) :=
    (gateCount_reflectionCompile _).symm.trans hq.2.2.2.1
  have hl : reflectionLegal (q1NodalDirectAccessSteps n p) := by
    rw [q1NodalDirectAccessSteps, reflectionLegal_append, reflectionLegal_append]
    exact ⟨⟨hq.2.1, ht.1⟩, hq.1⟩
  refine ⟨hl, reflectionProgramMatrix_unitary _ hl, queryCount_reflectionCompile _,
    gateCount_reflectionCompile _, ?_, ?_⟩
  · have htail := ht.2.2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,hquad⟩ := q1_nodal_qft_resources n
    simp only [q1NodalDirectAccessSteps, List.length_append, hqi, hqf]
    change (q1NodalDirectAccessFrequencySteps n p).length ≤
      60*(q1NodalDirectAccessProgram n p).nodes+16*(q1NodalDirectEntryThresholdBits p)^2+
        30*q1NodalDirectEntryThresholdBits p+11 at htail
    omega
  · change 2*(2^n).size+4+(q1NodalDirectAccessProgram n p).nodes+
        (4*q1NodalDirectEntryThresholdBits p+1) ≤ _
    omega

private theorem fe_matrix_norm_le_general {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : n → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

private theorem fe_fin2x2_norm_le_of_entry (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 4 * ε := by
  refine fe_matrix_norm_le_general A (4 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) (0, 0)‖ ^ 2 + ‖(A *ᵥ v) (0, 1)‖ ^ 2 +
        ‖(A *ᵥ v) (1, 0)‖ ^ 2 + ‖(A *ᵥ v) (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hrow (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ≤ ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) := by
    have heq : (A *ᵥ v) i =
        A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) +
          A i (1, 0) * v (1, 0) + A i (1, 1) * v (1, 1) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    rw [heq]
    have h1 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) + A i (1, 0) * v (1, 0))
      (A i (1, 1) * v (1, 1))
    have h2 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1))
      (A i (1, 0) * v (1, 0))
    have h3 := norm_add_le (A i (0, 0) * v (0, 0)) (A i (0, 1) * v (0, 1))
    rw [norm_mul] at h1 h2 h3
    rw [norm_mul] at h3
    have m00 := mul_le_mul_of_nonneg_right (hA i (0, 0)) (norm_nonneg (v (0, 0)))
    have m01 := mul_le_mul_of_nonneg_right (hA i (0, 1)) (norm_nonneg (v (0, 1)))
    have m10 := mul_le_mul_of_nonneg_right (hA i (1, 0)) (norm_nonneg (v (1, 0)))
    have m11 := mul_le_mul_of_nonneg_right (hA i (1, 1)) (norm_nonneg (v (1, 1)))
    linarith
  have hrow_sq (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ^ 2 ≤ 4 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤
        (ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖)) ^ 2 := by nlinarith
    have hcs : (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) ^ 2 ≤
        4 * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v (0, 0)‖ - ‖v (0, 1)‖), sq_nonneg (‖v (0, 0)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 0)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (0, 1)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 1)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (1, 0)‖ - ‖v (1, 1)‖)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (4 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h00 := hrow_sq (0, 0)
    have h01 := hrow_sq (0, 1)
    have h10 := hrow_sq (1, 0)
    have h11 := hrow_sq (1, 1)
    nlinarith [hAv_sq, h00, h01, h10, h11]
  have hnonneg : 0 ≤ 4 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]


private theorem fe_block_diagonal_slice {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (v : Qatlib.Foundations.PureStateMath.QState (A × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem fe_block_diagonal_norm_le {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [fe_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs


private def fe_prefix (N : ℕ) (k : Fin N × Fin N) : Reg (2*N.size) :=
  q1FrequencyRitzMatrixPrefix N k.1 k.2

private theorem fe_prefix_injective (N : ℕ) : Function.Injective (fe_prefix N) :=
  q1_frequency_ritz_matrix_prefix_injective N

private noncomputable def fe_signal (N p : ℕ) (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixSignal (2*N.size) (q1NodalDirectEntryThresholdBits p)
    (q1NodalDirectEntryProgram N p) (fe_prefix N k)

private theorem fe_signal_value (N p : ℕ) (k : Fin N × Fin N)
    (e f : Fin 2 × Fin 2) :
    fe_signal N p k e f =
      (q1ComparisonValue (q1NodalDirectEntryThresholdBits p)
        (q1NodalDirectEntryResult N p (q1FrequencyRitzInput N k.1 k.2 e f)) : ℂ) := by
  unfold fe_signal q1TailMatrixSignal q1NodalDirectEntryResult q1ComputedMeanWord
  rfl

private theorem fe_corner (N p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N p)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
      (q1NodalDirectFrequencyFrame N p) =
        (fun i j => (Matrix.blockDiagonal (fe_signal N p)) i j/4) := by
  exact q1_tail_family_corner (2*N.size) (q1NodalDirectEntryThresholdBits p)
    (q1NodalDirectEntryProgram N p) (fe_prefix N) (fe_prefix_injective _)

private theorem fe_encoded (N p : ℕ) :
    (128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N p)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
      (q1NodalDirectFrequencyFrame N p) =
        Matrix.blockDiagonal (fun k => (32:ℂ) • fe_signal N p k) := by
  rw [fe_corner]
  ext ⟨e,k⟩ ⟨f,l⟩
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.blockDiagonal_apply]
  by_cases h : k=l
  · subst l
    simp only [ite_true]
    norm_num
    ring
  · simp [h]

private theorem fe_frequency_from_entry (N : ℕ) [NeZero N] (p : ℕ)
    (he : ∀ (j l : Fin N) (e f : Fin 2 × Fin 2),
      ‖(32:ℂ)*(q1ComparisonValue (q1NodalDirectEntryThresholdBits p)
        (q1NodalDirectEntryResult N p (q1FrequencyRitzInput N j l e f)) : ℂ)-
          q1NodalRationalRitzBlock N (j,l) e f‖≤1/(2:ℝ)^(p+4)) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily N)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
      (q1NodalDirectFrequencyFrame N p) (q1NodalDirectFrequencyFrame N p)
      128 (1/(2:ℝ)^p) := by
  have ht := q1_tail_family_block_encoding (2*N.size)
    (q1NodalDirectEntryThresholdBits p) (q1NodalDirectEntryProgram N p)
    (fe_prefix N) (fe_prefix_injective _)
  refine ⟨ht.unitary,ht.left_isometry,ht.right_isometry,by norm_num,by positivity,?_⟩
  rw [fe_encoded,q1NodalRationalRitzFamily,←Matrix.blockDiagonal_sub]
  apply fe_block_diagonal_norm_le _ _ (by positivity)
  intro k
  have hb : ‖q1NodalRationalRitzBlock N k-(32:ℂ) • fe_signal N p k‖≤
      4*(1/(2:ℝ)^(p+4)) := by
    apply fe_fin2x2_norm_le_of_entry _ _ (by positivity)
    intro e f
    simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,fe_signal_value,
      norm_sub_rev] using he k.1 k.2 e f
  refine hb.trans ?_
  have hp : (0:ℝ)≤1/(2:ℝ)^p := by positivity
  have heq : 4*(1/(2:ℝ)^(p+4))=(1/4:ℝ)*(1/(2:ℝ)^p) := by
    rw [pow_add]
    norm_num
    ring
  rw [heq]
  linarith

/-- For every positive N, the same actual direct-entry and tail word encodes
the complete original unrotated rational family, with no frequency-count
loss. This is a frequency-family port, not a literal fine-label alias packer. -/
theorem q1_nodal_direct_frequency_block_encoding_all_sizes (N : ℕ) [NeZero N] (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily N)
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N p))
      (q1NodalDirectFrequencyFrame N p) (q1NodalDirectFrequencyFrame N p)
      128 (1/(2:ℝ)^p) := by
  exact fe_frequency_from_entry N p (q1_nodal_direct_entry_signal_error N p)

/-- The existing dyadic interface is the unchanged-word specialization of
the all-positive-size frequency-family theorem. -/
theorem q1_nodal_direct_frequency_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily (2^n))
      (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n p))
      (q1NodalDirectAccessFamilyFrame n p) (q1NodalDirectAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p) := by
  intro n p
  exact q1_nodal_direct_frequency_block_encoding_all_sizes (2^n) p


private theorem od_compress_conjugate {H G A : Type*}
    [Fintype H] [Fintype G] [Fintype A]
    (J : Matrix H G ℂ) (F : Matrix H A ℂ) (Q U : Matrix H H ℂ)
    (W : Matrix G A ℂ) (hback : Qᴴ*J=F*Wᴴ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress J (Q*U*Qᴴ) J=W*Qatlib.Concepts.Execution.WorkspaceCP.compress F U F*Wᴴ := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.compress
  calc
    _ = (Qᴴ*J)ᴴ*U*(Qᴴ*J) := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by
      rw [hback]
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem od_reconstruct {G A : Type*} [Fintype G] [DecidableEq G] [Fintype A]
    (W : Matrix G A ℂ) (D : Matrix G G ℂ) (F : Matrix A A ℂ) (κ : ℝ)
    (hW : W*Wᴴ=1) (hD : Wᴴ*D*W=(κ:ℂ) • F) :
    D=κ • (W*F*Wᴴ) := by
  calc
    D=W*(Wᴴ*D*W)*Wᴴ := by
      simp only [←Matrix.mul_assoc]
      rw [hW,Matrix.one_mul,Matrix.mul_assoc, hW,Matrix.mul_one]
    _ = _ := by
      rw [hD]
      simp only [Matrix.mul_smul,Matrix.smul_mul,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      rfl

private theorem od_norm_conjugate {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (W : Matrix G A ℂ) (B : Matrix A A ℂ)
    (hW : ‖W‖≤1) (hWH : ‖Wᴴ‖≤1) : ‖W*B*Wᴴ‖≤‖B‖ := by
  calc
    _ ≤ ‖W*B‖*‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖*‖B‖)*‖Wᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*‖B‖)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) hWH (norm_nonneg _) (by simpa only [one_mul] using norm_nonneg B)
    _ = _ := by ring

private theorem od_error_transport {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (W : Matrix G A ℂ) (F C : Matrix A A ℂ)
    (D C' : Matrix G G ℂ) (κ ε : ℝ)
    (hκ : 0≤κ) (hW : ‖W‖≤1) (hWH : ‖Wᴴ‖≤1)
    (hD : D=κ • (W*F*Wᴴ)) (hC : C'=W*C*Wᴴ)
    (he : ‖F-(128:ℝ) • C‖≤ε) :
    ‖D-(128*κ) • C'‖≤κ*ε := by
  have hid : D-(128*κ) • C'=κ • (W*(F-(128:ℝ) • C)*Wᴴ) := by
    rw [hD,hC]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,
      smul_smul,mul_comm (128:ℝ) κ]
  rw [hid,norm_smul,Real.norm_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left ((od_norm_conjugate W _ hW hWH).trans he) hκ

private theorem od_original_access_transport (n p : ℕ)
    (hports : q1NodalDirectAccessFamilyFrame n p=
      q1NodalQFTLiftAliasFrame n (q1NodalDirectAccessDataWires n p) (fun _ => false) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalDirectAccessNodeFrame n p))
    (hf : Qatlib.Concepts.BlockEncoding.BlockEncoding (q1NodalRationalRitzFamily (2^n))
      (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n p))
      (q1NodalDirectAccessFamilyFrame n p) (q1NodalDirectAccessFamilyFrame n p)
      128 (1/(2:ℝ)^p))
    (hu : reflectionProgramMatrix (q1NodalDirectAccessSteps n p) ∈
      Matrix.unitaryGroup (Reg (q1NodalDirectAccessWidth n p)) ℂ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^n))
      (reflectionProgramMatrix (q1NodalDirectAccessSteps n p))
      (q1NodalDirectAccessNodeFrame n p) (q1NodalDirectAccessNodeFrame n p)
      (128*q1RitzMeshScale (2^n)) (q1RitzMeshScale (2^n)/(2:ℝ)^p) := by
  let W := q1NodalAliasFourier2D (2^n)
  let Q := reflectionProgramMatrix (q1NodalQFTLiftSteps n (q1NodalDirectAccessDataWires n p))
  let J := q1NodalDirectAccessNodeFrame n p
  let A := q1NodalDirectAccessFamilyFrame n p
  let U := reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n p)
  have hlift := q1_nodal_qft_lift n (q1NodalDirectAccessWidth n p)
    (q1NodalDirectAccessDataWires n p) (fun _ => false)
  rcases hlift with ⟨hl,_,_,_,_,_,_,_,_,_,hback⟩
  have hi : reflectionProgramMatrix
      (q1NodalQFTLiftAdjointSteps n (q1NodalDirectAccessDataWires n p))=Qᴴ :=
    reflectionAdjoint_matrix _ hl
  have hb : Qᴴ*J=A*Wᴴ := by
    rw [hi] at hback
    simpa only [J,A,W,q1NodalDirectAccessNodeFrame,hports.1] using hback
  have hfull : reflectionProgramMatrix (q1NodalDirectAccessSteps n p)=Q*U*Qᴴ := by
    rw [q1NodalDirectAccessSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,hi]
    simp only [Q,U,Matrix.mul_assoc]
  have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress J (reflectionProgramMatrix (q1NodalDirectAccessSteps n p)) J=
      W*Qatlib.Concepts.Execution.WorkspaceCP.compress A U A*Wᴴ := by
    rw [hfull]
    exact od_compress_conjugate J A Q U W hb
  have hW := q1_nodal_alias_fourier_2d_unitary (2^n)
  have hnW : ‖W‖≤1 := isometry_norm_le hW.1
  have hnWH : ‖Wᴴ‖≤1 := isometry_norm_le (by
    change (Wᴴ)ᴴ*Wᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using hW.2)
  have hk : 0<q1RitzMeshScale (2^n) := by unfold q1RitzMeshScale; positivity
  refine ⟨hu,hports.2,hports.2,mul_pos (by norm_num) hk,by positivity,?_⟩
  have hd : q1PeriodicReducedRitz2D (2^n)=q1RitzMeshScale (2^n) •
      (W*q1NodalRationalRitzFamily (2^n)*Wᴴ) :=
    od_reconstruct W _ _ _ hW.2 (q1_periodic_reduced_ritz_unrotated_alias (2^n))
  have he := od_error_transport W (q1NodalRationalRitzFamily (2^n))
    (Qatlib.Concepts.Execution.WorkspaceCP.compress A U A) (q1PeriodicReducedRitz2D (2^n))
    (Qatlib.Concepts.Execution.WorkspaceCP.compress J (reflectionProgramMatrix (q1NodalDirectAccessSteps n p)) J)
    (q1RitzMeshScale (2^n)) (1/(2:ℝ)^p) hk.le hnW hnWH hd hc hf.error_le
  simpa only [J,mul_one_div] using he

/-- The same paid inverse/tail/forward word encodes the original reduced-grid Ritz operator. -/
theorem q1_nodal_direct_access_block_encoding :
  ∀ n p : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedRitz2D (2^n))
      (reflectionProgramMatrix (q1NodalDirectAccessSteps n p))
      (q1NodalDirectAccessNodeFrame n p) (q1NodalDirectAccessNodeFrame n p)
      (128*q1RitzMeshScale (2^n)) (q1RitzMeshScale (2^n)/(2 : ℝ)^p) := by
  intro n p
  exact od_original_access_transport n p (q1_nodal_direct_access_ports n p)
    (q1_nodal_direct_frequency_block_encoding n p)
    (q1_nodal_direct_access_resources n p).2.1

end QuantumAlgorithmResearch.RitzQuantumAccess
