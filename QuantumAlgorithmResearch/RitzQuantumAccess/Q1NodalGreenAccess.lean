import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-! One actual arithmetic/mean/QFT word for the original reduced Green. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalGreenEntryProgram q1NodalGreenEntryResult

private theorem ng_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem ng_pad (n : ℕ) (k : Fin (2^n)) :
    booleanWordEncode (n+1) k.val = Fin.snoc (booleanWordLSBFromNat n k.val) false := by
  apply ng_lsb_injective (n+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc n k.val
    (Fin.snoc (booleanWordLSBFromNat n k.val) false)).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ite_false, zero_mul,
    add_zero] at hs
  have hw := (boolean_word_lsb_from_nat_and_castSucc n k.val (fun _ => false)).1
  rw [Nat.mod_eq_of_lt k.isLt] at hw
  rw [hs, hw, boolean_word_encode_value, Nat.mod_eq_of_lt]
  have h : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  exact k.isLt.trans h

private theorem ng_pad_low (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val<n) :
    booleanWordEncode w k.val i = booleanWordLSBFromNat n k.val ⟨i.val,hi⟩ := by
  subst w
  rw [ng_pad]
  have he : i=(⟨i.val,hi⟩ : Fin n).castSucc := Fin.ext rfl
  simpa only [Fin.snoc_castSucc] using
    congrArg (Fin.snoc (booleanWordLSBFromNat n k.val) false : Reg (n+1)) he

private theorem ng_pad_high (n w : ℕ) (hw : w=n+1) (k : Fin (2^n))
    (i : Fin w) (hi : i.val=n) : booleanWordEncode w k.val i=false := by
  subst w
  rw [ng_pad]
  have he : i=Fin.last n := Fin.ext hi
  rw [he,Fin.snoc_last]

private def ngInput (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    Reg (q1NodalGreenAccessWidth n p) :=
  q1ComputedMeanInput (q1NodalGreenAccessProgram n p)
    (q1NodalGreenInput (2^n) a.2.1 a.2.2 a.1)

private theorem ng_alias_first (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.castAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.1.val) (decide (a.1.1.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).1 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem ng_alias_second (n : ℕ) (a : Q1AliasCoords (2^n)) (i : Fin (n+1)) :
    q1NodalQFTAliasWord n a (Fin.natAdd (n+1) i) =
      (Fin.snoc (booleanWordLSBFromNat n a.2.2.val) (decide (a.1.2.val=1)) : Reg (n+1)) i := by
  change ((q1NodalQFTSplit n) (q1NodalQFTAliasWord n a)).2 i = _
  rw [q1NodalQFTAliasWord, Equiv.apply_symm_apply]

private theorem ng_selected (n p : ℕ) (a : Q1AliasCoords (2^n))
    (i : Fin (q1NodalQFTWidth n)) :
    ngInput n p a (q1NodalGreenAccessDataWires n p i) = q1NodalQFTAliasWord n a i := by
  have hs : (2^n).size=n+1 := Nat.size_pow
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [ng_alias_first]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp (disch := omega) [ngInput,q1NodalGreenAccessDataWires,q1ComputedMeanInput,
        q1NodalGreenInput,Fin.ext_iff]
    · have hk := k.isLt
      have hne : k.val≠n := by omega
      have hne' : k.val≠2*n+1 := by omega
      have hin : k.val<2*(2^n).size+2 := by omega
      have hw : k.val<(2^n).size := by omega
      simp [ngInput,q1NodalGreenAccessDataWires,q1ComputedMeanInput,q1NodalGreenInput,
        hne,hne',hin,hw]
      exact ng_pad_low n _ hs _ _ hk
  · rw [ng_alias_second]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have he : n+1+n=2*n+1 := by omega
      have hn : 2*n+1≠n := by omega
      have hlt : ¬2*(2^n).size+1<(2^n).size := by omega
      simp (disch := omega) [ngInput,q1NodalGreenAccessDataWires,q1ComputedMeanInput,
        q1NodalGreenInput,Fin.ext_iff,he,hn,hlt]
    · have hk := k.isLt
      have hne : k.val+(n+1)≠n := by omega
      have hne' : k.val+(n+1)≠2*n+1 := by omega
      have hin : k.val+(n+1)<2*(2^n).size+2 := by omega
      have hw : ¬k.val+(n+1)<(2^n).size := by omega
      have hw' : k.val+(n+1)<2*(2^n).size := by omega
      have hd : k.val+(n+1)-(2^n).size=k.val := by omega
      simp [ngInput,q1NodalGreenAccessDataWires,q1ComputedMeanInput,q1NodalGreenInput,
        hne,hne',hin,hw,hw',hd]
      exact ng_pad_low n _ hs _ _ hk

private theorem ng_outside (n p : ℕ) (a : Q1AliasCoords (2^n))
    (j : Fin (q1NodalGreenAccessWidth n p))
    (hj : ¬ ∃ i, q1NodalGreenAccessDataWires n p i=j) : ngInput n p a j=false := by
  have hfirst : ¬j.val<n := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalGreenAccessDataWires,show j.val≠n by omega,show j.val≠2*n+1 by omega]
  have hsecond : ¬(n+1≤j.val ∧ j.val<2*n+1) := by
    intro hv
    apply hj
    refine ⟨⟨j.val,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simp [q1NodalGreenAccessDataWires,show j.val≠n by omega,show j.val≠2*n+1 by omega]
  have halias1 : j.val ≠ 2*(2^n).size := by
    intro hv
    apply hj
    refine ⟨⟨n,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalGreenAccessDataWires] using hv.symm
  have halias2 : j.val ≠ 2*(2^n).size+1 := by
    intro hv
    apply hj
    refine ⟨⟨2*n+1,by dsimp [q1NodalQFTWidth]; omega⟩,?_⟩
    apply Fin.ext
    simpa [q1NodalGreenAccessDataWires,show 2*n+1≠n by omega] using hv.symm
  have hs : (2^n).size=n+1 := Nat.size_pow
  by_cases h0 : j.val=n
  · have hin : n<2*(2^n).size+2 := by omega
    have hw : n<(2^n).size := by omega
    simp only [ngInput,q1ComputedMeanInput,q1NodalGreenInput,h0,
      dif_pos hin,dif_pos hw]
    exact ng_pad_high n _ hs _ _ rfl
  by_cases h1 : j.val=2*n+1
  · have hin : 2*n+1<2*(2^n).size+2 := by omega
    have hw : ¬2*n+1<(2^n).size := by omega
    have hw' : 2*n+1<2*(2^n).size := by omega
    have hd : 2*n+1-(2^n).size=n := by omega
    simp only [ngInput,q1ComputedMeanInput,q1NodalGreenInput,h1,
      dif_pos hin,dif_neg hw,dif_pos hw',hd]
    exact ng_pad_high n _ hs _ _ rfl
  have hout : ¬j.val<2*(2^n).size+2 := by omega
  simp [ngInput,q1ComputedMeanInput,hout]

private theorem ng_input_word (n p : ℕ) (a : Q1AliasCoords (2^n)) :
    ngInput n p a=wireContextExtend (q1NodalGreenAccessDataWires n p) (fun _ => false)
      (q1NodalQFTAliasWord n a) := by
  funext j
  by_cases hj : ∃ i, q1NodalGreenAccessDataWires n p i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1,ng_selected]
  · rw [(wire_context_extend _ _ _ _).2.1 _ j hj,ng_outside n p a j hj]

/-- Literal original-label input states are the actual mapped QFT alias states. -/
theorem q1_nodal_green_access_ports :
  ∀ n p : ℕ,
  q1NodalGreenAccessFamilyFrame n p =
    q1NodalQFTLiftAliasFrame n (q1NodalGreenAccessDataWires n p) (fun _ => false) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalGreenAccessNodeFrame n p) := by
  intro n p
  refine ⟨?_,(q1_nodal_qft_lift n _ (q1NodalGreenAccessDataWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.1⟩
  ext x a
  change (if x=ngInput n p a then (1:ℂ) else 0)=
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (q1NodalGreenAccessDataWires n p) (fun _ => false)
      (q1NodalQFTAliasWord n a)) x
  rw [ng_input_word]
  rfl

private theorem ng_family_isometry (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalGreenAccessFamilyFrame n p) := by
  rw [(q1_nodal_green_access_ports n p).1]
  exact (q1_nodal_qft_lift n _ (q1NodalGreenAccessDataWires n p)
    (fun _ => false)).2.2.2.2.2.2.2.2.1

private theorem ng_input_injective (n p : ℕ) : Function.Injective (ngInput n p) := by
  intro a b h
  by_contra hn
  have hi := congrFun (congrFun (ng_family_isometry n p) a) b
  change (∑ x, star (Qatlib.Foundations.PureStateMath.Ket (ngInput n p a) x)*Qatlib.Foundations.PureStateMath.Ket (ngInput n p b) x) =
    (if a=b then (1:ℂ) else 0) at hi
  simp [Qatlib.Foundations.PureStateMath.Ket,h,hn] at hi

private theorem ng_raw_injective (n p : ℕ) : Function.Injective
    (fun a : Q1AliasCoords (2^n) => q1NodalGreenInput (2^n) a.2.1 a.2.2 a.1) := by
  intro a b h
  apply ng_input_injective n p
  exact congrArg (q1ComputedMeanInput (q1NodalGreenAccessProgram n p)) h

private theorem ng_corner (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalGreenAccessFamilyFrame n p)
      (reflectionProgramMatrix (q1NodalGreenAccessFrequencySteps n p))
      (q1NodalGreenAccessFamilyFrame n p)=
    Matrix.diagonal (fun a : Q1AliasCoords (2^n) =>
      (q1ComparisonValue (q1NodalGreenEntryThresholdBits p)
        (q1NodalGreenEntryResult (2^n) p (q1NodalGreenInput (2^n) a.2.1 a.2.2 a.1)) : ℂ)) := by
  change (((q1ComputedMeanFrame (q1NodalGreenAccessProgram n p))ᴴ *
    reflectionProgramMatrix (q1ComputedMeanSteps (q1NodalGreenAccessProgram n p)) *
    q1ComputedMeanFrame (q1NodalGreenAccessProgram n p)).submatrix
      (fun a : Q1AliasCoords (2^n) => q1NodalGreenInput (2^n) a.2.1 a.2.2 a.1)
      (fun a : Q1AliasCoords (2^n) => q1NodalGreenInput (2^n) a.2.1 a.2.2 a.1)) = _
  rw [q1_computed_mean_corner]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply]
  by_cases h : a=b
  · subst b
    simp only [ite_true]
    unfold q1ComputedMeanWord q1NodalGreenEntryResult
    rfl
  · simp only [if_neg h]
    split_ifs with he
    · exact False.elim (h (ng_raw_injective n p he))
    · rfl


private theorem ng_diagonal_error {A : Type*} [Fintype A] [DecidableEq A]
    (f g : A → ℝ) (ε : ℝ) (hε : 0≤ε) (h : ∀ a, |f a-g a|≤ε) :
    ‖Matrix.diagonal (fun a => (f a : ℂ))-
      Matrix.diagonal (fun a => (g a : ℂ))‖≤ε := by
  rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro a
  simpa only [Pi.sub_apply,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h a

private theorem ng_word_resources (n p : ℕ) :
  let m := q1NodalGreenEntryThresholdBits p
  let gs := q1NodalGreenAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalGreenAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*(q1NodalGreenAccessProgram n p).nodes+16*m^2+30*m+1+10*(n+1)^2 := by
  dsimp only
  have ht := q1_computed_mean_resources (2*(2^n).size+2) (q1NodalGreenEntryThresholdBits p)
    (q1NodalGreenAccessProgram n p)
  dsimp only at ht
  have hq := q1_nodal_qft_lift n _ (q1NodalGreenAccessDataWires n p) (fun _ => false)
  have hqi : (q1NodalQFTLiftAdjointSteps n (q1NodalGreenAccessDataWires n p)).length =
      2*q1LSBQFTGateBudget (n+1) :=
    (gateCount_reflectionCompile _).symm.trans hq.2.2.2.2.1
  have hqf : (q1NodalQFTLiftSteps n (q1NodalGreenAccessDataWires n p)).length =
      2*q1LSBQFTGateBudget (n+1) :=
    (gateCount_reflectionCompile _).symm.trans hq.2.2.2.1
  have hl : reflectionLegal (q1NodalGreenAccessSteps n p) := by
    rw [q1NodalGreenAccessSteps,reflectionLegal_append,reflectionLegal_append]
    exact ⟨⟨hq.2.1,ht.1⟩,hq.1⟩
  refine ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    gateCount_reflectionCompile _,?_⟩
  have htail := ht.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,hquad⟩ := q1_nodal_qft_resources n
  simp only [q1NodalGreenAccessSteps,List.length_append,hqi,hqf]
  change (q1NodalGreenAccessFrequencySteps n p).length ≤
    60*(q1NodalGreenAccessProgram n p).nodes+16*(q1NodalGreenEntryThresholdBits p)^2+
      30*q1NodalGreenEntryThresholdBits p+1 at htail
  omega

private theorem ng_compress_conjugate {H G A : Type*}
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

private theorem ng_norm_conjugate {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (W : Matrix G A ℂ) (B : Matrix A A ℂ)
    (hW : ‖W‖≤1) (hWH : ‖Wᴴ‖≤1) : ‖W*B*Wᴴ‖≤‖B‖ := by
  calc
    _ ≤ ‖W*B‖*‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖*‖B‖)*‖Wᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*‖B‖)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) hWH (norm_nonneg _) (by simpa only [one_mul] using norm_nonneg B)
    _ = _ := by ring

private theorem ng_reconstruct {G A : Type*} [Fintype G] [DecidableEq G] [Fintype A]
    (W : Matrix G A ℂ) (D : Matrix G G ℂ) (F : Matrix A A ℂ)
    (hW : W*Wᴴ=1) (hD : Wᴴ*D*W=F) : D=W*F*Wᴴ := by
  calc
    D=W*(Wᴴ*D*W)*Wᴴ := by
      simp only [←Matrix.mul_assoc]
      rw [hW,Matrix.one_mul,Matrix.mul_assoc,hW,Matrix.mul_one]
    _ = _ := by rw [hD]

private theorem ng_original_transport (n p : ℕ)
    (hf : Qatlib.Concepts.BlockEncoding.BlockEncoding
      (Matrix.diagonal (fun a : Q1AliasCoords (2^n) =>
        (q1NodalGreenScalar (2^n) a.2.1 a.2.2 a.1 : ℂ)))
      (reflectionProgramMatrix (q1NodalGreenAccessFrequencySteps n p))
      (q1NodalGreenAccessFamilyFrame n p) (q1NodalGreenAccessFamilyFrame n p)
      1 (1/(2:ℝ)^p)) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^n))
      (reflectionProgramMatrix (q1NodalGreenAccessSteps n p))
      (q1NodalGreenAccessNodeFrame n p) (q1NodalGreenAccessNodeFrame n p)
      1 (1/(2:ℝ)^p) := by
  let W := q1NodalAliasFourier2D (2^n)
  let Q := reflectionProgramMatrix (q1NodalQFTLiftSteps n (q1NodalGreenAccessDataWires n p))
  let J := q1NodalGreenAccessNodeFrame n p
  let A := q1NodalGreenAccessFamilyFrame n p
  let U := reflectionProgramMatrix (q1NodalGreenAccessFrequencySteps n p)
  let F := Matrix.diagonal (fun a : Q1AliasCoords (2^n) =>
    (q1NodalGreenScalar (2^n) a.2.1 a.2.2 a.1 : ℂ))
  have hp := q1_nodal_green_access_ports n p
  have hlift := q1_nodal_qft_lift n (q1NodalGreenAccessWidth n p)
    (q1NodalGreenAccessDataWires n p) (fun _ => false)
  rcases hlift with ⟨hl,_,_,_,_,_,_,_,_,_,hback⟩
  have hi : reflectionProgramMatrix
      (q1NodalQFTLiftAdjointSteps n (q1NodalGreenAccessDataWires n p))=Qᴴ :=
    reflectionAdjoint_matrix _ hl
  have hb : Qᴴ*J=A*Wᴴ := by
    rw [hi] at hback
    simpa only [J,A,W,q1NodalGreenAccessNodeFrame,hp.1] using hback
  have hfull : reflectionProgramMatrix (q1NodalGreenAccessSteps n p)=Q*U*Qᴴ := by
    rw [q1NodalGreenAccessSteps,reflectionProgramMatrix_append,reflectionProgramMatrix_append,hi]
    simp only [Q,U,Matrix.mul_assoc]
  have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress J (reflectionProgramMatrix (q1NodalGreenAccessSteps n p)) J=
      W*Qatlib.Concepts.Execution.WorkspaceCP.compress A U A*Wᴴ := by
    rw [hfull]
    exact ng_compress_conjugate J A Q U W hb
  have hW := q1_nodal_alias_fourier_2d_unitary (2^n)
  have hnW : ‖W‖≤1 := isometry_norm_le hW.1
  have hnWH : ‖Wᴴ‖≤1 := isometry_norm_le (by
    change (Wᴴ)ᴴ*Wᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using hW.2)
  refine ⟨(ng_word_resources n p).2.1,hp.2,hp.2,by norm_num,by positivity,?_⟩
  have hd : q1PeriodicReducedGreen2D (2*2^n)=W*F*Wᴴ :=
    ng_reconstruct W _ F hW.2 (q1_nodal_reduced_green_fourier (2^n))
  have he : ‖F-Qatlib.Concepts.Execution.WorkspaceCP.compress A U A‖≤1/(2:ℝ)^p := by
    simpa only [one_smul] using hf.error_le
  simp only [one_smul]
  rw [hd,hc,←Matrix.sub_mul,←Matrix.mul_sub]
  exact (ng_norm_conjugate W _ hnW hnWH).trans he

/-- The actual computed mean encodes the original Green diagonal without a dimension factor. -/
theorem q1_nodal_green_frequency_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding
    (Matrix.diagonal (fun a : Q1AliasCoords (2^n) =>
      (q1NodalGreenScalar (2^n) a.2.1 a.2.2 a.1 : ℂ)))
    (reflectionProgramMatrix (q1NodalGreenAccessFrequencySteps n p))
    (q1NodalGreenAccessFamilyFrame n p) (q1NodalGreenAccessFamilyFrame n p)
    1 (1/(2 : ℝ)^p) := by
  intro n p
  have hu := (q1_computed_mean_resources (2*(2^n).size+2)
    (q1NodalGreenEntryThresholdBits p) (q1NodalGreenAccessProgram n p)).2.2.2.2.2
  have hi := ng_family_isometry n p
  refine ⟨hu,hi,hi,by norm_num,by positivity,?_⟩
  simp only [one_smul]
  rw [ng_corner]
  apply ng_diagonal_error _ _ _ (by positivity)
  intro a
  have h := (q1_nodal_green_entry_signal_error (2^n) p a.2.1 a.2.2 a.1).1
  simpa only [abs_sub_comm] using h

/-- Both paid QFT directions transport this same actual word to the original reduced Green. -/
theorem q1_nodal_green_access_block_encoding :
  ∀ n p : ℕ,
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^n))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps n p))
    (q1NodalGreenAccessNodeFrame n p) (q1NodalGreenAccessNodeFrame n p)
    1 (1/(2 : ℝ)^p) := by
  intro n p
  exact ng_original_transport n p (q1_nodal_green_frequency_block_encoding n p)

/-- The same complete word pays every arithmetic and QFT gate and all physical wires. -/
theorem q1_nodal_green_access_resources :
  ∀ n p : ℕ,
  let C := q1NodalGreenEntryNodeBound (2^n) p
  let m := q1NodalGreenEntryThresholdBits p
  let gs := q1NodalGreenAccessSteps n p
  reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalGreenAccessWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧
    GateCount (reflectionCompile gs)=gs.length ∧
    gs.length ≤ 60*C+16*m^2+30*m+1+10*(n+1)^2 ∧
    q1NodalGreenAccessWidth n p ≤ 2*(2^n).size+2+C+(4*m+1) := by
  intro n p
  dsimp only
  have hd := q1_nodal_green_entry_resources (2^n) p
  dsimp only at hd
  have hn : (q1NodalGreenAccessProgram n p).nodes≤q1NodalGreenEntryNodeBound (2^n) p :=
    hd.2.2.2.1
  have hr := ng_word_resources n p
  dsimp only at hr
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,?_,?_⟩
  · have hl := hr.2.2.2.2
    omega
  · change 2*(2^n).size+2+(q1NodalGreenAccessProgram n p).nodes+
        (4*q1NodalGreenEntryThresholdBits p+1)≤_
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
