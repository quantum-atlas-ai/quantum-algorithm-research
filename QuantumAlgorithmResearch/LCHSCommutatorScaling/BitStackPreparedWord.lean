import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPreparedWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSelectPhase
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseWeightPrepare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordCounts
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalScaling
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! Paid numerical PREPARE and SELECT parameters from the same real run,
followed by literal equality with the original finite local word. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly Matrix
open scoped Classical BigOperators

private theorem outside_left (v : Fin 91 → List Bool) (f : Fin 95 → List Bool)
    (j : Fin 95) (hj : 91 ≤ j.val) : framedTapes preparedWordLeftPorts v f j=f j := by
  apply framed_off
  rintro ⟨i,hi⟩
  have hv := congrArg (fun x : Fin 95 => x.val) hi
  change i.val=j.val at hv
  omega

private theorem right_val (i : Fin 7) :
    (preparedWordRightPorts i).val=if i.val<3 then 17+i.val else 88+i.val := by
  fin_cases i <;> rfl

private theorem outside_right (v : Fin 7 → List Bool) (f : Fin 95 → List Bool)
    (j : Fin 95) (hj : j.val<91) (h17 : j.val ≠ 17) (h18 : j.val ≠ 18) (h19 : j.val ≠ 19) :
    framedTapes preparedWordRightPorts v f j=f j := by
  apply framed_off
  rintro ⟨i,hi⟩
  have hv := congrArg (fun x : Fin 95 => x.val) hi
  rw [right_val] at hv
  split_ifs at hv <;> omega

private theorem old_source (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) (i : Fin 3) :
    (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes ⟨17+i.val,by omega⟩ =
      decide (phaseWeightCoefficients nn ns ds ps ss fn fs i<0)::
        (phaseWeightCoefficients nn ns ds ps ss fn fs i).natAbs.bits := by
  have hR := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hR
  have hr := hR nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hr
  have hv := hr.2.1
  rw [hr.1] at hv
  have hp := congrArg (fun a : BitStackConfig 4560 43 => a.tapes ⟨17+i.val,by omega⟩) hv
  change (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes ⟨17+i.val,by omega⟩ =
    (phaseWeightPhaseOutput nn ns ds ps ss fn fs).tapes ⟨17+i.val,by omega⟩ at hp
  refine hp.trans ?_
  fin_cases i <;> rfl

private theorem left_input (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    (⟨0,fun i => preparedWordInputFrame nn ns ds ps ss qs fn fs (preparedWordLeftPorts i)⟩ :
      BitStackConfig 7457 91)=binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs := by
  apply congrArg (fun ts : Fin 91 → List Bool => (⟨0,ts⟩ : BitStackConfig 7457 91))
  funext i
  change (if h : i.val<91 then (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs).tapes ⟨i.val,h⟩ else []) = _
  rw [dif_pos i.isLt]
  rfl

private theorem right_input (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    (⟨0,fun i => preparedWordMiddleFrame nn ns ds ps ss qs fn fs (preparedWordRightPorts i)⟩ :
      BitStackConfig 32 7)=binarySelectPhaseInput (phaseWeightCoefficients nn ns ds ps ss fn fs) := by
  apply congrArg (fun ts : Fin 7 → List Bool => (⟨0,ts⟩ : BitStackConfig 32 7))
  funext i; fin_cases i
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordLeftPorts 17) = _
    rewrite [framed_at]
    exact old_source nn ns ds ps ss qs fn fs hD 0
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordLeftPorts 18) = _
    rewrite [framed_at]
    exact old_source nn ns ds ps ss qs fn fs hD 1
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordLeftPorts 19) = _
    rewrite [framed_at]
    exact old_source nn ns ds ps ss qs fn fs hD 2
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordRightPorts 3) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordRightPorts 4) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordRightPorts 5) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl
  · change framedTapes preparedWordLeftPorts _ _ (preparedWordRightPorts 6) = _
    rewrite [outside_left _ _ _ (by decide)]
    rfl

private theorem output_data_view (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    preparedWordDataView (binaryPreparedWordOutput nn ns ds ps ss qs fn fs)=
      binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs := by
  unfold preparedWordDataView binaryPreparedWordOutput
  apply congrArg (fun ts : Fin 91 → List Bool => (⟨7456,ts⟩ : BitStackConfig 7457 91))
  funext i
  simp only [Fin.snoc_castSucc]
  by_cases h0 : i=17
  · subst i
    change framedTapes preparedWordRightPorts _ _ (preparedWordRightPorts 0) = _
    rewrite [framed_at]
    exact (old_source nn ns ds ps ss qs fn fs hD 0).symm
  by_cases h1 : i=18
  · subst i
    change framedTapes preparedWordRightPorts _ _ (preparedWordRightPorts 1) = _
    rewrite [framed_at]
    exact (old_source nn ns ds ps ss qs fn fs hD 1).symm
  by_cases h2 : i=19
  · subst i
    change framedTapes preparedWordRightPorts _ _ (preparedWordRightPorts 2) = _
    rewrite [framed_at]
    exact (old_source nn ns ds ps ss qs fn fs hD 2).symm
  have hn0 : (preparedWordLeftPorts i).val ≠ 17 := by
    change i.val ≠ 17; intro h; exact h0 (Fin.ext h)
  have hn1 : (preparedWordLeftPorts i).val ≠ 18 := by
    change i.val ≠ 18; intro h; exact h1 (Fin.ext h)
  have hn2 : (preparedWordLeftPorts i).val ≠ 19 := by
    change i.val ≠ 19; intro h; exact h2 (Fin.ext h)
  rewrite [outside_right _ _ _ i.isLt hn0 hn1 hn2]
  exact framed_at preparedWordLeftPorts _ _ i

private theorem output_select_view (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    preparedWordSelectView (binaryPreparedWordOutput nn ns ds ps ss qs fn fs)=
      binarySelectPhaseOutput (phaseWeightCoefficients nn ns ds ps ss fn fs) := by
  unfold preparedWordSelectView binaryPreparedWordOutput
  simp only [Fin.snoc_castSucc,framed_at]
  rfl

private theorem staged (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    let fuel := binaryPreparedWordBudget nn ns ds ps ss qs fn fs
    let input := binaryPreparedWordInput nn ns ds ps ss qs fn fs
    let final := binaryPreparedWordOutput nn ns ds ps ss qs fn fs
    bitStackRun binaryPreparedWordProgram fuel input=final ∧
    binaryPreparedWordProgram final.pc=.halt ∧
    (∀ extra, bitStackRun binaryPreparedWordProgram (fuel+extra) input=final) ∧
    (∀ j, (bitStackRun binaryPreparedWordProgram j input).tapes 95=[]) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPreparedWordProgram j input) ≤ bitStackStoredBits input+j) := by
  let f := preparedWordInputFrame nn ns ds ps ss qs fn fs
  let m := binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs
  let C := phaseWeightCoefficients nn ns ds ps ss fn fs
  let xL : BitStackConfig 7457 91 := ⟨0,fun i => f (preparedWordLeftPorts i)⟩
  have hLI : xL=binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs := left_input nn ns ds ps ss qs fn fs
  have hO := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hO
  have ho := hO nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at ho
  have hQ := binary_stack_select_phase_execution
  unfold BinarySelectPhaseContract at hQ
  have hq := hQ C
  dsimp (config := {proj := false}) only at hq
  have hL : bitStackRun binaryPhaseWeightPrepareProgram m xL=binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs := by
    rw [hLI]
    with_reducible exact ho.1
  let mid := framedTapes preparedWordLeftPorts (bitStackRun binaryPhaseWeightPrepareProgram m xL).tapes f
  have hM : mid=preparedWordMiddleFrame nn ns ds ps ss qs fn fs := by
    dsimp only [mid]
    rw [hL]
    rfl
  let xR : BitStackConfig 32 7 := ⟨0,fun i => mid (preparedWordRightPorts i)⟩
  have hRI : xR=binarySelectPhaseInput C := by
    dsimp only [xR]
    rw [hM]
    exact right_input nn ns ds ps ss qs fn fs hD
  have hR : bitStackRun binarySelectPhaseProgram 14 xR=binarySelectPhaseOutput C := by
    rw [hRI]
    with_reducible exact hq.1
  have hs := sequential_execution 7457 32 91 7 95 binaryPhaseWeightPrepareProgram binarySelectPhaseProgram
    preparedWordLeftPorts preparedWordRightPorts 0 0 f m 14
    (by change binaryPhaseWeightPrepareProgram (bitStackRun binaryPhaseWeightPrepareProgram m xL).pc=.halt
        rw [hLI]
        with_reducible exact ho.2.2.2.2.2.2.2.1)
    (by change binarySelectPhaseProgram (bitStackRun binarySelectPhaseProgram 14 xR).pc=.halt
        rw [hRI]
        with_reducible exact hq.2.2.2.2.2.1)
  let final : BitStackConfig 7489 96 :=
    ⟨Fin.natAdd 7457 (bitStackRun binarySelectPhaseProgram 14 xR).pc,
      Fin.snoc (framedTapes preparedWordRightPorts (bitStackRun binarySelectPhaseProgram 14 xR).tapes mid) []⟩
  have hf : final=binaryPreparedWordOutput nn ns ds ps ss qs fn fs := by
    dsimp only [final]
    rw [hR,hM]
    rfl
  have hp : seqProgram binaryPhaseWeightPrepareProgram binarySelectPhaseProgram preparedWordLeftPorts
    preparedWordRightPorts 0=binaryPreparedWordProgram := rfl
  have hi : seqInput (q:=32) 0 f=binaryPreparedWordInput nn ns ds ps ss qs fn fs := rfl
  rw [hp,hi] at hs
  have hlast : Fin.last 95=(95 : Fin 96) := rfl
  rw [hlast] at hs
  with_reducible
    change bitStackRun binaryPreparedWordProgram (m+1+14) (binaryPreparedWordInput nn ns ds ps ss qs fn fs)=final ∧
      binaryPreparedWordProgram final.pc=.halt ∧
      (∀ extra, bitStackRun binaryPreparedWordProgram (m+1+14+extra)
        (binaryPreparedWordInput nn ns ds ps ss qs fn fs)=final) ∧
      (∀ j, (bitStackRun binaryPreparedWordProgram j (binaryPreparedWordInput nn ns ds ps ss qs fn fs)).tapes 95=[]) ∧
      (∀ j, j ≤ m+1+14 → bitStackStoredBits (bitStackRun binaryPreparedWordProgram j
        (binaryPreparedWordInput nn ns ds ps ss qs fn fs)) ≤ bitStackStoredBits
        (binaryPreparedWordInput nn ns ds ps ss qs fn fs)+j) at hs
  rw [hf] at hs
  dsimp (config := {proj := false}) only [binaryPreparedWordBudget]
  with_reducible exact hs

private theorem initial_size (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    bitStackStoredBits (binaryPreparedWordInput nn ns ds ps ss qs fn fs)=
      ns.length+ds.length+ps.length+ss.length+qs.length+phaseCoefficientFieldWidth fs+7 := by
  let input := binaryPreparedWordInput nn ns ds ps ss qs fn fs
  change bitStackStoredBits input = _
  have hpoint : ∀ i : Fin 96, (input.tapes i).length =
        (if i=0 then ns.length+1 else 0) +
        (if i=1 then ds.length else 0) +
        (if i=2 then ps.length else 0) +
        (if i=3 then ss.length else 0) +
        (if i=36 then (fs 0).length+1 else 0) +
        (if i=37 then (fs 1).length+1 else 0) +
        (if i=38 then (fs 2).length+1 else 0) +
        (if i=39 then (fs 3).length+1 else 0) +
        (if i=40 then (fs 4).length+1 else 0) +
        (if i=41 then (fs 5).length+1 else 0) +
        (if i=43 then qs.length else 0) := by
    intro i
    fin_cases i <;> simp [input,binaryPreparedWordInput,seqInput,preparedWordInputFrame,
      binaryPhaseWeightPrepareInput,phaseWeightInputFrame,binaryPhaseCoefficientInput,phaseCoefficientInputFrame,Fin.snoc]
  unfold bitStackStoredBits
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib,phaseCoefficientFieldWidth,Fin.sum_univ_succ]
  omega

private theorem old_clear (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) (i : Fin 91)
    (hi : i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨ (20 ≤ i.val ∧ i.val<36) ∨ i.val=42 ∨ 71 ≤ i.val) :
    (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes i=[] := by
  have hO := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hO
  have ho := hO nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at ho
  have h := ho.2.2.2.2.2.2.1 i hi
  rw [ho.1] at h
  exact h

private theorem output_clear (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) (i : Fin 96)
    (hi : i.val=5 ∨ i.val=8 ∨ (12 ≤ i.val ∧ i.val<17) ∨ (20 ≤ i.val ∧ i.val<36) ∨
      i.val=42 ∨ (71 ≤ i.val ∧ i.val<91) ∨ 94 ≤ i.val) :
    (binaryPreparedWordOutput nn ns ds ps ss qs fn fs).tapes i=[] := by
  by_cases hj : i.val<91
  · let j : Fin 91 := ⟨i.val,hj⟩
    have he : (preparedWordLeftPorts j).castSucc=i := Fin.ext rfl
    have hp := congrArg (fun a : BitStackConfig 7457 91 => a.tapes j)
      (output_data_view nn ns ds ps ss qs fn fs hD)
    change (binaryPreparedWordOutput nn ns ds ps ss qs fn fs).tapes (preparedWordLeftPorts j).castSucc =
      (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes j at hp
    rw [he] at hp
    exact hp.trans (old_clear nn ns ds ps ss qs fn fs hD j (by dsimp only [j]; omega))
  · have hv : i.val=94 ∨ i.val=95 := by have h := i.isLt; omega
    rcases hv with hv | hv
    · have he : i=(94 : Fin 96) := Fin.ext hv
      subst i
      exact (congrArg (fun a : BitStackConfig 32 7 => a.tapes 6)
        (output_select_view nn ns ds ps ss qs fn fs)).trans rfl
    · have he : i=(95 : Fin 96) := Fin.ext hv
      subst i
      rfl

/-- The same original raw inputs produce both numerical PREPARE and SELECT data. -/
theorem binary_prepared_word_execution : BinaryPreparedWordContract := by
  intro nn ns ds ps ss qs fn fs hD
  have hs := staged nn ns ds ps ss qs fn fs hD
  have hP := binary_stack_select_phase_execution
  unfold BinarySelectPhaseContract at hP
  have hp := hP (phaseWeightCoefficients nn ns ds ps ss fn fs)
  dsimp (config := {proj := false}) only at hp
  have ht := hp.2.2.2.2.1
  rw [hp.1] at ht
  have hO := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hO
  have ho := hO nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at ho
  have hD' := phase_weight_prepare_machine_data
  unfold PhaseWeightPrepareDataConsumer at hD'
  have hd := hD' nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hd
  rw [ho.1] at hd
  with_reducible refine ⟨hs.1,?_,?_,?_,?_,?_,?_,hs.2.2.1,hs.2.2.2.1,?_⟩
  · rw [hs.1]; exact output_data_view nn ns ds ps ss qs fn fs hD
  · rw [hs.1]; exact output_select_view nn ns ds ps ss qs fn fs
  · rw [hs.1,output_select_view]; exact ht
  · rw [hs.1]
    dsimp (config := {proj := false}) only [preparedWordReadCS]
    rw [output_data_view nn ns ds ps ss qs fn fs hD]
    intro j
    exact (hd j).2
  · rw [hs.1]; exact output_clear nn ns ds ps ss qs fn fs hD
  · rw [hs.1]; exact hs.2.1
  · intro j hj
    have h := hs.2.2.2.2 j hj
    rw [initial_size] at h
    exact h.trans (Nat.add_le_add_left hj _)

/-- Only one paid transfer and the complete 14-step SELECT producer are added. -/
theorem prepared_word_machine_source_cost : PreparedWordSourceCostConsumer := by
  intro nn ns ds ps ss qs fn fs h hD hscale hp
  have hS := phase_weight_prepare_machine_source_cost
  unfold PhaseWeightPrepareSourceCostConsumer at hS
  have hs := hS nn ns ds ps ss qs fn fs h hD hscale hp
  have hB := binary_prepared_word_execution
  unfold BinaryPreparedWordContract at hB
  have hb := hB nn ns ds ps ss qs fn fs hD
  have hO := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hO
  have ho := hO nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hs hb ho ⊢
  refine ⟨?_,?_⟩
  · change binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs+1+14 ≤ _
    have h := hs.2.1
    omega
  · rw [hb.2.1]
    have he := hs.2.2
    rw [ho.1] at he
    exact he

private theorem word_data_match (run : BitStackConfig 7489 96) (c h d : ℚ) (k : ℕ)
    (hP : ∀ j : Fin 2, rationalThreeLabelRotationData j (preparedWordReadCS run j).1
      (preparedWordReadCS run j).2 = rationalThreeLabelGateData (rationalRescaledWeights c h d) k j)
    (hS : selectPhaseTableData (preparedWordSelectView run)=rationalSelectPhaseTable c h d)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (r : ℕ) :
    preparedPhysicalAAWord n p q run i₀ r=localPhysicalAAWord n p q c h d k i₀ r := by
  have hPrepare : preparedWordPrepare n run=localPhysicalPrepareWord n c h d k := by
    unfold preparedWordPrepare localPhysicalPrepareWord
    rw [hP 1,hP 0]
  have hPhase : preparedWordPhaseMatrix n run=localSelectMatrix (LocalSelectCode.phase c h d) := by
    unfold preparedWordPhaseMatrix
    rw [hS]
    rfl
  have hSelect : preparedWordSelect n p q run=localPhysicalSelectWord n p q c h d := by
    simp only [preparedWordSelect,localPhysicalSelectWord,localPauliSelectCodes,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.map_append,List.map_cons,hPhase]
  have hLCU : preparedWordLCU n p q run=localPhysicalLCUWord n p q c h d k := by
    unfold preparedWordLCU localPhysicalLCUWord
    rw [hPrepare,hSelect]
  unfold preparedPhysicalAAWord localPhysicalAAWord
  rw [hLCU]

/-- Literal finite word and its full counters/action read these actually produced data. -/
theorem prepared_word_machine_word : PreparedWordConsumer := by
  intro nn ns ds ps ss qs fn fs hD
  have hB := binary_prepared_word_execution
  unfold BinaryPreparedWordContract at hB
  have hb := hB nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hb ⊢
  generalize hx : bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
    (binaryPreparedWordInput nn ns ds ps ss qs fn fs)=actual at hb ⊢
  intro n p q i₀ r
  have he := word_data_match actual _ _ _ (binaryLSBValue qs) hb.2.2.2.2.1 hb.2.2.2.1 n p q i₀ r
  have hc := localPhysicalAAWord_counts n p q
    (phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ)
    (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ)
    (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ) (binaryLSBValue qs) i₀ r
  with_reducible refine ⟨he,?_,?_,?_⟩
  · rw [he]; exact hc.1
  · rw [he]; exact hc.2
  · intro O ψ; rw [he]

private theorem tape_decode (N : ℤ) : binarySignedTapeValue (decide (N<0)::N.natAbs.bits)=N := by
  change binarySignedValue (decide (N<0)) N.natAbs.bits=N
  by_cases hn : N<0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

private theorem old_read_table (nn : Bool) (ns ds ps ss qs : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0<binaryLSBValue ds) :
    phaseCoefficientReadTable (phaseWeightPhaseView (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs)) =
      ((phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ)) := by
  change ((binarySignedTapeValue ((binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 17) : ℚ),
    (binarySignedTapeValue ((binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 18) : ℚ),
    (binarySignedTapeValue ((binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 19) : ℚ)) = _
  have h0 : (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 17 =
      decide (phaseWeightCoefficients nn ns ds ps ss fn fs 0<0)::
        (phaseWeightCoefficients nn ns ds ps ss fn fs 0).natAbs.bits := old_source nn ns ds ps ss qs fn fs hD 0
  have h1 : (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 18 =
      decide (phaseWeightCoefficients nn ns ds ps ss fn fs 1<0)::
        (phaseWeightCoefficients nn ns ds ps ss fn fs 1).natAbs.bits := old_source nn ns ds ps ss qs fn fs hD 1
  have h2 : (binaryPhaseWeightPrepareOutput nn ns ds ps ss qs fn fs).tapes 19 =
      decide (phaseWeightCoefficients nn ns ds ps ss fn fs 2<0)::
        (phaseWeightCoefficients nn ns ds ps ss fn fs 2).natAbs.bits := old_source nn ns ds ps ss qs fn fs hD 2
  rw [h0,h1,h2,tape_decode,tape_decode,tape_decode]

/-- The original unscaled generated coefficients use this same finite word. -/
theorem raw_lchs_prepared_word : RawLchsPreparedWordConsumer := by
  intro A Ω T E Z ha haω
  dsimp (config := {proj := false}) only
  generalize hr : (computedRawSchedule A Ω T E Z).value=schedule
  let v := rawScheduleCoefficientFields A Ω schedule
  let nn := decide (schedule.phaseArgument.num<0)
  let ns := schedule.phaseArgument.num.natAbs.bits
  let ds := schedule.phaseArgument.den.natAbs.bits
  let ps := schedule.phasePrecision.bits
  let ss := schedule.phaseScale.bits
  let qs := schedule.prepareBits.bits
  let fn := fun i => decide (v i<0)
  let fs := fun i => (v i).natAbs.bits
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp (config := {proj := false}) only at hsem
  rw [hr] at hsem
  have hd : 0<schedule.phaseArgument.den :=
    hsem.1 schedule.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hD : 0<binaryLSBValue ds := by
    dsimp only [ds]
    rw [binary_lsb_value_bits]
    exact Int.natAbs_pos.mpr hd.ne'
  have hO := binary_phase_weight_prepare_execution
  unfold BinaryPhaseWeightPrepareContract at hO
  have ho := hO nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at ho
  have ht : phaseCoefficientReadTable (phaseWeightPhaseView
      (bitStackRun binaryPhaseWeightPrepareProgram (binaryPhaseWeightPrepareBudget nn ns ds ps ss qs fn fs)
        (binaryPhaseWeightPrepareInput nn ns ds ps ss qs fn fs))) =
      ((phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ)) := by
    rw [ho.1]
    exact old_read_table nn ns ds ps ss qs fn fs hD
  have hG := raw_lchs_phase_weight_prepare_data
  unfold RawLchsPhaseWeightPrepareConsumer at hG
  have hg := hG A Ω T E Z ha haω
  dsimp (config := {proj := false}) only at hg
  rw [hr] at hg
  have hscale : ((phaseWeightCoefficients nn ns ds ps ss fn fs 0 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 1 : ℚ),
       (phaseWeightCoefficients nn ns ds ps ss fn fs 2 : ℚ)) =
      (phaseCoefficientCommonScale schedule.phasePrecision v*
         (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1,
       phaseCoefficientCommonScale schedule.phasePrecision v*
         (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1,
       phaseCoefficientCommonScale schedule.phasePrecision v*
         (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2) := by
    exact ht.symm.trans hg.2.2.1
  have hW := prepared_word_machine_word
  unfold PreparedWordConsumer at hW
  have hw := hW nn ns ds ps ss qs fn fs hD
  dsimp (config := {proj := false}) only at hw
  generalize hx : bitStackRun binaryPreparedWordProgram (binaryPreparedWordBudget nn ns ds ps ss qs fn fs)
    (binaryPreparedWordInput nn ns ds ps ss qs fn fs)=actual at hw ⊢
  intro n p q i₀ r
  have he := (hw n p q i₀ r).1
  have hq : binaryLSBValue qs=schedule.prepareBits := by exact binary_lsb_value_bits _
  rw [hq] at he
  have hc := congrArg (fun c : ℚ × ℚ × ℚ => localPhysicalAAWord n p q c.1 c.2.1 c.2.2
    schedule.prepareBits i₀ r) hscale
  have hp := local_physical_word_positive_scale n p q
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1
    (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2
    (phaseCoefficientCommonScale schedule.phasePrecision v) schedule.prepareBits i₀ r hg.2.1
  have hword := he.trans (hc.trans hp.1)
  with_reducible refine ⟨hword,congrArg adjointQueryCount hword,congrArg adjointGateCount hword,?_⟩
  intro O ψ; rw [hword]

/-- G96: paid SELECT codes and complete actual-data finite-word consumers. -/
theorem binary_stack_prepared_word_execution : PreparedWordPackage :=
  ⟨binary_stack_select_phase_execution,binary_prepared_word_execution,
    prepared_word_machine_source_cost,prepared_word_machine_word,raw_lchs_prepared_word⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
