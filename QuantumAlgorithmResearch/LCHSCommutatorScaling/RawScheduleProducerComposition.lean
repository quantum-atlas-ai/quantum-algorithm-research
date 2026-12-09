import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerInitialValues
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerState
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGAuxiliary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePayloadProperties
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerPlan
set_option backward.isDefEq.respectTransparency false
/-! The exact persistent state between the frozen producer's macro segments. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

structure ProducerStage (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (n stage : ℕ) : Prop where
  dag : DAGInvariant f (schedulePayloads A Ω T E Z) n
  aux : HasAux f (schedulePayloads A Ω T E Z) stage
  base : BaseEqual f (initFrame A Ω T E Z)

theorem initial_producer_stage (A Ω T E Z : BinaryRationalInput) :
    ProducerStage A Ω T E Z (initFrame A Ω T E Z) 10 0 := by
  refine ⟨init_dag_invariant A Ω T E Z,?_,base_equal_refl _⟩
  intro i
  rw [init_aux_empty A Ω T E Z (auxRegister i)
    (by rw [aux_register_val]; omega)
    (by rw [aux_register_val]; have hi := i.isLt; omega)]
  fin_cases i <;> rfl

theorem stage_fraction_segment (A Ω T E Z : BinaryRationalInput)
    (f : TapeFrame) (start count stage : ℕ) (hend : start+count≤53)
    (hord : ∀ n∈List.range' start count, OrdinaryNode n)
    (hf : ProducerStage A Ω T E Z f start stage) :
    ∃ g m, m≤ordinarySegmentBudget (schedulePayloads A Ω T E Z) start count ∧
      ExecutionChain (ordinarySegmentCommands start count) f g m ∧
      ProducerStage A Ω T E Z g (start+count) stage := by
  obtain ⟨g,m,hm,hc,hg,hframe⟩ := ordinary_segment_executes A Ω T E Z
    start count f hend hord hf.dag
  exact ⟨g,m,hm,hc,⟨hg,has_aux_of_outside_frame _ _ _ _ hframe hf.aux,
    base_equal_of_outside_frame _ _ _ hframe hf.base⟩⟩

theorem stage_precision (A Ω T E Z : BinaryRationalInput)
    (f : TapeFrame) (n : ℕ) (j : Fin 6)
    (hf : ProducerStage A Ω T E Z f n (precisionStage j))
    (hi : (precisionFraction j).val<n) :
    let s := schedulePayloads A Ω T E Z
    let dst := auxRegister (precisionAuxPort j)
    let g := Function.update f dst (s.precisions j).bits
    Within (precision (fraction (precisionFraction j)) dst) f g
      (precisionMacroBound (s.fractions (precisionFraction j)).num
        (s.fractions (precisionFraction j)).den.toNat) ∧
      ProducerStage A Ω T E Z g n (precisionStage j+1) := by
  let s := schedulePayloads A Ω T E Z
  let dst := auxRegister (precisionAuxPort j)
  have hv := schedule_payloads_valid A Ω T E Z (precisionFraction j)
  have hd : dst.val=138+j.val := aux_register_val (precisionAuxPort j)
  have hj := j.isLt
  have hz : dst≠reg 151 := by
    intro he
    have hh : dst.val=151 := congrArg Fin.val he
    omega
  have hempty : f dst=[] := by
    have h := hf.aux (precisionAuxPort j)
    have he : auxTape s (precisionStage j) (precisionAuxPort j)=[] := by
      fin_cases j <;> rfl
    exact h.trans he
  have heq : (rawSchedulePrecision (s.fractions (precisionFraction j))).value=
      s.precisions j :=
    (precision_value_raw _ hv).symm.trans (schedule_payloads_precision_value A Ω T E Z j)
  obtain ⟨he,hg⟩ := precision_dag_step f s n hf.dag (precisionFraction j) hi
    dst (s.precisions j) (by omega) (by omega) hz hv hempty heq
  exact ⟨he,⟨hg,has_aux_precision_update f s j hf.aux,
    base_equal_aux_update _ _ _ _ hf.base⟩⟩

theorem stage_bracket (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 33 1) :
    let s := schedulePayloads A Ω T E Z
    let q := s.fractions 28
    let g := bracketOutputFrame f q.num.toNat q.den.toNat (s.precisions 0)
    Within bracket f g (bracketMacroBound q.num.toNat q.den.toNat (s.precisions 0)) ∧
      ProducerStage A Ω T E Z g 33 2 := by
  let s := schedulePayloads A Ω T E Z
  let q := s.fractions 28
  have hq := dag_stores f s 33 hf.dag 28 (by decide)
  have hn : (q.num.toNat : ℤ)=q.num :=
    Int.toNat_of_nonneg (schedule_payloads_ratio_nonneg A Ω T E Z ha haw)
  have hd : (q.den.toNat : ℤ)=q.den :=
    Int.toNat_of_nonneg (schedule_payloads_valid A Ω T E Z 28).le
  have he := bracket_executes f q.num.toNat q.den.toNat (s.precisions 0)
    (clean_data_work f hf.dag.clean)
    (by rw [hn]; exact hq.1) (by rw [hd]; exact hq.2)
    (hf.aux 0) (hf.aux 6) (hf.aux 7) (hf.aux 8)
  exact ⟨he,⟨bracket_output_dag _ _ _ _ _ _ hf.dag,
    has_aux_bracket_output f s _ _ hf.aux
      (schedule_payloads_bracket_record A Ω T E Z ha haw).symm,
    base_equal_bracket_output _ _ _ _ _ hf.base⟩⟩

theorem stage_promote (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (n stage : ℕ) (hn : n<53) (low : Bool) (hstage : 2 ≤ stage)
    (hnode : n=if low then 45 else 33)
    (hf : ProducerStage A Ω T E Z f n stage) :
    let s := schedulePayloads A Ω T E Z
    let N := (if low then s.bracket.low else s.bracket.high).toNat
    let D := s.bracket.scale.toNat
    let g := writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)
    Within (promoteBracket low ⟨n,hn⟩) f g (promotionCost N D) ∧
      ProducerStage A Ω T E Z g (n+1) stage := by
  let s := schedulePayloads A Ω T E Z
  let N := (if low then s.bracket.low else s.bracket.high).toNat
  let D := s.bracket.scale.toNat
  have hb := schedule_payloads_bracket_nonneg A Ω T E Z
  have hnum : f (if low then reg 144 else reg 145)=N.bits := by
    cases low
    · have h := hf.aux 7
      change f (reg 145)=(if 2 ≤ stage then s.bracket.high.toNat.bits else []) at h
      simpa only [if_pos hstage,N,Bool.false_eq_true,ite_false] using h
    · have h := hf.aux 6
      change f (reg 144)=(if 2 ≤ stage then s.bracket.low.toNat.bits else []) at h
      simpa only [if_pos hstage,N,ite_true] using h
  have hden : f (reg 146)=D.bits := by
    have h := hf.aux 8
    change f (reg 146)=(if 2 ≤ stage then bisectionScaleTape (s.precisions 0) else []) at h
    have hscale : D=2^(s.precisions 0) := by
      dsimp only [D]
      rw [(schedule_payloads_bracket_properties A Ω T E Z).1]
      norm_cast
    simpa only [if_pos hstage,hscale,bisection_scale_bits] using h
  have heq : (⟨(N : ℤ),(D : ℤ)⟩ : RawScheduleFraction)=s.fractions ⟨n,hn⟩ := by
    have hd : (D : ℤ)=s.bracket.scale := Int.toNat_of_nonneg hb.2.2.le
    cases low
    · subst n
      have hn' : (N : ℤ)=s.bracket.high := Int.toNat_of_nonneg hb.2.1
      rw [hn',hd]
      exact schedule_payloads_node_33 A Ω T E Z
    · subst n
      have hn' : (N : ℤ)=s.bracket.low := Int.toNat_of_nonneg hb.1
      rw [hn',hd]
      exact schedule_payloads_node_45 A Ω T E Z
  have he := promote_bracket_dag_step f s n hn hf.dag low N D hnum hden heq
  let g := writePair f (fraction ⟨n,hn⟩) (s.fractions ⟨n,hn⟩)
  have hoff : ∀ r,OutsideFractions r → g r=f r := write_pair_off f ⟨n,hn⟩ _
  exact ⟨he,⟨dag_write_next f s n hn hf.dag,
    has_aux_of_outside_frame _ _ _ _ hoff hf.aux,
    base_equal_of_outside_frame _ _ _ hoff hf.base⟩⟩

theorem stage_phase (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 41 4) :
    let s := schedulePayloads A Ω T E Z
    let g := phasePrecisionOutput f (s.precisions 1) (s.precisions 2)
    Within phasePrecision f g (phasePrecisionMacroBound (s.precisions 1) (s.precisions 2)) ∧
      ProducerStage A Ω T E Z g 41 5 := by
  let s := schedulePayloads A Ω T E Z
  have h₂ : f (reg 153)=signedEncoding 2 := by
    rw [hf.base (reg 153) (Or.inr (by decide))]
    exact init_constant_at A Ω T E Z 2
  have he := phase_precision_executes f (s.precisions 1) (s.precisions 2)
    (clean_data_work f hf.dag.clean) (hf.aux 1) (hf.aux 2) h₂
    (hf.aux 9) (hf.aux 10) (hf.aux 11)
    (hf.dag.clean (reg 180) (by decide)) (hf.dag.clean (reg 181) (by decide))
  exact ⟨he,⟨phase_precision_output_dag _ _ _ _ _ hf.dag,
    has_aux_phase_output _ _ hf.aux,base_equal_phase_output _ _ _ _ hf.base⟩⟩

theorem stage_retry (A Ω T E Z : BinaryRationalInput) (f : TapeFrame)
    (hf : ProducerStage A Ω T E Z f 53 8) :
    let s := schedulePayloads A Ω T E Z
    let g := retryFuelOutput f (s.precisions 5)
    Within retryFuel f g (retryFuelMacroBound (s.precisions 5)) ∧
      ProducerStage A Ω T E Z g 53 9 := by
  let s := schedulePayloads A Ω T E Z
  have h₈ : f (reg 155)=signedEncoding 8 := by
    rw [hf.base (reg 155) (Or.inr (by decide))]
    exact init_constant_at A Ω T E Z 4
  have he := retry_fuel_executes f (s.precisions 5) (clean_data_work f hf.dag.clean)
    (hf.aux 5) h₈ (hf.aux 12) (hf.dag.clean (reg 180) (by decide))
  exact ⟨he,⟨retry_fuel_output_dag _ _ _ _ hf.dag,
    has_aux_retry_output _ _ hf.aux,base_equal_retry_output _ _ _ hf.base⟩⟩


theorem chain_singleton (c : Command) (f g : TapeFrame) (n : ℕ)
    (he : Executes c f g n) : ExecutionChain [c] f g n := by
  simpa only [Nat.add_zero] using ExecutionChain.cons he (ExecutionChain.nil g)

theorem precision_dag_cost_expand (s : SchedulePayloads) :
    precisionDAGCost s =
      precisionMacroBound (s.fractions 32).num (s.fractions 32).den.toNat +
      (precisionMacroBound (s.fractions 37).num (s.fractions 37).den.toNat +
      (precisionMacroBound (s.fractions 40).num (s.fractions 40).den.toNat +
      (precisionMacroBound (s.fractions 44).num (s.fractions 44).den.toNat +
      (precisionMacroBound (s.fractions 51).num (s.fractions 51).den.toNat +
      (precisionMacroBound (s.fractions 52).num (s.fractions 52).den.toNat + 0))))) := rfl

/-- The complete original DAG, with actual precision counters and the
full bisection record, reaches all 53 exact persistent fraction payloads. -/
theorem complete_dag_execution (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) :
    let s := schedulePayloads A Ω T E Z
    ∃ f n, n≤completeDAGCost s ∧
      ExecutionChain rawScheduleCommandList (initFrame A Ω T E Z) f n ∧
      ProducerStage A Ω T E Z f 53 9 := by
  let s := schedulePayloads A Ω T E Z
  let f0 := initFrame A Ω T E Z
  have hs0 := initial_producer_stage A Ω T E Z
  obtain ⟨f1,n1,b1,c1,hs1⟩ := stage_fraction_segment A Ω T E Z
    f0 10 23 0 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs0
  let f2 := Function.update f1 (reg 138) (s.precisions 0).bits
  obtain ⟨hw2,hs2⟩ := stage_precision A Ω T E Z f1 33 0 hs1 (by decide)
  obtain ⟨n2,b2,he2⟩ := hw2
  have c2 : ExecutionChain [precision (fraction 32) (reg 138)] f1 f2 n2 :=
    chain_singleton _ _ _ _ he2
  change n2≤precisionMacroBound (s.fractions 32).num (s.fractions 32).den.toNat at b2
  let f3 := bracketOutputFrame f2 (s.fractions 28).num.toNat (s.fractions 28).den.toNat (s.precisions 0)
  obtain ⟨hw3,hs3⟩ := stage_bracket A Ω T E Z ha haw f2 hs2
  obtain ⟨n3,b3,he3⟩ := hw3
  have c3 : ExecutionChain [bracket] f2 f3 n3 :=
    chain_singleton _ _ _ _ he3
  change n3≤bracketMacroBound (s.fractions 28).num.toNat (s.fractions 28).den.toNat (s.precisions 0) at b3
  let f4 := writePair f3 (fraction 33) (s.fractions 33)
  obtain ⟨hw4,hs4⟩ := stage_promote A Ω T E Z f3 33 2 (by decide) false (by decide) rfl hs3
  obtain ⟨n4,b4,he4⟩ := hw4
  have c4 : ExecutionChain [promoteBracket false 33] f3 f4 n4 :=
    chain_singleton _ _ _ _ he4
  change n4≤promotionCost s.bracket.high.toNat s.bracket.scale.toNat at b4
  obtain ⟨f5,n5,b5,c5,hs5⟩ := stage_fraction_segment A Ω T E Z
    f4 34 4 2 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs4
  let f6 := Function.update f5 (reg 139) (s.precisions 1).bits
  obtain ⟨hw6,hs6⟩ := stage_precision A Ω T E Z f5 38 1 hs5 (by decide)
  obtain ⟨n6,b6,he6⟩ := hw6
  have c6 : ExecutionChain [precision (fraction 37) (reg 139)] f5 f6 n6 :=
    chain_singleton _ _ _ _ he6
  change n6≤precisionMacroBound (s.fractions 37).num (s.fractions 37).den.toNat at b6
  obtain ⟨f7,n7,b7,c7,hs7⟩ := stage_fraction_segment A Ω T E Z
    f6 38 3 3 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs6
  let f8 := Function.update f7 (reg 140) (s.precisions 2).bits
  obtain ⟨hw8,hs8⟩ := stage_precision A Ω T E Z f7 41 2 hs7 (by decide)
  obtain ⟨n8,b8,he8⟩ := hw8
  have c8 : ExecutionChain [precision (fraction 40) (reg 140)] f7 f8 n8 :=
    chain_singleton _ _ _ _ he8
  change n8≤precisionMacroBound (s.fractions 40).num (s.fractions 40).den.toNat at b8
  let f9 := phasePrecisionOutput f8 (s.precisions 1) (s.precisions 2)
  obtain ⟨hw9,hs9⟩ := stage_phase A Ω T E Z f8 hs8
  obtain ⟨n9,b9,he9⟩ := hw9
  have c9 : ExecutionChain [phasePrecision] f8 f9 n9 :=
    chain_singleton _ _ _ _ he9
  change n9≤phasePrecisionMacroBound (s.precisions 1) (s.precisions 2) at b9
  obtain ⟨f10,n10,b10,c10,hs10⟩ := stage_fraction_segment A Ω T E Z
    f9 41 4 5 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs9
  let f11 := Function.update f10 (reg 141) (s.precisions 3).bits
  obtain ⟨hw11,hs11⟩ := stage_precision A Ω T E Z f10 45 3 hs10 (by decide)
  obtain ⟨n11,b11,he11⟩ := hw11
  have c11 : ExecutionChain [precision (fraction 44) (reg 141)] f10 f11 n11 :=
    chain_singleton _ _ _ _ he11
  change n11≤precisionMacroBound (s.fractions 44).num (s.fractions 44).den.toNat at b11
  let f12 := writePair f11 (fraction 45) (s.fractions 45)
  obtain ⟨hw12,hs12⟩ := stage_promote A Ω T E Z f11 45 6 (by decide) true (by decide) rfl hs11
  obtain ⟨n12,b12,he12⟩ := hw12
  have c12 : ExecutionChain [promoteBracket true 45] f11 f12 n12 :=
    chain_singleton _ _ _ _ he12
  change n12≤promotionCost s.bracket.low.toNat s.bracket.scale.toNat at b12
  obtain ⟨f13,n13,b13,c13,hs13⟩ := stage_fraction_segment A Ω T E Z
    f12 46 6 6 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs12
  let f14 := Function.update f13 (reg 142) (s.precisions 4).bits
  obtain ⟨hw14,hs14⟩ := stage_precision A Ω T E Z f13 52 4 hs13 (by decide)
  obtain ⟨n14,b14,he14⟩ := hw14
  have c14 : ExecutionChain [precision (fraction 51) (reg 142)] f13 f14 n14 :=
    chain_singleton _ _ _ _ he14
  change n14≤precisionMacroBound (s.fractions 51).num (s.fractions 51).den.toNat at b14
  obtain ⟨f15,n15,b15,c15,hs15⟩ := stage_fraction_segment A Ω T E Z
    f14 52 1 7 (by decide)
    (by intro d hd; have hh := List.mem_range'.mp hd; exact ⟨by omega,by omega,by omega,by omega⟩)
    hs14
  let f16 := Function.update f15 (reg 143) (s.precisions 5).bits
  obtain ⟨hw16,hs16⟩ := stage_precision A Ω T E Z f15 53 5 hs15 (by decide)
  obtain ⟨n16,b16,he16⟩ := hw16
  have c16 : ExecutionChain [precision (fraction 52) (reg 143)] f15 f16 n16 :=
    chain_singleton _ _ _ _ he16
  change n16≤precisionMacroBound (s.fractions 52).num (s.fractions 52).den.toNat at b16
  let f17 := retryFuelOutput f16 (s.precisions 5)
  obtain ⟨hw17,hs17⟩ := stage_retry A Ω T E Z f16 hs16
  obtain ⟨n17,b17,he17⟩ := hw17
  have c17 : ExecutionChain [retryFuel] f16 f17 n17 :=
    chain_singleton _ _ _ _ he17
  change n17≤retryFuelMacroBound (s.precisions 5) at b17
  have hc := (execution_chain_append _ _ _ _ _ _ _ c1 (execution_chain_append _ _ _ _ _ _ _ c2 (execution_chain_append _ _ _ _ _ _ _ c3 (execution_chain_append _ _ _ _ _ _ _ c4 (execution_chain_append _ _ _ _ _ _ _ c5 (execution_chain_append _ _ _ _ _ _ _ c6 (execution_chain_append _ _ _ _ _ _ _ c7 (execution_chain_append _ _ _ _ _ _ _ c8 (execution_chain_append _ _ _ _ _ _ _ c9 (execution_chain_append _ _ _ _ _ _ _ c10 (execution_chain_append _ _ _ _ _ _ _ c11 (execution_chain_append _ _ _ _ _ _ _ c12 (execution_chain_append _ _ _ _ _ _ _ c13 (execution_chain_append _ _ _ _ _ _ _ c14 (execution_chain_append _ _ _ _ _ _ _ c15 (execution_chain_append _ _ _ _ _ _ _ c16 c17))))))))))))))))
  refine ⟨f17,n1+(n2+(n3+(n4+(n5+(n6+(n7+(n8+(n9+(n10+(n11+(n12+(n13+(n14+(n15+(n16+(n17)))))))))))))))),?_,?_,hs17⟩
  · change _≤completeDAGCost s
    change n1≤ordinarySegmentBudget s 10 23 at b1
    change n5≤ordinarySegmentBudget s 34 4 at b5
    change n7≤ordinarySegmentBudget s 38 3 at b7
    change n10≤ordinarySegmentBudget s 41 4 at b10
    change n13≤ordinarySegmentBudget s 46 6 at b13
    change n15≤ordinarySegmentBudget s 52 1 at b15
    dsimp only [completeDAGCost,ordinaryDAGCost,auxiliaryDAGCost]
    rw [precision_dag_cost_expand]
    omega
  · simpa only [rawScheduleCommandList,List.singleton_append,List.append_assoc,
      List.cons_append,List.nil_append,f0] using hc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
