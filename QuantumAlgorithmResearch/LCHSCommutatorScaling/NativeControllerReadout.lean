import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Actual two-label readout of the fixed controller. Both physical measurements
are executed on every path, including zero-operator paths. The common endpoint
is the LIVE readoutDone label, before its note and before any retry decision.
The address write and both finite-local writes are paid classical transitions.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Readout
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) :=
  HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n

def finalStore (S : Store) : Store := Function.update S (.operand 0) [true]

def firstLocal (v : Local) (b : Bool) : Local := putFirst (putIO v (some b)) b

def finalLocal (v : Local) (z : FineLabel.Outcome) : Local :=
  putSecond (putIO (firstLocal v z.1) (some z.2)) z.2

def firstReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (b : Bool) : Receipt n :=
  ⟨samplerConfig .label1 (firstLocal v b) (finalStore S)
      (conjBranch (HybridController.measuredProjector n [] b) X),
    {classical := 5,measurements := 1},[.measure [] b,.classical]⟩

def secondReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (b : Bool) : Receipt n :=
  ⟨samplerConfig .readoutDone (putSecond (putIO v (some b)) b) S
      (conjBranch (HybridController.measuredProjector n [true] b) X),
    {classical := 2,measurements := 1},[.measure [true] b,.classical]⟩

def receipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) : Receipt n :=
  ⟨samplerConfig .readoutDone (finalLocal v z) (finalStore S)
      ((FineLabel.instrument n).branch z X),
    {classical := 7,measurements := 2},
    [.measure [] z.1,.classical,.measure [true] z.2,.classical]⟩

/-- The first result really pushes the canonical address one. Its price is
1 + stackClock(push ... goto) = 4 on the empty address port. -/
theorem first_result_run (v : Local) (S : Store) (b : Bool)
    (ha : S (.operand 0) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 1 (sourceConfig (.label0Result b) v S) =
      some (sourceConfig .label1 (putFirst v b) (finalStore S)) := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
    finalStore,ha]

theorem first_result_clock (v : Local) (S : Store) (b : Bool)
    (ha : S (.operand 0) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 1 (sourceConfig (.label0Result b) v S) = 4 := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,ha]

theorem second_result_run (v : Local) (S : Store) (b : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 1 (sourceConfig (.label1Result b) v S) =
      some (sourceConfig .readoutDone (putSecond v b) S) := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux]

theorem second_result_clock (v : Local) (S : Store) (b : Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 1 (sourceConfig (.label1Result b) v S) = 1 := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem first_result {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (b : Bool) (ha : S (.operand 0) = []) :
    HybridController.run lowered B 1 (samplerConfig (.label0Result b) v S X) =
      [HybridController.classicalReceipt
        (lowerSourceConfig .label1 (putFirst v b) (finalStore S)) X 1 4] := by
  simpa only [first_result_clock v S b ha] using
    sampler_classical_exact B 1 (.label0Result b) .label1 v (putFirst v b)
      S (finalStore S) X (first_result_run v S b ha)

theorem second_result {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) (b : Bool) :
    HybridController.run lowered B 1 (samplerConfig (.label1Result b) v S X) =
      [HybridController.classicalReceipt
        (lowerSourceConfig .readoutDone (putSecond v b) S) X 1 1] := by
  simpa only [second_result_clock v S b] using
    sampler_classical_exact B 1 (.label1Result b) .readoutDone v (putSecond v b)
      S S X (second_result_run v S b)

theorem first_stage {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0) = []) :
    HybridController.run lowered B 2 (samplerConfig .label0 v S X) =
      [false,true].map (firstReceipt v S X) := by
  rw [show (2 : ℕ) = 1+1 from rfl,HybridController.run_add,controller_run_one,
    controller_measure_step B .label0 (.label0Result false) (.label0Result true) v S X rfl]
  simp only [List.flatMap_map]
  have he : ∀ b : Bool,
      (HybridController.run lowered B 1
        (controllerMeasureReceipt (.label0Result false) (.label0Result true) v S X b).last).map
          (HybridController.Frontier.appendReceipt
            (controllerMeasureReceipt (.label0Result false) (.label0Result true) v S X b)) =
        [firstReceipt v S X b] := by
    intro b
    have hlabel : (if b then Label.label0Result true else .label0Result false) =
        .label0Result b := by cases b <;> rfl
    simp only [controllerMeasureReceipt,hlabel]
    rw [first_result B (putIO v (some b)) S
      (conjBranch (HybridController.measuredProjector n (S (.operand 0)) b) X) b ha]
    simp [HybridController.Frontier.appendReceipt,HybridController.classicalReceipt,
      HybridController.Charge.add,firstReceipt,firstLocal,samplerConfig,lowerSourceConfig,ha]
  change [false,true].flatMap (fun b =>
    (HybridController.run lowered B 1
      (controllerMeasureReceipt (.label0Result false) (.label0Result true) v S X b).last).map
        (HybridController.Frontier.appendReceipt
          (controllerMeasureReceipt (.label0Result false) (.label0Result true) v S X b))) = _
  simp only [he]
  rfl

theorem second_stage {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0) = [true]) :
    HybridController.run lowered B 2 (samplerConfig .label1 v S X) =
      [false,true].map (secondReceipt v S X) := by
  rw [show (2 : ℕ) = 1+1 from rfl,HybridController.run_add,controller_run_one,
    controller_measure_step B .label1 (.label1Result false) (.label1Result true) v S X rfl]
  simp only [List.flatMap_map]
  have he : ∀ b : Bool,
      (HybridController.run lowered B 1
        (controllerMeasureReceipt (.label1Result false) (.label1Result true) v S X b).last).map
          (HybridController.Frontier.appendReceipt
            (controllerMeasureReceipt (.label1Result false) (.label1Result true) v S X b)) =
        [secondReceipt v S X b] := by
    intro b
    have hlabel : (if b then Label.label1Result true else .label1Result false) =
        .label1Result b := by cases b <;> rfl
    simp only [controllerMeasureReceipt,hlabel]
    rw [second_result B (putIO v (some b)) S
      (conjBranch (HybridController.measuredProjector n (S (.operand 0)) b) X) b]
    simp [HybridController.Frontier.appendReceipt,HybridController.classicalReceipt,
      HybridController.Charge.add,secondReceipt,samplerConfig,lowerSourceConfig,ha]
  change [false,true].flatMap (fun b =>
    (HybridController.run lowered B 1
      (controllerMeasureReceipt (.label1Result false) (.label1Result true) v S X b).last).map
        (HybridController.Frontier.appendReceipt
          (controllerMeasureReceipt (.label1Result false) (.label1Result true) v S X b))) = _
  simp only [he]
  rfl

/-- The native address interpretation is the same actual wire as G108. No
clean-work premise or data-qubit nonemptiness is required. -/
theorem label_projector (n : ℕ) (j : Fin 2) (b : Bool) :
    HybridController.measuredProjector n j.val.bits b =
      Projector (Finset.univ.filter fun x : FineLabel.Basis n =>
        FineLabel.readout n j x = boolEquivFin2 b) := by
  have hj : j.val < localPhysicalQubits n := by
    have hlt := j.isLt
    unfold localPhysicalQubits
    omega
  rw [reset_projector n j.val hj b]
  have hwire : (⟨j.val,hj⟩ : Fin (localPhysicalQubits n)) = FineLabel.labelWire n j :=
    Fin.ext rfl
  rw [hwire]
  rfl

theorem quantum (n : ℕ) (X : Operator (HybridController.Dimension n))
    (z : FineLabel.Outcome) :
    conjBranch (HybridController.measuredProjector n [true] z.2)
      (conjBranch (HybridController.measuredProjector n [] z.1) X) =
      (FineLabel.instrument n).branch z X := by
  have hzero := label_projector n (0 : Fin 2) z.1
  have hone := label_projector n (1 : Fin 2) z.2
  change HybridController.measuredProjector n [] z.1 = _ at hzero
  change HybridController.measuredProjector n [true] z.2 = _ at hone
  rw [hzero,hone,FineLabel.branch_eq]
  have hp : Projector (Finset.univ.filter (fun x : FineLabel.Basis n =>
      FineLabel.readout n 1 x = boolEquivFin2 z.2)) *
      Projector (Finset.univ.filter (fun x : FineLabel.Basis n =>
        FineLabel.readout n 0 x = boolEquivFin2 z.1)) = FineLabel.labelProjector n z := by
    unfold FineLabel.labelProjector Projector
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hzero : FineLabel.readout n 0 x = boolEquivFin2 z.1 <;>
      by_cases hone : FineLabel.readout n 1 x = boolEquivFin2 z.2 <;>
      simp [FineLabel.labelSet,hzero,hone]
  have he := congrArg (fun f : Operator (HybridController.Dimension n) →ₗ[ℂ]
    Operator (HybridController.Dimension n) => f X) (conjBranch_comp
      (Projector (Finset.univ.filter (fun x : FineLabel.Basis n =>
        FineLabel.readout n 1 x = boolEquivFin2 z.2)))
      (Projector (Finset.univ.filter (fun x : FineLabel.Basis n =>
        FineLabel.readout n 0 x = boolEquivFin2 z.1))))
  simpa only [LinearMap.comp_apply,hp] using he

/-- Exact ordered four-leaf execution. Each leaf includes the paid result
writes and both physical projections, even when its operator is zero. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0) = []) :
    HybridController.run lowered B 4 (samplerConfig .label0 v S X) =
      [false,true].flatMap (fun bzero =>
        [false,true].map (fun bone => receipt v S X (bzero,bone))) := by
  rw [show (4 : ℕ) = 2+2 from rfl,HybridController.run_add,first_stage B v S X ha]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro bzero _
  change (HybridController.run lowered B 2
    (samplerConfig .label1 (firstLocal v bzero) (finalStore S)
      (conjBranch (HybridController.measuredProjector n [] bzero) X))).map
        (HybridController.Frontier.appendReceipt (firstReceipt v S X bzero)) = _
  rw [second_stage B (firstLocal v bzero) (finalStore S)
    (conjBranch (HybridController.measuredProjector n [] bzero) X)
    (by simp [finalStore]),List.map_map]
  congr 1
  funext bone
  simp only [Function.comp_def,HybridController.Frontier.appendReceipt,
    firstReceipt,secondReceipt,receipt,HybridController.Charge.add,finalLocal]
  rw [quantum n X (bzero,bone)]
  rfl

/-- A real continuation, not padding at readoutDone. Four is the actual common
duration of these four transitions, so the same residual fuel is justified. -/
theorem continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0) = []) (fuel : ℕ) (hf : 4 ≤ fuel) :
    HybridController.run lowered B fuel (samplerConfig .label0 v S X) =
      [false,true].flatMap (fun bzero => [false,true].flatMap (fun bone =>
        (HybridController.run lowered B (fuel-4) (receipt v S X (bzero,bone)).last).map
          (HybridController.Frontier.appendReceipt (receipt v S X (bzero,bone))))) := by
  conv_lhs => rw [show fuel = 4+(fuel-4) by omega]
  rw [HybridController.run_add,execution B v S X ha]
  simp only [List.flatMap_assoc,List.flatMap_map]
  rfl

theorem receipt_fields {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (z : FineLabel.Outcome) :
    (receipt v S X z).last.quantum = (FineLabel.instrument n).branch z X ∧
    (receipt v S X z).last.stop = .running ∧
    (receipt v S X z).charge.classical = 7 ∧
    (receipt v S X z).charge.public = ⟨0,0,0,0,2⟩ ∧
    HybridController.measurementEvents (receipt v S X z).events = [([],z.1),([true],z.2)] ∧
    (finalLocal v z).native.builder.first = z.1 ∧
    (finalLocal v z).native.builder.second = z.2 := by
  simp [receipt,HybridController.Charge.public,HybridController.measurementEvents,
    finalLocal,firstLocal,putFirst,putSecond,putIO,samplerConfig]

theorem protected_store (S : Store) (b : Bank) (hb : b ≠ .operand 0) :
    finalStore S b = S b := by
  simp only [finalStore,Function.update_of_ne hb]

theorem final_address (S : Store) : finalStore S (.operand 0) = [true] := by
  simp only [finalStore,Function.update_self]

/-- The G108 leaf is selected once, independently of every incoming operator
and classical frame. Its two outcomes and zero gate/query metadata belong to
the same leaf as the CP map of the actual four-transition controller segment. -/
theorem observed_semantics (n : ℕ) :
    ∃ e : FineLabel.Outcome ≃ FineLabel.Leaf n,
    ∀ (v : Local) (S : Store) (z : FineLabel.Outcome)
      (X : Operator (HybridController.Dimension n)),
    let leaf := observedLeaf 1 (FineLabel.program n) (e z)
    (receipt v S X z).last.quantum = conjBranch leaf.operator X ∧
    (receipt v S X z).charge.public = ⟨0,0,0,leaf.gates,leaf.measurements⟩ ∧
    ((HybridController.measurementEvents (receipt v S X z).events).map
      (fun ab => (2,(boolEquivFin2 ab.2).val))) = leaf.outcomes ∧
    leaf.accepted = FineLabel.accept z ∧ leaf.queries = 0 ∧
    (receipt v S X z).charge.classical = 7 := by
  let e : FineLabel.Outcome ≃ FineLabel.Leaf n :=
    (Equiv.ofBijective (FineLabel.outcome n) (FineLabel.outcome_bijective n)).symm
  have houtcome (z : FineLabel.Outcome) : FineLabel.outcome n (e z) = z := by
    exact (Equiv.ofBijective (FineLabel.outcome n)
      (FineLabel.outcome_bijective n)).apply_symm_apply z
  refine ⟨e,?_⟩
  intro v S z X
  obtain ⟨hop,haccept,hquery,hgate,hmeasure,hhistory⟩ := FineLabel.leaf_spec n 1 (e z)
  rw [houtcome z] at hop haccept hhistory
  obtain ⟨hQ,_hstop,hprice,hpublic,hevents,_hfirst,_hsecond⟩ := receipt_fields v S X z
  dsimp only
  refine ⟨?_,?_,?_,haccept,hquery,hprice⟩
  · rw [hQ,FineLabel.branch_eq,hop]
  · rw [hpublic,hgate,hmeasure]
  · rw [hevents,hhistory]
    rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Readout
