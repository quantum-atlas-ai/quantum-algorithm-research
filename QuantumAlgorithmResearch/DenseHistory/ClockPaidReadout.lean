import QuantumAlgorithmResearch.DenseHistory.ClockNativeDiscrete
import QuantumAlgorithmResearch.DenseHistory.PaidKnownReadout
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.WalkSearch.Spectral.SzegedySpectral
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Paid physical Hadamard readout of the actual clock coefficient word.
P contains exactly one H on each of the q raw low clock wires. Its input
is the entire old zero register, so all q1 arithmetic/output/comparison/
dummy auxiliaries are actually initialized to zero. P's prepared-state
identity with the real q1 frame is derived from the actual finite H list.
Uniform and the 2^q-term average are mathematical specifications only:
neither is an input to a producer or enumerated by its constructor.

C is the actual discrete clock word. Its structural absence of rotate
tags forces the paid whole-word controller error to zero, even with
controller precision parameter zero. The full actual wire-zero readout
therefore gives exactly the average of the CLIPPED threshold weights.
The final -I of the b=0 comparison is retained. The unclipped comparison
charges the existing 2/2^b endpoint/floor error; no signal/evolution,
arbitrary density-state preparation, extra spectator extension, or AE
completion is asserted. All controls and phases remain paid.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ClockPaidReadout

open Matrix Qatlib
open TaylorFiniteInstructions TaylorInstructionEmbedding FiniteKnownControlWord
open QuantumAlgorithmResearch.RitzQuantumAccess
open FilteredEvolution.Clock
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Finite addresses of the original raw-clock bits; all remaining wires are auxiliary. -/
def rawEmbedding {q b : ℕ} (p : BooleanDAGWord q b) : Fin q ↪ Fin (q1ComputedMeanWires p) where
  toFun i := ⟨i.val,by have := i.isLt; dsimp only [q1ComputedMeanWires]; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun w : Fin (q1ComputedMeanWires p) => w.val) h

def rawHadamards (q : ℕ) : List (Instruction q) := (List.finRange q).map Instruction.h

/-- The paid preparation word reads only the finite raw-wire width and embedding. -/
def prepare {q b : ℕ} (p : BooleanDAGWord q b) : List (Instruction (q1ComputedMeanWires p)) :=
  renameWord (rawEmbedding p) (rawHadamards q)

private theorem hadamard_interpret (q : ℕ) :
    (rawHadamards q).map interpret=(List.finRange q).map (fun i => Sum.inl (i,Hadamard)) := by
  simp only [rawHadamards,List.map_map,Function.comp_def,interpret]

private theorem rawHadamards_legal (q : ℕ) : reflectionLegal ((rawHadamards q).map interpret) := by
  rw [hadamard_interpret]
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact hadamard_unitary

theorem prepare_legal {q b : ℕ} (p : BooleanDAGWord q b) :
    reflectionLegal ((prepare p).map interpret) :=
  renameWord_legal _ _ (rawHadamards_legal q)

theorem prepare_length {q b : ℕ} (p : BooleanDAGWord q b) : (prepare p).length=q := by
  rw [prepare,renameWord_length]
  simp [rawHadamards]

private theorem reflection_hadamards_local {n : ℕ} (ws : List (Fin n)) :
    reflectionProgramMatrix (ws.map (fun i => Sum.inl (i,Hadamard)))=
      localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  induction ws with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,reflectionProgramMatrix,localProgramMatrix_cons,ih]
    congr 1
    ext x y
    rw [reflectionGateMatrix,wireGate_apply,localGateMatrix_h]

private theorem rawHadamards_prepare (q : ℕ) :
    reflectionProgramMatrix ((rawHadamards q).map interpret)*ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr q)=Uniform (Reg q) := by
  rw [hadamard_interpret,reflection_hadamards_local]
  change ApplyGate (localProgramMatrix (localHadamard q)) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr q))=_
  rw [localProgramMatrix_localHadamard,applyGate_hadamardN_ket_zero]

/-- Every outside raw wire is genuinely a zero q1 auxiliary bit. -/
theorem raw_context_point {q b : ℕ} (p : BooleanDAGWord q b) (x : Reg q) :
    wireContextExtend (rawEmbedding p) (ZeroStr (q1ComputedMeanWires p)) x=q1ComputedMeanInput p x := by
  funext w
  by_cases hw : w.val<q
  · let i : Fin q := ⟨w.val,hw⟩
    have he : rawEmbedding p i=w := by apply Fin.ext; rfl
    rw [← he,(wire_context_extend q (q1ComputedMeanWires p) (rawEmbedding p)
      (ZeroStr (q1ComputedMeanWires p))).1]
    simp [q1ComputedMeanInput,rawEmbedding,i,hw]
  · have hout : ¬∃ i : Fin q,rawEmbedding p i=w := by
      rintro ⟨i,hi⟩
      have hv := congrArg Fin.val hi
      change i.val=w.val at hv
      exact hw (hv ▸ i.isLt)
    rw [(wire_context_extend q (q1ComputedMeanWires p) (rawEmbedding p)
      (ZeroStr (q1ComputedMeanWires p))).2.1 x w hout]
    simp [q1ComputedMeanInput,hw,ZeroStr]

private theorem input_zero {q b : ℕ} (p : BooleanDAGWord q b) :
    q1ComputedMeanInput p (ZeroStr q)=ZeroStr (q1ComputedMeanWires p) := by
  funext w
  simp [q1ComputedMeanInput,ZeroStr]

private theorem raw_context_frame {q b : ℕ} (p : BooleanDAGWord q b) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg q)) :
    wireContextEmbed (rawEmbedding p) (ZeroStr (q1ComputedMeanWires p)) ψ=
      q1ComputedMeanFrame p*ᵥψ := by
  funext y
  simp [wireContextEmbed,raw_context_point,q1ComputedMeanFrame,Matrix.mulVec,dotProduct,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,mul_comm]

/-- True paid preparation, with every arithmetic/comparison auxiliary retained. -/
theorem prepare_state {q b : ℕ} (p : BooleanDAGWord q b) :
    PaidKnownHadamard.preparedState (prepare p) (ZeroStr (q1ComputedMeanWires p))=
      q1ComputedMeanFrame p*ᵥUniform (Reg q) := by
  have h := context_program (rawEmbedding p) (ZeroStr (q1ComputedMeanWires p))
    (rawHadamards q) (rawHadamards_legal q) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr q))
  rw [wire_context_ket,raw_context_point,input_zero,run_reflectionCompile,
    run_reflectionCompile] at h
  simp only [ApplyGate] at h
  rw [rawHadamards_prepare,raw_context_frame] at h
  exact h

def coefficient {q b : ℕ} (p : BooleanDAGWord q b) : List (Instruction (q1ComputedMeanWires p)) :=
  ClockNativeDiscrete.meanInstructions p

theorem coefficient_legal {q b : ℕ} (p : BooleanDAGWord q b) :
    reflectionLegal ((coefficient p).map interpret) :=
  ClockNativeDiscrete.expandWord_legal _ (ClockNativeInstructions.meanInstructions_legal p)

theorem coefficient_matrix {q b : ℕ} (p : BooleanDAGWord q b) :
    matrix (coefficient p)=reflectionProgramMatrix (q1ComputedMeanSteps p) :=
  (ClockNativeDiscrete.expandWord_matrix (ClockNativeInstructions.meanInstructions p)).trans
    (ClockNativeInstructions.meanInstructions_matrix p)

private theorem rotationCount_zero_of_fixed {N : ℕ} (w : List (Instruction N))
    (hw : ClockNativeDiscrete.Fixed w) : FiniteKnownControlWhole.rotationCount w=0 := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    have hg := hw g (by simp)
    have ht : ClockNativeDiscrete.Fixed gs := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have hf : FiniteKnownControlWhole.rotationFlag g=0 := by
      cases g <;> simp_all [ClockNativeDiscrete.isFixed,FiniteKnownControlWhole.rotationFlag]
    rw [FiniteKnownControlWhole.rotationCount_cons,hf,ih ht,zero_add]

theorem coefficient_rotationCount {q b : ℕ} (p : BooleanDAGWord q b) :
    FiniteKnownControlWhole.rotationCount (coefficient p)=0 :=
  rotationCount_zero_of_fixed _ (ClockNativeDiscrete.mean_fixed p)

/-- Controller precision zero is sufficient because C is structurally discrete. -/
def instructions {q b : ℕ} (p : BooleanDAGWord q b) : List (Instruction (q1ComputedMeanWires p+2)) :=
  PaidKnownHadamard.instructions (prepare p) (coefficient p) 0

noncomputable def mean {q b : ℕ} (p : BooleanDAGWord q b) : ℝ :=
  PaidKnownReadout.mean (prepare p) (coefficient p) (ZeroStr (q1ComputedMeanWires p)) 0

noncomputable def pfalse {q b : ℕ} (p : BooleanDAGWord q b) : ℝ :=
  PaidKnownReadout.probability (prepare p) (coefficient p) (ZeroStr (q1ComputedMeanWires p)) 0 false

private theorem relabel_ket {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (i : I) : relabelState e (Qatlib.Foundations.PureStateMath.Ket i)=Qatlib.Foundations.PureStateMath.Ket (e i) := by
  funext j
  simp only [relabelState,Function.comp_apply,Qatlib.Foundations.PureStateMath.Ket,Equiv.symm_apply_eq]

/-- The outer false input and appended AND scratch are also physical zero bits. -/
theorem paid_input_zero (N : ℕ) :
    PaidKnownHadamard.input (ZeroStr N)=Qatlib.Foundations.PureStateMath.Ket (ZeroStr (N+2)) := by
  have hread : (FinitePauliControlPrefix.readEquiv N).symm (false,ZeroStr N)=ZeroStr (N+1) := by
    apply (FinitePauliControlPrefix.readEquiv N).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [PaidKnownHadamard.input,PaidKnownHadamard.prefixInput,tensorState_ket_ket,
    relabel_ket,cleanFrame_ket]
  congr 1
  unfold cleanPoint
  apply (regAppendEquiv (N+1) 1).injective
  rw [Equiv.apply_symm_apply,hread]
  rfl

noncomputable def physicalOutput {q b : ℕ} (p : BooleanDAGWord q b) :
    Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanWires p+2)) :=
  Run 1 (reflectionCompile ((instructions p).map interpret))
    (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (q1ComputedMeanWires p+2)))

/-- This is the actual wire-zero measurement of the actual Run from the full zero seed. -/
theorem physical_mean {q b : ℕ} (p : BooleanDAGWord q b) :
    mean p=
      Qatlib.Foundations.PureStateMath.MeasureProb (Run 1 (reflectionCompile ((instructions p).map interpret))
        (PaidKnownHadamard.input (ZeroStr (q1ComputedMeanWires p))))
        (PaidKnownReadout.outerEvent (q1ComputedMeanWires p) false) -
      Qatlib.Foundations.PureStateMath.MeasureProb (Run 1 (reflectionCompile ((instructions p).map interpret))
        (PaidKnownHadamard.input (ZeroStr (q1ComputedMeanWires p))))
        (PaidKnownReadout.outerEvent (q1ComputedMeanWires p) true) := rfl

theorem physical_mean_from_zero {q b : ℕ} (p : BooleanDAGWord q b) :
    mean p=Qatlib.Foundations.PureStateMath.MeasureProb (physicalOutput p) (PaidKnownReadout.outerEvent (q1ComputedMeanWires p) false)-
      Qatlib.Foundations.PureStateMath.MeasureProb (physicalOutput p) (PaidKnownReadout.outerEvent (q1ComputedMeanWires p) true) := by
  rw [physical_mean,paid_input_zero]
  rfl

theorem mean_eq_target {q b : ℕ} (p : BooleanDAGWord q b) :
    mean p=PaidKnownReadout.targetMean (prepare p) (coefficient p) (ZeroStr (q1ComputedMeanWires p)) := by
  have h := PaidKnownReadout.mean_error (prepare p) (coefficient p)
    (ZeroStr (q1ComputedMeanWires p)) 0 (prepare_legal p) (coefficient_legal p)
  have hz : PaidKnownReadout.controllerError (coefficient p) 0=0 := by
    simp [PaidKnownReadout.controllerError,coefficient_rotationCount]
  rw [hz,mul_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem pfalse_eq {q b : ℕ} (p : BooleanDAGWord q b) : pfalse p=(1+mean p)/2 :=
  PaidKnownReadout.pfalse_eq _ _ _ _ (prepare_legal p)

private theorem uniform_diagonal_average {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) :
    (Qatlib.Foundations.PureStateMath.Inner (Uniform I) (Matrix.diagonal (fun i => (f i : ℂ))*ᵥUniform I)).re=
      (∑ i,f i)/(Fintype.card I:ℝ) := by
  let a : ℂ := (Real.sqrt (Fintype.card I):ℂ)⁻¹
  have hs : ((Real.sqrt (Fintype.card I):ℂ))^2=(Fintype.card I:ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by positivity : (0:ℝ)≤(Fintype.card I:ℝ)))
  have ha : (starRingEnd ℂ) a*a=(Fintype.card I:ℂ)⁻¹ := by
    simp only [a,map_inv₀,Complex.conj_ofReal]
    rw [← mul_inv,← sq,hs]
  have he : Qatlib.Foundations.PureStateMath.Inner (Uniform I) (Matrix.diagonal (fun i => (f i:ℂ))*ᵥUniform I)=
      Complex.ofReal ((∑ i,f i)/(Fintype.card I:ℝ)) := by
    rw [inner_apply]
    simp_rw [Matrix.mulVec_diagonal]
    change (∑ i,(starRingEnd ℂ) a*((f i:ℂ)*a))=_
    calc
      _ = ∑ i,(f i:ℂ)*(Fintype.card I:ℂ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show (starRingEnd ℂ) a*((f i:ℂ)*a)=(f i:ℂ)*((starRingEnd ℂ) a*a) by ring,ha]
      _ = _ := by rw [← Finset.sum_mul]; push_cast; rfl
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

/-- The actual clipped mean, with the literal 2^q normalization of the uniform clock. -/
noncomputable def clippedAverage (q m d b : ℕ) (primitive : Bool) : ℝ :=
  (∑ x : Reg q,(thresholdWeight b (rationalClockWeight q m d primitive x):ℝ))/(2:ℝ)^q

noncomputable def unclippedAverage (q m d : ℕ) (primitive : Bool) : ℝ :=
  (∑ x : Reg q,(rationalClockWeight q m d primitive x:ℝ))/(2:ℝ)^q

/-- Actual raw-clock coefficient circuit and paid H preparation, no supplied state law. -/
theorem clock_mean (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    mean (clockWeightProgram q m d b primitive)=clippedAverage q m d b primitive := by
  rw [mean_eq_target]
  unfold PaidKnownReadout.targetMean
  rw [prepare_state]
  rw [inner_mulVec_left_rect,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    coefficient_matrix,clock_weight_corner q m d b hd primitive]
  have h := uniform_diagonal_average (fun x : Reg q =>
    (thresholdWeight b (rationalClockWeight q m d primitive x):ℝ))
  simpa only [clippedAverage,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,Complex.ofReal_ratCast] using h

theorem clock_pfalse (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    pfalse (clockWeightProgram q m d b primitive)=(1+clippedAverage q m d b primitive)/2 := by
  rw [pfalse_eq,clock_mean q m d b hd primitive]

def clockInstructions (q m d b : ℕ) (primitive : Bool) :
    List (Instruction (q1ComputedMeanWires (clockWeightProgram q m d b primitive)+2)) :=
  instructions (clockWeightProgram q m d b primitive)

/-- The gate word contains q preparation H tags, every paid control tag, and two H tests. -/
theorem resources {q b : ℕ} (p : BooleanDAGWord q b) :
    reflectionLegal ((instructions p).map interpret) ∧
      QueryCount (reflectionCompile ((instructions p).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions p).map interpret))≤q+31*(coefficient p).length+2 := by
  have h := PaidKnownHadamard.resources (prepare p) (coefficient p) 0 (prepare_legal p)
  simpa only [instructions,prepare_length] using h

theorem clock_resources (q m d b : ℕ) (primitive : Bool) :
    reflectionLegal ((clockInstructions q m d b primitive).map interpret) ∧
      QueryCount (reflectionCompile ((clockInstructions q m d b primitive).map interpret))=0 ∧
      GateCount (reflectionCompile ((clockInstructions q m d b primitive).map interpret))≤
        q+31*(coefficient (clockWeightProgram q m d b primitive)).length+2 :=
  resources (clockWeightProgram q m d b primitive)

theorem inverse_resources {q b : ℕ} (p : BooleanDAGWord q b) :
    reflectionLegal ((wordAdjoint (instructions p)).map interpret) ∧
      (wordAdjoint (instructions p)).length=(instructions p).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions p)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions p)).map interpret))≤
        q+31*(coefficient p).length+2 := by
  have h := PaidKnownHadamard.inverse_resources (prepare p) (coefficient p) 0 (prepare_legal p)
  simpa only [instructions,prepare_length] using h

/-- Existing endpoint clipping and floor error, averaged without a dimension factor. -/
theorem clipped_average_error (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    |clippedAverage q m d b primitive-unclippedAverage q m d primitive|≤2/(2:ℝ)^b := by
  have hx (x : Reg q) :
      |(thresholdWeight b (rationalClockWeight q m d primitive x):ℝ)-
        (rationalClockWeight q m d primitive x:ℝ)|≤2/(2:ℝ)^b := by
    have h := thresholdWeight_error b (rationalClockWeight q m d primitive x)
      (rationalClockWeight_abs q m d hd primitive x)
    rw [abs_sub_comm]
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hc
  have hs : |∑ x : Reg q,((thresholdWeight b (rationalClockWeight q m d primitive x):ℝ)-
        (rationalClockWeight q m d primitive x:ℝ))|≤(2:ℝ)^q*(2/(2:ℝ)^b) := by
    calc
      _ ≤ ∑ x : Reg q,|(thresholdWeight b (rationalClockWeight q m d primitive x):ℝ)-
        (rationalClockWeight q m d primitive x:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Reg q,2/(2:ℝ)^b := Finset.sum_le_sum (fun x _ => hx x)
      _ = _ := by simp
  have hp : (0:ℝ)<(2:ℝ)^q := by positivity
  unfold clippedAverage unclippedAverage
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hs)

theorem clock_unclipped_mean_error (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    |mean (clockWeightProgram q m d b primitive)-unclippedAverage q m d primitive|≤2/(2:ℝ)^b := by
  rw [clock_mean q m d b hd primitive]
  exact clipped_average_error q m d b hd primitive

theorem clock_unclipped_probability_error (q m d b : ℕ) (hd : Odd d) (primitive : Bool) :
    |pfalse (clockWeightProgram q m d b primitive)-(1+unclippedAverage q m d primitive)/2|≤
      1/(2:ℝ)^b := by
  rw [clock_pfalse q m d b hd primitive]
  have h := clipped_average_error q m d b hd primitive
  have he : (1+clippedAverage q m d b primitive)/2-(1+unclippedAverage q m d primitive)/2=
      (clippedAverage q m d b primitive-unclippedAverage q m d primitive)/2 := by ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ ≤ 2/(2:ℝ)^b := h
    _ = _ := by ring

/-- Width zero still executes the full-phase comparator, giving -1, not the identity. -/
theorem clock_mean_zero_bits (q m d : ℕ) (hd : Odd d) (primitive : Bool) :
    mean (clockWeightProgram q m d 0 primitive) = -1 := by
  rw [clock_mean q m d 0 hd primitive]
  unfold clippedAverage
  simp [thresholdWeight,weightThreshold]

theorem clock_pfalse_zero_bits (q m d : ℕ) (hd : Odd d) (primitive : Bool) :
    pfalse (clockWeightProgram q m d 0 primitive)=0 := by
  rw [pfalse_eq,clock_mean_zero_bits q m d hd primitive]
  norm_num

end QuantumAlgorithmResearch.DenseHistory.ClockPaidReadout
