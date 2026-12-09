import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ControlledGateListHistory
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterPower
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricSelectorData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! Independent complete-type consumers for outer control and retained-history
selection. These do not claim a prepared LCU or an end-to-end Ritz inverse. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ControlledSelect
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (gs : List (ReflectionGate a))
    (hgs : reflectionLegal gs) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile (ControlledGateList.steps e c gs))
      (wireContextEmbed e s ψ) =
    wireContextEmbed e s (if s c then Run 1 (reflectionCompile gs) ψ else ψ) :=
  ControlledGateList.action e c hc s gs hgs ψ

example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a))
    (hgs : reflectionLegal gs) (x : Reg L) :
    Run 1 (reflectionCompile (ControlledGateList.steps e c gs)) (Qatlib.Foundations.PureStateMath.Ket x)=
      if x c then wireContextEmbed e x
        (Run 1 (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket (fun i => x (e i)))) else Qatlib.Foundations.PureStateMath.Ket x :=
  ControlledGateList.raw_basis e c hc gs hgs x

/-- A finite coherent family permits entanglement with the control and spectators. -/
example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs)
    (S : Type*) [Fintype S] (s : S → Reg L) (ψ : S → Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile (ControlledGateList.steps e c gs))
      (∑ z, wireContextEmbed e (s z) (ψ z))=
    ∑ z, wireContextEmbed e (s z)
      (if s z c then Run 1 (reflectionCompile gs) (ψ z) else ψ z) :=
  ControlledGateList.action_family e c hc gs hgs S s ψ

example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionLegal (ControlledGateList.steps e c gs) ∧
      (ControlledGateList.steps e c gs).length=
        6*ControlledGateList.singleCount gs+15*ControlledGateList.cnotCount gs ∧
      (ControlledGateList.steps e c gs).length ≤ 15*gs.length ∧
      QueryCount (reflectionCompile (ControlledGateList.steps e c gs))=0 ∧
      GateCount (reflectionCompile (ControlledGateList.steps e c gs))=
        (ControlledGateList.steps e c gs).length ∧
      reflectionProgramMatrix (ControlledGateList.steps e c gs) ∈
        Matrix.unitaryGroup (Reg L) ℂ :=
  ControlledGateList.resources e c hc gs hgs

/-- Exact mixed accounting; a CNOT is not counted as a one-qubit primitive. -/
example {L : ℕ} (e : Fin 2 ↪ Fin L) (c : Fin L) (U V : Matrix Bool Bool ℂ) :
    (ControlledGateList.steps e c [.inl (0,U),.inr (0,1),.inl (1,V)]).length=27 := by
  rw [ControlledGateList.length_exact]
  rfl

example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg L)) :
    Run 1 (reflectionCompile (ControlledGateList.steps e c [])) ψ=ψ := by
  rfl

private theorem wire_neg_identity (a : ℕ) (t : Fin a) :
    wireGate a t (-1 : Matrix Bool Bool ℂ)=(-1 : Matrix (Reg a) (Reg a) ℂ) := by
  ext x y
  rw [wireGate_apply]
  by_cases hxy : x=y
  · subst y
    simp
  · by_cases hs : ∀ k : Fin a, k ≠ t → x k=y k
    · have ht : x t ≠ y t := by
        intro he
        apply hxy
        funext k
        by_cases hk : k=t
        · simpa only [hk] using he
        · exact hs k hk
      simp [Matrix.neg_apply,ht,hxy]
    · simp [hs,Matrix.neg_apply,hxy]

/-- The old global phase becomes a relative control phase. Erasing it would
fail this actual controlled-word consumer, even on dirty spectator states. -/
example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L) (t : Fin a)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile
      (ControlledGateList.steps e c [.inl (t,(-1 : Matrix Bool Bool ℂ))]))
      (wireContextEmbed e s ψ)=wireContextEmbed e s (if s c then -ψ else ψ) := by
  have hg : reflectionLegal [.inl (t,(-1 : Matrix Bool Bool ℂ))] := by
    intro g h
    have he := List.mem_singleton.mp h
    subst g
    change (-1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup Bool ℂ
    simp [Matrix.mem_unitaryGroup_iff']
  have h := ControlledGateList.action e c hc s
    [.inl (t,(-1 : Matrix Bool Bool ℂ))] hg ψ
  simpa only [reflectionCompile,List.map_cons,List.map_nil,run_gate,run_nil,
    reflectionGateMatrix,wire_neg_identity,ApplyGate,Matrix.neg_mulVec,
    Matrix.one_mulVec] using h

private theorem wire_scalar_identity (a : ℕ) (t : Fin a) (z : ℂ) :
    wireGate a t (z • (1 : Matrix Bool Bool ℂ))=
      z • (1 : Matrix (Reg a) (Reg a) ℂ) := by
  ext x y
  rw [wireGate_apply]
  by_cases hxy : x=y
  · subst y
    simp
  · by_cases hs : ∀ k : Fin a, k ≠ t → x k=y k
    · have ht : x t ≠ y t := by
        intro he
        apply hxy
        funext k
        by_cases hk : k=t
        · simpa only [hk] using he
        · exact hs k hk
      simp [Matrix.smul_apply,ht,hxy]
    · simp [hs,Matrix.smul_apply,hxy]

/-- i times identity requires the determinant/global-phase factor: dropping
that factor would erase the relative i on the control-true branch. -/
example {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L) (t : Fin a)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile
      (ControlledGateList.steps e c [.inl (t,Complex.I • (1 : Matrix Bool Bool ℂ))]))
      (wireContextEmbed e s ψ)=
        wireContextEmbed e s (if s c then Complex.I • ψ else ψ) := by
  have hg : reflectionLegal [.inl (t,Complex.I • (1 : Matrix Bool Bool ℂ))] := by
    intro g h
    have he := List.mem_singleton.mp h
    subst g
    exact smul_mem_unitaryGroup (by simp) (Submonoid.one_mem _)
  have h := ControlledGateList.action e c hc s
    [.inl (t,Complex.I • (1 : Matrix Bool Bool ℂ))] hg ψ
  simpa only [reflectionCompile,List.map_cons,List.map_nil,run_gate,run_nil,
    reflectionGateMatrix,wire_scalar_identity,ApplyGate,Matrix.smul_mulVec,
    Matrix.one_mulVec] using h

/-- The complete controlled step includes the invalid-code test and fresh flag. -/
example {W d L : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg d × Reg W)) :
    Run 1 (reflectionCompile (ControlledHistoryStep.steps p j gs e c))
      (wireContextEmbed e s (PaidFilterHistoryStep.H p d *ᵥ ψ))=
    wireContextEmbed e s (PaidFilterHistoryStep.H p d *ᵥ
      (if s c then Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs) *ᵥ ψ else ψ)) :=
  ControlledHistoryStep.action p j gs hgs e c hc s ψ

example {W d L : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (e : Fin (PaidFilterHistoryStep.width p d) ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) :
    reflectionLegal (ControlledHistoryStep.steps p j gs e c) ∧
      (ControlledHistoryStep.steps p j gs e c).length ≤
        15*(gs.length+(PaidFilterSquare.checkSteps p).length) ∧
      (ControlledHistoryStep.steps p j gs e c).length ≤ 15*(gs.length+30*p.nodes+1) ∧
      QueryCount (reflectionCompile (ControlledHistoryStep.steps p j gs e c))=0 ∧
      GateCount (reflectionCompile (ControlledHistoryStep.steps p j gs e c))=
        (ControlledHistoryStep.steps p j gs e c).length ∧
      reflectionProgramMatrix (ControlledHistoryStep.steps p j gs e c) ∈
        Matrix.unitaryGroup (Reg L) ℂ :=
  ControlledHistoryStep.resources p j gs hgs e c hc

/-- No code-preservation premise, nor an ordering/contiguity premise on flags. -/
example {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x))
    (d : ℕ) (js : List (Fin d)) (hjs : js.Nodup) :
    (PaidFilterPower.frame p d e)ᴴ *
      reflectionProgramMatrix (PaidFilterPower.wordFor p gs js) *
      PaidFilterPower.frame p d e =
    ((finiteBasisPadding e)ᴴ * reflectionProgramMatrix gs * finiteBasisPadding e)^js.length :=
  PaidFilterPower.wordFor_corner p e he gs hgs hbit d js hjs

example {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x)) :
    Matrix.conjTranspose (PaidFilterPower.frame p 3 e) *
      reflectionProgramMatrix (PaidFilterPower.wordFor p gs ([2,0] : List (Fin 3))) *
      PaidFilterPower.frame p 3 e =
    ((finiteBasisPadding e)ᴴ * reflectionProgramMatrix gs * finiteBasisPadding e)^2 := by
  exact PaidFilterPower.wordFor_corner p e he gs hgs hbit 3 [2,0] (by decide)

example {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x)) (d : ℕ) :
    Matrix.conjTranspose (PaidFilterPower.frame p d e) *
      reflectionProgramMatrix (PaidFilterPower.wordFor p gs ([] : List (Fin d))) *
      PaidFilterPower.frame p d e=(1 : Matrix I I ℂ) := by
  simpa only [List.length_nil,pow_zero] using
    PaidFilterPower.wordFor_corner p e he gs hgs hbit d [] (by simp)

example : ¬ ([0,0] : List (Fin 1)).Nodup := by simp

/-- Original coin bits are read, output bits XORed, and DAG scratch restored. -/
example (m b : ℕ) (x : Reg (m*b)) (y : Reg (m+1)) :
    Run 1 (reflectionCompile (GeometricCoinPrefix.steps m b))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (GeometricCoinPrefix.program m b).nodes (m+1) x y))=
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (GeometricCoinPrefix.program m b).nodes (m+1) x
      (fun j => y j ^^ GeometricCoinPrefix.prefix m b x j.val)) :=
  GeometricCoinPrefix.basis m b x y

/-- Coherent superpositions of actual coins and dirty output banks use the same word. -/
example (m b : ℕ) (S : Type*) [Fintype S]
    (x : S → Reg (m*b)) (y : S → Reg (m+1)) (z : S → ℂ) :
    Run 1 (reflectionCompile (GeometricCoinPrefix.steps m b))
      (∑ a, z a • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (GeometricCoinPrefix.program m b).nodes
        (m+1) (x a) (y a)))=
      ∑ a, z a • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (GeometricCoinPrefix.program m b).nodes
        (m+1) (x a) (fun j => y a j ^^ GeometricCoinPrefix.prefix m b (x a) j.val)) := by
  simp only [run_reflectionCompile_sum,run_reflectionCompile_smul,GeometricCoinPrefix.basis]

/-- Empty coins still produce the true empty prefix; this is q0, not q1. -/
example (b : ℕ) (x : Reg (0*b)) :
    GeometricCoinPrefix.result (GeometricCoinPrefix.program 0 b) x 0=true :=
  GeometricCoinPrefix.empty_prefix 0 b x

example (m i : ℕ) (x : Reg (m*0)) :
    GeometricCoinPrefix.prefix m 0 x (i+1)=false :=
  GeometricCoinPrefix.zero_width_prefix m i x

example (m b : ℕ) : (GeometricCoinPrefix.program m b).nodes=2+m*(3*b+2) :=
  GeometricCoinPrefix.nodes m b

/-- For one block the first nonempty prefix is its actual nonzero predicate. -/
example (b : ℕ) (x : Reg (1*b)) :
    GeometricCoinPrefix.result (GeometricCoinPrefix.program 1 b) x 1=
      decide (GeometricCoinPrefix.block 1 b 0 x≠(fun _ => false)) := by
  rw [GeometricCoinPrefix.value]
  simpa only [GeometricCoinPrefix.prefix,Bool.true_and] using
    GeometricCoinPrefix.live_eq_nonzero 1 b 0 x

/-- A genuine stop kills every later prefix, regardless of later coin bits. -/
example (m b i k : ℕ) (x : Reg (m*b))
    (hstop : GeometricCoinPrefix.live m b i x=false) (hik : i<k) :
    GeometricCoinPrefix.prefix m b x k=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := (GeometricCoinPrefix.prefix_true_iff m b x k).mp h i hik
  rw [hstop] at ht
  cases ht

/-- Physical controls use q_(j+1), while omission uses the last prefix. -/
example {W : ℕ} (p : BooleanDAGWord W 1) (b : ℕ) :
    GeometricSelector.controlWire (d:=2) p b 0=GeometricSelector.outputWire p 2 b 1 ∧
    GeometricSelector.controlWire (d:=2) p b 1=GeometricSelector.outputWire p 2 b 2 ∧
    GeometricSelector.omittedWire p 2 b=GeometricSelector.outputWire p 2 b 3 := by
  exact ⟨rfl,rfl,rfl⟩

example {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    GeometricSelector.omittedWire p d b≠GeometricSelector.rejectWire p d b :=
  GeometricSelector.omitted_ne_reject p d b

/-- With no history slots, the real reject instruction remains present. -/
example {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) (b : ℕ) :
    GeometricSelector.historySteps p gs 0 b=[] ∧
      (GeometricSelector.killSteps p 0 b).length=1 := by
  exact ⟨rfl,rfl⟩

example {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W))
    (hgs : reflectionLegal gs) (d b : ℕ) :
    reflectionLegal (GeometricSelector.whole p gs d b) ∧
      (GeometricSelector.whole p gs d b).length≤
        2*((d+1)*b)+2*(30*(2+(d+1)*(3*b+2))+(d+1+1))+
          d*(15*(gs.length+(PaidFilterSquare.checkSteps p).length))+1 ∧
      QueryCount (reflectionCompile (GeometricSelector.whole p gs d b))=0 ∧
      GateCount (reflectionCompile (GeometricSelector.whole p gs d b))=
        (GeometricSelector.whole p gs d b).length ∧
      reflectionProgramMatrix (GeometricSelector.whole p gs d b) ∈
        Matrix.unitaryGroup (Reg (GeometricSelector.width p d b)) ℂ :=
  GeometricSelector.resources p gs hgs d b

example {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    GeometricSelector.width p d b=
      (W+p.nodes+d)+((d+1)*b+(2+(d+1)*(3*b+2))+(d+1+1))+1 :=
  GeometricSelector.width_eq p d b

#print axioms GeometricCoinPrefix.value
#print axioms GeometricCoinPrefix.basis
#print axioms GeometricCoinPrefix.resources
#print axioms GeometricSelector.controls_outside
#print axioms GeometricSelector.resources

#print axioms ControlledGateList.action
#print axioms ControlledGateList.raw_basis
#print axioms ControlledGateList.action_family
#print axioms ControlledGateList.resources
#print axioms ControlledHistoryStep.action
#print axioms ControlledHistoryStep.resources
#print axioms PaidFilterPower.wordFor_corner
#print axioms PaidFilterPower.power_corner
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ControlledSelect
