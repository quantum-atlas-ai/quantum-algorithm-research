import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidCodePredicate
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterCrossBank
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterCube
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterHistoryStep
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterSquare
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RootPowerBanks
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCodeImage
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPaidSquare
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.BlockEncoding.LCU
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
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/- CodeImageAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.CodeImageAudit
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical
set_option autoImplicit false

example {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m)
    (x : Reg (ShiftedSchurCodeImage.W n t p)) :
    (∃ a : ValidLabel n, ShiftedSchurCodeImage.code n t p a=x) ↔
      (∀ j, ¬ShiftedSchurCodeImage.active n j.val → x j=false) ∧
      (ShiftedSchurCodeImage.bits n _ (ShiftedSchurCodeImage.input_le_width n t p) x 1≠
          (fun _ => false) ∨
        ShiftedSchurCodeImage.ebit n _ (ShiftedSchurCodeImage.input_le_width n t p) x=true) :=
  ShiftedSchurCodeImage.image_iff n t p x

example {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    ShiftedSchurMaterialFrame.frame (ShiftedSchurCodeImage.S n t) p *
        ShiftedSchurMaterialSandwich.inputFrame n t =
      finiteBasisPadding (ShiftedSchurCodeImage.code n t p) :=
  ShiftedSchurCodeImage.frame_eq_padding n t p

example {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    ¬∃ a : ValidLabel n, ShiftedSchurCodeImage.code n t p a=(fun _ => false) := by
  rw [ShiftedSchurCodeImage.image_iff]
  intro h
  rcases h.2 with h|h
  · exact h rfl
  · change false=true at h
    cases h

#print axioms ShiftedSchurCodeImage.code_prefix
#print axioms ShiftedSchurCodeImage.frame_eq_padding
#print axioms ShiftedSchurCodeImage.code_display
#print axioms ShiftedSchurCodeImage.image_iff
#print axioms ShiftedSchurCodeImage.predicate_bits
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.CodeImageAudit

/- CrossBankAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.CrossBankAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example {W : ℕ} (p : BooleanDAGWord W 1) :
    (finiteBasisPadding (fun z => wireContextExtend (PaidFilterCrossBank.wires1 p)
        (fun _ => false) z))ᴴ *
      reflectionProgramMatrix ((booleanDAGSteps p.graph p.output).map
        (knownWireGateMap (PaidFilterCrossBank.wires0 p))) *
      finiteBasisPadding (fun z => wireContextExtend (PaidFilterCrossBank.wires0 p)
        (fun _ => false) z) * PaidFilterSquare.padFrame p =
      PaidFilterSquare.padFrame p * Matrix.diagonal
        (fun x : Reg W => if booleanDAGValue p.graph x (p.output 0) then (0:ℂ) else 1) :=
  PaidFilterCrossBank.cross_bank p

private def constantCheck (W : ℕ) (b : Bool) : BooleanDAGWord W 1 :=
  ⟨1,.snoc .nil (.constant b),(fun _ => Fin.last W),Fin.last W⟩

private theorem constant_bit (W : ℕ) (b : Bool) (x : Reg W) :
    PaidFilterSquare.bit (constantCheck W b) x=b := by
  simp [PaidFilterSquare.bit,constantCheck,booleanDAGValue,booleanNodeValue]

example (W : ℕ) :
    let p := constantCheck W true
    (PaidFilterCrossBank.B1 p)ᴴ*reflectionProgramMatrix (PaidFilterCrossBank.C0 p)*
      PaidFilterCrossBank.B0 p*PaidFilterSquare.padFrame p=0 := by
  dsimp only
  rw [PaidFilterCrossBank.cross_bank]
  simp only [constant_bit,ite_true,Matrix.diagonal_zero,Matrix.mul_zero]

example (W : ℕ) :
    let p := constantCheck W false
    (PaidFilterCrossBank.B1 p)ᴴ*reflectionProgramMatrix (PaidFilterCrossBank.C0 p)*
      PaidFilterCrossBank.B0 p*PaidFilterSquare.padFrame p=PaidFilterSquare.padFrame p := by
  dsimp only
  rw [PaidFilterCrossBank.cross_bank]
  simp only [constant_bit,Bool.false_eq_true,ite_false,Matrix.diagonal_one,Matrix.mul_one]

#print axioms PaidFilterCrossBank.cross_bank
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.CrossBankAudit

/- HistoryStepAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.HistoryStepAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (PaidFilterHistoryStep.steps p j gs) *
        finiteBasisPadding (fun z : Reg d × Reg W => booleanDAGInput W p.nodes d z.2 z.1) =
      finiteBasisPadding (fun z : Reg d × Reg W => booleanDAGInput W p.nodes d z.2 z.1) *
        Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (fun y x : Bool × Reg W =>
          if y.1=(x.1 ^^ booleanDAGValue p.graph y.2 (p.output 0))
          then reflectionProgramMatrix gs y.2 x.2 else 0) :=
  PaidFilterHistoryStep.step_intertwine p j gs hgs

example {W d : ℕ} (p : BooleanDAGWord W 1) (j : Fin d) (hist : Reg d) (x : Reg W) :
    reflectionProgramMatrix (PaidFilterHistoryStep.checkSteps p j) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes d x hist) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes d x
        (Function.update hist j (hist j ^^ booleanDAGValue p.graph x (p.output 0)))) :=
  PaidFilterHistoryStep.checker_basis p j hist x

example {W : ℕ} (p : BooleanDAGWord W 1) :
    (PaidFilterHistoryStep.H p 0)ᴴ*PaidFilterHistoryStep.H p 0=1 :=
  PaidFilterHistoryStep.H_isometry p 0

#print axioms PaidFilterHistoryStep.address_injective
#print axioms PaidFilterHistoryStep.H_isometry
#print axioms PaidFilterHistoryStep.checker_basis
#print axioms PaidFilterHistoryStep.old_basis
#print axioms PaidFilterHistoryStep.step_intertwine
#print axioms PaidFilterHistoryStep.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.HistoryStepAudit

/- PaidCodePredicateAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidCodePredicateAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example (ns n W : ℕ) (hs : ns=n+1) (hW : 2*ns+2 ≤ W) :
    ShiftedSchurPaidCodePredicate.result ns n W hs hW (fun _ => false) = true := by
  rw [ShiftedSchurPaidCodePredicate.value]
  simp [ShiftedSchurPaidCodePredicate.invalid]

example : ShiftedSchurPaidCodePredicate.result 1 0 4 rfl (by omega)
    (fun j => decide (j.val=3)) = false := by
  rw [ShiftedSchurPaidCodePredicate.value]
  simp [ShiftedSchurPaidCodePredicate.invalid, ShiftedSchurPaidCodePredicate.active,
    ShiftedSchurPaidCodePredicate.transverseWire]

#print axioms ShiftedSchurPaidCodePredicate.zero_value
#print axioms ShiftedSchurPaidCodePredicate.value
#print axioms ShiftedSchurPaidCodePredicate.transverse_empty
#print axioms ShiftedSchurPaidCodePredicate.nodes
#print axioms ShiftedSchurPaidCodePredicate.resources
#print axioms ShiftedSchurPaidCodePredicate.basis
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidCodePredicateAudit

/- PaidCubeAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidCubeAudit
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurPaidCodePredicate.program
  ShiftedSchurMaterialThreshold.program ShiftedSchurWeightSearch.program
  ShiftedSchurWeightPair.program ShiftedSchurBracketStep.program
  q1CosWordProgram booleanSignedExprProgram

example {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x)) :
    (PaidFilterCube.frame p e)ᴴ*reflectionProgramMatrix (PaidFilterCube.steps p gs)*
        PaidFilterCube.frame p e =
      ((finiteBasisPadding e)ᴴ*reflectionProgramMatrix gs*finiteBasisPadding e)^3 :=
  PaidFilterCube.cube_corner p e he gs hgs hbit

private theorem material_word_legal (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    reflectionLegal (ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H) :=
  (ShiftedSchurMaterialSandwich.resources (ShiftedSchurPaidSquare.material n J q a c sigma H)
    (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.resources n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)).1).1

/-- Actual Ritz specialization: neither injection nor raw predicate correctness
is an input promise. T remains the unscaled actual material mean sandwich. -/
theorem actual_ritz_cube (n t J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := ShiftedSchurPaidSquare.material n J q a c sigma H
    let ck := ShiftedSchurPaidSquare.checker n t p
    let code := ShiftedSchurCodeImage.code n t p
    let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
    (PaidFilterCube.frame ck code)ᴴ*reflectionProgramMatrix (PaidFilterCube.steps ck gs)*
        PaidFilterCube.frame ck code =
      (ShiftedSchurPaidSquare.T n t J q a c sigma H)^3 := by
  let p := ShiftedSchurPaidSquare.material n J q a c sigma H
  let ck := ShiftedSchurPaidSquare.checker n t p
  let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
  have h := PaidFilterCube.cube_corner ck (ShiftedSchurCodeImage.code n t p)
    (ShiftedSchurPaidSquare.code_injective n t p) gs
    (material_word_legal n t J q a c sigma H) (ShiftedSchurPaidSquare.checker_value n t p)
  rw [←ShiftedSchurCodeImage.frame_eq_padding] at h
  have ht := ShiftedSchurMaterialSandwich.code_corner n t J q ell a c sigma H hell ha hc hH
  dsimp only at ht
  change (ShiftedSchurCodeImage.frame n t p)ᴴ*reflectionProgramMatrix gs*
    ShiftedSchurCodeImage.frame n t p=ShiftedSchurPaidSquare.T n t J q a c sigma H at ht
  rw [ht] at h
  exact h

theorem actual_ritz_cube_cost (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    let p := ShiftedSchurPaidSquare.material n J q a c sigma H
    let ck := ShiftedSchurPaidSquare.checker n t p
    let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
    let w := ShiftedSchurCodeImage.W n t p
    (PaidFilterCube.steps ck gs).length ≤ 3*gs.length+60*(3*w+3*n+9)+2 ∧
      PaidFilterCube.width ck=4*w+3*n+11 := by
  let p := ShiftedSchurPaidSquare.material n J q a c sigma H
  let ck := ShiftedSchurPaidSquare.checker n t p
  have hr := PaidFilterCube.resources ck (ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H)
    (material_word_legal n t J q a c sigma H)
  have hn0 := ShiftedSchurPaidCodePredicate.nodes (2^n).size n
    (ShiftedSchurCodeImage.W n t p) Nat.size_pow (ShiftedSchurCodeImage.input_le_width n t p)
  have hn : ck.nodes=3*ShiftedSchurCodeImage.W n t p+3*n+9 := by
    simpa only [ck,ShiftedSchurPaidSquare.checker] using hn0
  constructor
  · simpa only [hn] using hr.2.2.1
  · change ShiftedSchurCodeImage.W n t p+ck.nodes+2=4*ShiftedSchurCodeImage.W n t p+3*n+11
    rw [hn]
    omega

#print axioms PaidFilterCube.frame_isometry
#print axioms PaidFilterCube.cube_corner
#print axioms PaidFilterCube.resources
#print axioms actual_ritz_cube
#print axioms actual_ritz_cube_cost
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidCubeAudit

/- PaidFilterSquareAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidFilterSquareAudit
open Matrix
open scoped Classical
set_option autoImplicit false

-- The generic invalid-bit hypothesis is explicit; this audit does not
-- discharge the pending Ritz code-image/predicate consumer.
example {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x = decide (¬∃ i, e i=x)) :
    (PaidFilterSquare.codeFrame p e)ᴴ *
      reflectionProgramMatrix (PaidFilterSquare.steps p gs) * PaidFilterSquare.codeFrame p e =
      ((finiteBasisPadding e)ᴴ * reflectionProgramMatrix gs * finiteBasisPadding e)^2 :=
  PaidFilterSquare.square_corner p e he gs hgs hbit

#print axioms PaidFilterSquare.frame_isometry
#print axioms PaidFilterSquare.square_corner
#print axioms PaidFilterSquare.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidFilterSquareAudit

/- PaidSquareActualAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidSquareActualAudit
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical
set_option autoImplicit false

example {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m)
    (x : Reg (ShiftedSchurCodeImage.W n t p)) :
    booleanDAGValue (ShiftedSchurPaidSquare.checker n t p).graph x
        ((ShiftedSchurPaidSquare.checker n t p).output 0) =
      decide (¬∃ a : ValidLabel n, ShiftedSchurCodeImage.code n t p a=x) :=
  ShiftedSchurPaidSquare.checker_value n t p x

example (n t J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let f := ShiftedSchurPaidSquare.frame n t p
    let v := ShiftedSchurMaterialSandwich.Vhat n t
    let select := ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)
    fᴴ*reflectionProgramMatrix (ShiftedSchurPaidSquare.steps n t J q a c sigma H)*f =
      (vᴴ*Matrix.diagonal (fun x : Reg (ShiftedSchurCellColumn.width n t) =>
        (ShiftedSchurMaterialMean.value n J q a c sigma H
          (ShiftedSchurMaterialFrame.selected select x):ℂ))*v)^2 :=
  ShiftedSchurPaidSquare.actual_corner n t J q ell a c sigma H hell ha hc hH

example (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let w := ShiftedSchurCodeImage.W n t p
    let cs := PaidFilterSquare.checkSteps (ShiftedSchurPaidSquare.checker n t p)
    reflectionLegal (ShiftedSchurPaidSquare.steps n t J q a c sigma H) ∧
      (ShiftedSchurPaidSquare.steps n t J q a c sigma H).length =
        2*(ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H).length+cs.length ∧
      (ShiftedSchurPaidSquare.steps n t J q a c sigma H).length ≤
        2*(ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H).length+30*(3*w+3*n+9)+1 ∧
      QueryCount (reflectionCompile (ShiftedSchurPaidSquare.steps n t J q a c sigma H))=0 ∧
      GateCount (reflectionCompile (ShiftedSchurPaidSquare.steps n t J q a c sigma H)) =
        (ShiftedSchurPaidSquare.steps n t J q a c sigma H).length ∧
      reflectionProgramMatrix (ShiftedSchurPaidSquare.steps n t J q a c sigma H) ∈
        Matrix.unitaryGroup (Reg (ShiftedSchurPaidSquare.width n t p)) ℂ ∧
      ShiftedSchurPaidSquare.width n t p=4*w+3*n+10 :=
  ShiftedSchurPaidSquare.resources n t J q a c sigma H

#print axioms ShiftedSchurPaidSquare.code_injective
#print axioms ShiftedSchurPaidSquare.checker_value
#print axioms ShiftedSchurPaidSquare.frame_isometry
#print axioms ShiftedSchurPaidSquare.actual_corner
#print axioms ShiftedSchurPaidSquare.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.PaidSquareActualAudit

/- RootPowerBanksAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.RootPowerBanksAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example (I A V : ℕ) (hIV : I≤V)
    (root : List (ReflectionGate (I+A))) (power : List (ReflectionGate V))
    (hr : reflectionLegal root) (hp : reflectionLegal power) :
    reflectionLegal (RootPowerBanks.wholeWord I A V hIV root power) ∧
      (RootPowerBanks.wholeWord I A V hIV root power).length=power.length+2*root.length ∧
      QueryCount (reflectionCompile (RootPowerBanks.wholeWord I A V hIV root power))=0 ∧
      GateCount (reflectionCompile (RootPowerBanks.wholeWord I A V hIV root power))=
        power.length+2*root.length ∧
      reflectionProgramMatrix (RootPowerBanks.wholeWord I A V hIV root power) ∈
        Matrix.unitaryGroup (Reg (V+2*A)) ℂ :=
  RootPowerBanks.resources I A V hIV root power hr hp

example {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) *
        finiteBasisPadding (wireContextExtend e s) =
      finiteBasisPadding (wireContextExtend e s) * reflectionProgramMatrix gs :=
  RootPowerBanks.mapped_program_frame e s gs hgs

example (I A V : ℕ) (hIV : I≤V) (r s : Fin (I+A)) :
    RootPowerBanks.rootWires I A V hIV 0 r=RootPowerBanks.rootWires I A V hIV 1 s ↔
      r.val<I ∧ s.val<I ∧ r.val=s.val :=
  RootPowerBanks.root_banks_overlap I A V hIV r s

example (V A : ℕ) :
    (RootPowerBanks.frame V A)ᴴ * RootPowerBanks.frame V A=1 :=
  RootPowerBanks.frame_isometry V A

/-- This abstract identity is intentionally separate from the physical
mapped word: the still-missing representation bridge is not assumed. -/
example {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]
    (seed : K) (Rpre Rpost : Matrix (K×D) (K×D) ℂ) (U : Matrix D D ℂ) :
    compress (jointEncodingFiber seed seed)
      (independentLiftLeft Rpost *
        independentLiftRight (TensorGate (1 : Matrix K K ℂ) U * Rpre))
      (jointEncodingFiber seed seed) =
        compress (encodingFiber seed) Rpost (encodingFiber seed) * U *
          compress (encodingFiber seed) Rpre (encodingFiber seed) :=
  RootPowerBanks.independent_middle_corner seed Rpre Rpost U

example (I A V : ℕ) (hIV : I≤V) (j : Fin 2)
    (root : List (ReflectionGate (I+A))) (hr : reflectionLegal root)
    (f : Reg I → ℂ)
    (hc : (RootPowerBanks.rootFrame I A)ᴴ * reflectionProgramMatrix root *
        RootPowerBanks.rootFrame I A=Matrix.diagonal f) :
    (RootPowerBanks.frame V A)ᴴ * reflectionProgramMatrix
        (root.map (knownWireGateMap (RootPowerBanks.rootWires I A V hIV j))) *
      RootPowerBanks.frame V A=Matrix.diagonal
        (fun x : Reg V => f (fun i => x ⟨i.val,i.isLt.trans_le hIV⟩)) :=
  RootPowerBanks.single_root_corner I A V hIV j root hr f hc

example (I A V : ℕ) (hIV : I≤V)
    (root : List (ReflectionGate (I+A))) (power : List (ReflectionGate V))
    (hr : reflectionLegal root) (hp : reflectionLegal power) (f : Reg I → ℂ)
    (hc : (RootPowerBanks.rootFrame I A)ᴴ * reflectionProgramMatrix root *
        RootPowerBanks.rootFrame I A=Matrix.diagonal f) :
    (RootPowerBanks.frame V A)ᴴ *
      reflectionProgramMatrix (RootPowerBanks.wholeWord I A V hIV root power) *
      RootPowerBanks.frame V A =
      Matrix.diagonal (fun x : Reg V => f (fun i => x ⟨i.val,i.isLt.trans_le hIV⟩)) *
        reflectionProgramMatrix power *
        Matrix.diagonal (fun x : Reg V => f (fun i => x ⟨i.val,i.isLt.trans_le hIV⟩)) :=
  RootPowerBanks.whole_corner I A V hIV root power hr hp f hc

#print axioms RootPowerBanks.outside_entry_zero
#print axioms RootPowerBanks.zeroProjector_commutes
#print axioms RootPowerBanks.projector_product
#print axioms RootPowerBanks.projector_frame
#print axioms RootPowerBanks.whole_corner
#print axioms RootPowerBanks.root_frame_read
#print axioms RootPowerBanks.root_input_context
#print axioms RootPowerBanks.single_root_corner
#print axioms RootPowerBanks.root_prefix
#print axioms RootPowerBanks.root_power_overlap
#print axioms RootPowerBanks.root_banks_overlap
#print axioms RootPowerBanks.frame_isometry
#print axioms RootPowerBanks.mapped_program_frame
#print axioms RootPowerBanks.resources
#print axioms RootPowerBanks.middle_corner
#print axioms RootPowerBanks.independent_middle_corner
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.RootPowerBanksAudit
