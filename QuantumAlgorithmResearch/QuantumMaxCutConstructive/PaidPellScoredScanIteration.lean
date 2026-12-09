import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual runtime iteration of the original pending-preserving scored scan.
The semantic domain includes the original target and precision, so the loop
machine is fixed before them. Counter/state framing are explicit inputs until
an actual initializer supplies them. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanIteration

abbrev Domain := Σ k : ℕ, MatrixCodec.Matrix × PellScoredScanState.State k

def item (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) : Domain := ⟨k,A,s⟩
def encode (a : Domain) : Bits := PellScoredScanState.encode a.1 a.2.1 a.2.2
def step (a : Domain) : Domain := ⟨a.1,a.2.1,PellScoredScanState.step a.1 a.2.1 a.2.2⟩

theorem iterate_item (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (m : ℕ) :
 (step^[m]) (item k A s)=item k A (((PellScoredScanState.step k A)^[m]) s) := by
 induction m generalizing s with
 | zero => rfl
 | succ m ih =>
   simpa only [Function.iterate_succ_apply,step,item] using ih (PellScoredScanState.step k A s)

def width (n q : ℕ) : ℕ := PellScoredScanState.stateWidth n n n q

theorem sizeBudget_mono (P : PaidScoredRecordUpdate.Constants) (CU q : ℕ) {m n : ℕ} (hmn : m≤n) :
 PellScoredScanCost.sizeBudget P CU m q≤PellScoredScanCost.sizeBudget P CU n q := by
 have hw : PellScoredScanCost.childWidth m≤PellScoredScanCost.childWidth n := by
  unfold PellScoredScanCost.childWidth
  omega
 have hr : PellScoredScanCost.recordWidth m q≤PellScoredScanCost.recordWidth n q :=
  PellScoredScanBounds.combo_width_mono q hw
 have ho : PellScoredScanCost.outputWidth m q≤PellScoredScanCost.outputWidth n q := Nat.add_le_add hw hr
 have ht : PellScoredScanCost.updateTime P CU m q≤PellScoredScanCost.updateTime P CU n q :=
  Nat.mul_le_mul_left CU (PellScoredScanBounds.update_budget_mono P q hw)
 unfold PellScoredScanCost.sizeBudget PellScoredScanCost.sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem input_components (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) :
 let n:=(PellScoredScanState.encode k A s).length
 (MatrixCodec.encode A).length≤n ∧ (natBits k).length≤n ∧ (PellScoredScanState.pendingWord s.pending).length≤n := by
 simp only [PellScoredScanState.encode,framed,List.length_append]
 omega

theorem width_bound (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (m : ℕ) :
 (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[m]) s)).length≤
 width (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k) := by
 obtain ⟨ha,hk,hp⟩:=input_components k A s
 have hr : PellScoredScanState.recordWidth (MatrixCodec.encode A).length (PellGateParameters.denominator k)≤
  PellScoredScanState.recordWidth (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k) := by
  unfold PellScoredScanState.recordWidth PellScoredScanState.inputWidth IndexedScoreResources.outputWidth
  omega
 have h:=PellScoredScanState.encode_length_iterates k A s m
 unfold width PellScoredScanState.stateWidth at h ⊢
 omega

def work (P : PaidScoredRecordUpdate.Constants) (CU CB : ℕ) (a : Domain) : ℕ :=
 CB*PellScoredScanCost.sizeBudget P CU (encode a).length (PellGateParameters.denominator a.1)

def budgetBase (P : PaidScoredRecordUpdate.Constants) (CU CB n q m : ℕ) : ℕ :=
 10*(1+n+m+width n q)+m*(CB*PellScoredScanCost.sizeBudget P CU (width n q) q)+m*width n q

def sizeBudget (P : PaidScoredRecordUpdate.Constants) (CU CB n q m : ℕ) : ℕ :=
 (budgetBase P CU CB n q m)^2

theorem budgetBase_bound (P : PaidScoredRecordUpdate.Constants) (CU CB : ℕ)
 (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (m : ℕ) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (work P CU CB) m (item k A s)≤
 budgetBase P CU CB (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k) m := by
 let n:=(PellScoredScanState.encode k A s).length
 let q:=PellGateParameters.denominator k
 let cap:=width n q
 have hlen (j : ℕ) : (encode ((step^[j]) (item k A s))).length≤cap := by
  rw [iterate_item]
  change (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[j]) s)).length≤cap
  exact width_bound k A s j
 have hw (j : ℕ) : work P CU CB ((step^[j]) (item k A s))≤CB*PellScoredScanCost.sizeBudget P CU cap q := by
  rw [iterate_item]
  change CB*PellScoredScanCost.sizeBudget P CU
   (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[j]) s)).length q≤_
  exact Nat.mul_le_mul_left CB (sizeBudget_mono P CU q (width_bound k A s j))
 have hs:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (work P CU CB) m (item k A s)
  (CB*PellScoredScanCost.sizeBudget P CU cap q) (by intro j _;exact hw j)
 have hl:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (fun a=>(encode a).length) m (item k A s)
  cap (by intro j _;exact hlen j)
 have hf:=hlen m
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le m
 have hn : (natBits m).length≤2*m+1 := by rw [natBits_length];omega
 have hframe:=PaidFramedPairPack.framed_length_bound (encode (item k A s))
 have hi : (natBits m++framed (encode (item k A s))).length≤3*n+2*m+2 := by
  simp only [List.length_append]
  change (framed (encode (item k A s))).length≤3*n+1 at hframe
  omega
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase
 change _≤10*(1+n+m+cap)+m*(CB*PellScoredScanCost.sizeBudget P CU cap q)+m*cap
 omega


/-- The fixed loop machine precedes every target, precision, state and runtime
count. All actual body calls and their complete trajectory fees are paid. -/
theorem raw_loop :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<CB ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (m : ℕ),
 Runs L (natBits m++framed (PellScoredScanState.encode k A s))
  (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[m]) s))
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k) m)
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k) m) := by
 obtain ⟨qB,P,CU,CB,B,hCU,hCB,hB⟩:=PellScoredScanResources.raw_step
 have hbody : ∀ a : Domain, Runs B (encode a) (encode (step a)) (work P CU CB a) (work P CU CB a) := by
  intro a
  exact hB a.1 a.2.1 a.2.2
 obtain ⟨states,L,coef,hcoef,hL⟩:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates B encode step
  (work P CU CB) (work P CU CB) hbody
 refine ⟨states,P,CU,CB,coef,L,hCU,hCB,hcoef,?_⟩
 intro k A s m
 have h:=hL m (item k A s)
 rw [iterate_item] at h
 have hb:=budgetBase_bound P CU CB k A s m
 have hf:=Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hb 2)
 have hr:=runs_mono h hf hf
 simpa only [encode,item,sizeBudget] using hr

/-- An actual complete scan of the prepared state. The input still explicitly
contains its runtime count and outer frame; a separate real producer removes
that input obligation. -/
theorem raw_complete :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<CB ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
 Runs L (natBits s.pending.length++framed (PellScoredScanState.encode k A s))
  (PellScoredScanState.encode k A
   ⟨RedundantOrder.scan (RedundantPellSelection.scores k A) s.incumbent s.pending,[]⟩)
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A s).length
   (PellGateParameters.denominator k) s.pending.length)
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A s).length
   (PellGateParameters.denominator k) s.pending.length) := by
 obtain ⟨states,P,CU,CB,coef,L,hCU,hCB,hcoef,hL⟩:=raw_loop
 refine ⟨states,P,CU,CB,coef,L,hCU,hCB,hcoef,?_⟩
 intro k A s
 have h:=hL k A s s.pending.length
 rw [PellScoredScanState.iterate_complete] at h
 exact h

/-- Original enumeration, original cached seed and original selected index.
This is a real counted loop, not only the mathematical fold identity. -/
theorem raw_initial_scan :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<CB ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs L (natBits (2*(PellGateParameters.denominator k)^3)++
   framed (PellScoredScanState.encode k A (PellScoredScanState.initial k)))
  (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
   (PellGateParameters.denominator k) (2*(PellGateParameters.denominator k)^3))
  (coef*sizeBudget P CU CB (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
   (PellGateParameters.denominator k) (2*(PellGateParameters.denominator k)^3)) := by
 obtain ⟨states,P,CU,CB,coef,L,hCU,hCB,hcoef,hL⟩:=raw_loop
 refine ⟨states,P,CU,CB,coef,L,hCU,hCB,hcoef,?_⟩
 intro k A
 have h:=hL k A (PellScoredScanState.initial k) (2*(PellGateParameters.denominator k)^3)
 rw [PellScoredScanState.initial_iteration] at h
 exact h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanIteration
