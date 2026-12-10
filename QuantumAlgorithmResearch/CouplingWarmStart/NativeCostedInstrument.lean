import QuantumAlgorithmResearch.CouplingWarmStart.NativeGraph
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Unnormalized measured native branches and their literal primitive events
are constructed by the same recursion. Bills are folds of those events, not
supplied cost/peak certificates. Slot ownership and the external allocator are
separate from the live-count prefix bounds proved here. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

inductive HCNativeEvent where
  | zero (wire : ℕ)
  | gate (code : FiniteGateCode)
  | measure (wire : ℕ) (outcome : Bool)
  | discard (wire : ℕ)
  deriving DecidableEq, Repr

/-- Prefix extrema are signed live-count changes, relative to the caller.
They do not replace an address-ownership or free-stack correctness theorem. -/
structure HCNativeBill where
  gates : ℕ
  zeros : ℕ
  measurements : ℕ
  discards : ℕ
  net : ℤ
  low : ℤ
  high : ℤ
  deriving DecidableEq, Repr

private def billZero : HCNativeBill := ⟨0,0,0,0,0,0,0⟩
private def billThen (a b : HCNativeBill) : HCNativeBill :=
  ⟨a.gates+b.gates, a.zeros+b.zeros, a.measurements+b.measurements,
   a.discards+b.discards, a.net+b.net, min a.low (a.net+b.low),
   max a.high (a.net+b.high)⟩
private def eventBill : HCNativeEvent → HCNativeBill
  | .zero _ => ⟨0,1,0,0,1,0,1⟩
  | .gate _ => ⟨1,0,0,0,0,0,0⟩
  | .measure _ _ => ⟨0,0,1,0,0,0,0⟩
  | .discard _ => ⟨0,0,0,1,-1,-1,0⟩

def hcNativeBill (events : List HCNativeEvent) : HCNativeBill :=
  events.foldr (fun e b => billThen (eventBill e) b) billZero

private theorem billThen_assoc (a b c : HCNativeBill) :
    billThen (billThen a b) c = billThen a (billThen b c) := by
  cases a; cases b; cases c
  simp only [billThen, add_assoc, add_min, add_max, min_assoc, max_assoc]

private theorem billThen_zero_left (b : HCNativeBill) (hl : b.low≤0) (hh : 0≤b.high) :
    billThen billZero b=b := by
  cases b
  simp_all [billThen,billZero]

private theorem bill_bounds (es : List HCNativeEvent) :
    (hcNativeBill es).low≤0 ∧ 0≤(hcNativeBill es).high := by
  cases es with
  | nil => simp [hcNativeBill,billZero]
  | cons e es =>
    change min _ _ ≤ 0 ∧ 0 ≤ max _ _
    cases e <;> simp [eventBill]

private theorem bill_append (a b : List HCNativeEvent) :
    hcNativeBill (a++b)=billThen (hcNativeBill a) (hcNativeBill b) := by
  induction a with
  | nil => exact (billThen_zero_left _ (bill_bounds b).1 (bill_bounds b).2).symm
  | cons e a ih =>
    change billThen (eventBill e) (hcNativeBill (a++b)) = _
    rw [ih]
    exact (billThen_assoc _ _ _).symm

private theorem bill_zero_map (ws : List ℕ) :
    hcNativeBill (ws.map HCNativeEvent.zero) = ⟨0,ws.length,0,0,ws.length,0,ws.length⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change billThen (eventBill (.zero w)) (hcNativeBill (ws.map _)) = _
    rw [ih]
    simp [billThen,eventBill,add_comm]

private theorem bill_discard_map (ws : List ℕ) :
    hcNativeBill (ws.map HCNativeEvent.discard) = ⟨0,0,0,ws.length,-(ws.length : ℤ),
      -(ws.length : ℤ),0⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change billThen (eventBill (.discard w)) (hcNativeBill (ws.map _)) = _
    rw [ih]
    simp [billThen,eventBill]
    omega

private theorem bill_gate_map (word : List FiniteGateCode) :
    hcNativeBill (word.map HCNativeEvent.gate) = ⟨word.length,0,0,0,0,0,0⟩ := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    change billThen (eventBill (.gate g)) (hcNativeBill (word.map _)) = _
    rw [ih]
    simp [billThen,eventBill,add_comm]

private theorem bill_single (e : HCNativeEvent) : hcNativeBill [e]=eventBill e := by
  cases e <;> rfl

private def factoryInits (h : ℕ) : List HCNativeEvent :=
  (List.range (factoryNativeWidth h)).map HCNativeEvent.zero
private def factoryDropOthers (h : ℕ) : List HCNativeEvent :=
  ((List.range (factoryNativeWidth h-1)).map (fun i => i+1)).map HCNativeEvent.discard
private def factoryDropAll (h : ℕ) : List HCNativeEvent :=
  (List.range (factoryNativeWidth h)).map HCNativeEvent.discard

/-- Actual full native word, exactly one observed good outcome, and the
ordinary release of either the other wires or the entire failed bank. -/
def factoryNativeAttemptEvents (h : ℕ) (A : Bool → ℕ) (outcome : Bool) : List HCNativeEvent :=
  factoryInits h ++ (factoryNativeAttemptWord h A).map HCNativeEvent.gate ++
    [.measure (h+2) outcome] ++ (if outcome then factoryDropOthers h else factoryDropAll h)

def factoryNativeFallbackEvents (h : ℕ) : List HCNativeEvent :=
  factoryInits h ++ factoryDropOthers h

private theorem factory_width_pos (h : ℕ) : 0<factoryNativeWidth h := by
  unfold factoryNativeWidth
  omega

private theorem fallback_bill (h : ℕ) :
    hcNativeBill (factoryNativeFallbackEvents h) =
      ⟨0,factoryNativeWidth h,0,factoryNativeWidth h-1,1,0,factoryNativeWidth h⟩ := by
  rw [factoryNativeFallbackEvents,bill_append]
  simp only [factoryInits,factoryDropOthers,bill_zero_map,bill_discard_map,
    List.length_map,List.length_range,billThen]
  have := factory_width_pos h
  congr 1 <;> omega

private theorem attempt_bill (h : ℕ) (A : Bool → ℕ) (b : Bool) :
    hcNativeBill (factoryNativeAttemptEvents h A b) =
      ⟨(factoryNativeAttemptWord h A).length,factoryNativeWidth h,1,
        (if b then factoryNativeWidth h-1 else factoryNativeWidth h),
        (if b then 1 else 0),0,factoryNativeWidth h⟩ := by
  cases b <;> simp only [factoryNativeAttemptEvents, Bool.false_eq_true, if_false, if_true]
  all_goals simp only [bill_append]
  all_goals simp only [factoryInits,factoryDropOthers,factoryDropAll,bill_zero_map,
    bill_discard_map,bill_gate_map,bill_single,List.length_map,List.length_range]
  all_goals dsimp only [billThen,eventBill]
  all_goals have := factory_width_pos h
  all_goals congr 1 <;> omega

/-- Fresh zero on ALL physical bank wires, before the same literal native word. -/
noncomputable def factoryNativeFreshMatrix (h : ℕ) (A : Bool → ℕ) :
    Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ :=
  let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativeAttemptWord h A)
  U * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (factoryNativeWidth h))) * Uᴴ

private theorem factory_source_zero (h : ℕ) :
    factoryNativeSourceInput h (factoryZero h)=ZeroStr (factoryNativeWidth h) := by
  funext w
  simp [factoryNativeSourceInput,factoryNativeCleanInput,factorySourceBaseInput,factoryZero,ZeroStr]

private theorem factory_frame_ket (h : ℕ) (z : FactoryBasis h) :
    (factoryNativeSourceFrame h) *ᵥ Qatlib.Foundations.PureStateMath.Ket z=Qatlib.Foundations.PureStateMath.Ket (factoryNativeSourceInput h z) := by
  ext y
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,factoryNativeSourceFrame]

theorem factoryNativeFreshMatrix_eq (h : ℕ) (A : Bool → ℕ) :
    factoryNativeFreshMatrix h A = factoryNativeAttemptRun h A (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) := by
  have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (factoryNativeSourceFrame h) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))
  rw [factory_frame_ket,factory_source_zero] at he
  simp only [factoryNativeFreshMatrix,factoryNativeAttemptRun,he]

/-- Measured control flow. Both state and literal primitive events interpret
this same executable syntax, including paths of zero Born weight. -/
inductive FactoryNativePath where
  | fallback
  | success
  | failure (next : FactoryNativePath)
  deriving DecidableEq, Repr

def factoryNativePaths : ℕ → List FactoryNativePath
  | 0 => [.fallback]
  | L+1 => .success :: (factoryNativePaths L).map .failure

def FactoryNativePath.attempts : FactoryNativePath → ℕ
  | .fallback => 0
  | .success => 1
  | .failure p => p.attempts+1

def FactoryNativePath.fallsBack : FactoryNativePath → Bool
  | .fallback => true
  | .success => false
  | .failure p => p.fallsBack

def FactoryNativePath.events (h : ℕ) (A : Bool → ℕ) : FactoryNativePath → List HCNativeEvent
  | .fallback => factoryNativeFallbackEvents h
  | .success => factoryNativeAttemptEvents h A true
  | .failure p => factoryNativeAttemptEvents h A false ++ p.events h A

/-- Fresh all-zero bank, actual full native word, only the good-bit measurement,
and ordinary partial trace. Failed branches multiply the next fresh run by
its unnormalized whole-bank Born weight; there is no division/postselection. -/
noncomputable def FactoryNativePath.output (h : ℕ) (A : Bool → ℕ) :
    FactoryNativePath → Matrix Bool Bool ℂ
  | .fallback => outerProduct (Qatlib.Foundations.PureStateMath.Ket false)
  | .success => factoryNativeMeasureKeepLabel h true (factoryNativeFreshMatrix h A)
  | .failure p =>
      Matrix.trace (factoryNativeGoodProjector h false * factoryNativeFreshMatrix h A *
        (factoryNativeGoodProjector h false)ᴴ) • p.output h A


theorem factoryNativePaths_attempts_le (L : ℕ) (p : FactoryNativePath)
    (hp : p∈factoryNativePaths L) : p.attempts≤L := by
  induction L generalizing p with
  | zero =>
    simp only [factoryNativePaths,List.mem_singleton] at hp
    subst p
    simp [FactoryNativePath.attempts]
  | succ L ih =>
    simp only [factoryNativePaths,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · simp [FactoryNativePath.attempts]
    · simpa [FactoryNativePath.attempts] using Nat.succ_le_succ (ih q hq)

/-- Exact bill obtained by folding the actual event word, on every measured
path, including the additional exhausted fallback initialization. -/
theorem FactoryNativePath.bill (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath) :
    hcNativeBill (p.events h A) =
      let Z := (p.attempts+(if p.fallsBack then 1 else 0))*factoryNativeWidth h
      ⟨p.attempts*(factoryNativeAttemptWord h A).length,Z,p.attempts,Z-1,1,0,
        factoryNativeWidth h⟩ := by
  induction p with
  | fallback => simpa [FactoryNativePath.events,FactoryNativePath.attempts,
      FactoryNativePath.fallsBack] using fallback_bill h
  | success => simpa [FactoryNativePath.events,FactoryNativePath.attempts,
      FactoryNativePath.fallsBack] using attempt_bill h A true
  | failure p ih =>
    simp only [FactoryNativePath.events,bill_append,attempt_bill,ih,
      FactoryNativePath.attempts,FactoryNativePath.fallsBack]
    dsimp only [billThen]
    have hF := factory_width_pos h
    have hpos : 0 < p.attempts+(if p.fallsBack then 1 else 0) := by
      cases p <;> simp [FactoryNativePath.attempts,FactoryNativePath.fallsBack]
    have hZ := Nat.mul_pos hpos hF
    simp only [Bool.false_eq_true,if_false]
    by_cases hf : p.fallsBack = true
    · simp only [if_pos hf] at hZ ⊢
      simp only [Nat.add_mul,Nat.one_mul] at hZ ⊢
      congr 1 <;> omega
    · simp only [if_neg hf] at hZ ⊢
      simp only [Nat.add_zero,Nat.add_mul,Nat.one_mul] at hZ ⊢
      congr 1 <;> omega

private theorem native_success_fresh (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) :
    factoryNativeMeasureKeepLabel h true (factoryNativeFreshMatrix h A)=factorySuccessDensity h A := by
  rw [factoryNativeFreshMatrix_eq,factoryNativeAttempt_success h A hA]
  have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (factoryAttemptGate h A) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))
  change _ = outerProduct (factoryAttemptState h A) at he
  rw [he]
  rfl

private theorem native_failure_fresh (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) :
    Matrix.trace (factoryNativeGoodProjector h false * factoryNativeFreshMatrix h A *
      (factoryNativeGoodProjector h false)ᴴ)=((1-factorySuccessMass h A : ℝ) : ℂ) := by
  rw [factoryNativeFreshMatrix_eq,factoryNativeAttempt_failure_trace h A hA]
  have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (factoryAttemptGate h A) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))
  change _ = outerProduct (factoryAttemptState h A) at he
  rw [he,factoryFailureBranch_trace]
  simp

theorem FactoryNativePath.output_success (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) :
    FactoryNativePath.success.output h A=factorySuccessDensity h A :=
  native_success_fresh h A hA

theorem FactoryNativePath.output_failure (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (p : FactoryNativePath) :
    (FactoryNativePath.failure p).output h A=
      ((1-factorySuccessMass h A : ℝ) : ℂ) • p.output h A := by
  simp only [FactoryNativePath.output,native_failure_fresh h A hA]

/-- Retains positivity of each UNNORMALIZED branch; zero mass is permitted. -/
theorem FactoryNativePath.output_pos (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (p : FactoryNativePath) : (p.output h A).PosSemidef := by
  induction p with
  | fallback => exact outerProduct_posSemidef _
  | success => simpa [FactoryNativePath.output,native_success_fresh h A hA]
      using factorySuccessDensity_pos h A
  | failure p ih =>
    simp only [FactoryNativePath.output,native_failure_fresh h A hA]
    exact ih.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (factorySuccessMass_le_one h A)))

/-- The sum of the very same costed paths is the actual bounded native retry. -/
theorem factoryNativePaths_output_sum (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (L : ℕ) :
    ((factoryNativePaths L).map (FactoryNativePath.output h A)).sum =
      factoryNativeRetry h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) := by
  rw [factoryNativeRetry_output h A hA]
  induction L with
  | zero => simp [factoryNativePaths,FactoryNativePath.output,factoryRetryDensity]
  | succ L ih =>
    simp only [factoryNativePaths,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,FactoryNativePath.output,native_success_fresh h A hA,
      native_failure_fresh h A hA,factoryRetryDensity]
    have hs := List.smul_sum (r := ((1-factorySuccessMass h A : ℝ) : ℂ))
      (l := (factoryNativePaths L).map (FactoryNativePath.output h A))
    simp only [List.map_map,Function.comp_def] at hs
    rw [← hs,ih]


/-- Same path state, with ordinary Bool-to-Fin2 output coordinates. -/
noncomputable def FactoryNativePath.environment (h : ℕ) (A : Bool → ℕ)
    (p : FactoryNativePath) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p.output h A).submatrix boolEquivFin2.symm boolEquivFin2.symm

theorem factoryNativePaths_environment_sum (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h)
    (L : ℕ) :
    ((factoryNativePaths L).map (FactoryNativePath.environment h A)).sum =
      factoryNativeEnvironment h A L := by
  rw [factoryNativeEnvironment,← factoryNativePaths_output_sum h A hA L]
  generalize factoryNativePaths L = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,FactoryNativePath.environment,Matrix.submatrix_add]
    rfl

/-- All branches have hard resource bounds, even when their Born weight is zero. -/
theorem FactoryNativePath.resource_bound (h : ℕ) (A : Bool → ℕ) (hh : 1≤h)
    (L : ℕ) (p : FactoryNativePath) (hp : p∈factoryNativePaths L) :
    let b := hcNativeBill (p.events h A)
    b.gates≤L*(140*h+10) ∧ b.zeros≤(L+1)*(2*h+2) ∧ b.measurements≤L ∧
      b.discards=b.zeros-1 ∧ b.net=1 ∧ b.low=0 ∧ b.high=2*h+2 := by
  have ha := factoryNativePaths_attempts_le L p hp
  have hg := (factoryNativeAttemptWord_counts h A hh).2
  rw [(finiteCodeCircuit_counts _ _).2] at hg
  have hgb := Nat.mul_le_mul ha hg
  have hf : (if p.fallsBack then 1 else 0)≤1 := by split <;> omega
  have hz := Nat.mul_le_mul_right (2*h+2) (show p.attempts+(if p.fallsBack then 1 else 0)≤L+1 by omega)
  rw [FactoryNativePath.bill,factoryNativeWidth_eq h hh]
  dsimp only
  exact ⟨hgb,hz,ha,rfl,rfl,rfl,by norm_cast⟩


private def offsetCode (n : ℕ) : FiniteGateCode → FiniteGateCode
  | .h a => .h (n+a)
  | .x a => .x (n+a)
  | .t a => .t (n+a)
  | .tdg a => .tdg (n+a)
  | .cx a b => .cx (n+a) (n+b)

private def offsetEvent (n : ℕ) : HCNativeEvent → HCNativeEvent
  | .zero w => .zero (n+w)
  | .gate g => .gate (offsetCode n g)
  | .measure w b => .measure (n+w) b
  | .discard w => .discard (n+w)

private theorem offset_bill (n : ℕ) (es : List HCNativeEvent) :
    hcNativeBill (es.map (offsetEvent n))=hcNativeBill es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change billThen (eventBill (offsetEvent n e)) (hcNativeBill (es.map _)) = _
    rw [ih]
    cases e <;> rfl

private def graphWorkWires (n d : ℕ) : List ℕ :=
  (List.range (2*d+1)).map (fun w => n+1+w)

/-- The environment at n is already live; initialize only graph work, execute
its literal word, then ordinarily discard the environment and all work. -/
def hcNativeControlEvents {n : ℕ} (v : Fin n) (L : List (Fin n)) : List HCNativeEvent :=
  (graphWorkWires n L.length).map HCNativeEvent.zero ++
    (hcSwapFiniteWord v L).map HCNativeEvent.gate ++
    (n :: graphWorkWires n L.length).map HCNativeEvent.discard

private theorem control_bill {n : ℕ} (v : Fin n) (L : List (Fin n)) :
    hcNativeBill (hcNativeControlEvents v L)=
      ⟨19+34*L.length,2*L.length+1,0,2*L.length+2,-1,-1,2*L.length+1⟩ := by
  simp only [hcNativeControlEvents,bill_append,bill_zero_map,bill_gate_map,bill_discard_map,
    graphWorkWires,List.length_map,List.length_range,List.length_cons,hcSwapFiniteWord_length]
  dsimp only [billThen]
  congr 1 <;> omega

/-- Factory coordinates are moved to the bank after the n caller data wires.
The factory's completed return keeps only its label before control work is
allocated. In the Python callback API the fallback release is the first part
of apply_control; this grouping describes the complete composed call. -/
def hcNativeCostedCallEvents {n : ℕ} (v : Fin n) (L : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath) : List HCNativeEvent :=
  (p.events h A).map (offsetEvent n) ++ hcNativeControlEvents v L

noncomputable def hcNativeCostedCallOutput {n : ℕ} (v : Fin n) (L : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath)
    (X : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  hcNativeWordStep v L (p.environment h A) X

/-- Exact same-path state/resource consumer for one fixed selected vertex.
Here high is relative to the n initially live caller wires. -/
theorem hcNativeCostedCall_bill {n : ℕ} (v : Fin n) (L : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath) :
    hcNativeBill (hcNativeCostedCallEvents v L h A p)=
      let Z := (p.attempts+(if p.fallsBack then 1 else 0))*factoryNativeWidth h+2*L.length+1
      ⟨p.attempts*(factoryNativeAttemptWord h A).length+19+34*L.length,
        Z,p.attempts,Z,0,0,max (factoryNativeWidth h : ℤ) (2*L.length+2)⟩ := by
  rw [hcNativeCostedCallEvents,bill_append,offset_bill,FactoryNativePath.bill,control_bill]
  dsimp only [billThen]
  have hpos : 0<p.attempts+(if p.fallsBack then 1 else 0) := by
    cases p <;> simp [FactoryNativePath.attempts,FactoryNativePath.fallsBack]
  have hz := Nat.mul_pos hpos (factory_width_pos h)
  congr 1 <;> omega

private noncomputable def nativeResponse {n : ℕ} (v : Fin n) (L : List (Fin n))
    (X : Matrix (Reg n) (Reg n) ℂ) : MatrixMap (Fin 2) (Reg n) ℂ :=
  (hcGateDiscardChannel L).map.comp
    ((MatrixMap.conj (finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L))).comp
      ((MatrixMap.conj (hcGateFrame L)).comp (hcAttachToInput X)))

private theorem nativeResponse_apply {n : ℕ} (v : Fin n) (L : List (Fin n))
    (X : Matrix (Reg n) (Reg n) ℂ) (η : Matrix (Fin 2) (Fin 2) ℂ) :
    nativeResponse v L X η=hcNativeWordStep v L η X := by
  simp [nativeResponse,hcNativeWordStep,hcAppendMixedEnvironment,hcAttachToInput]

/-- Complete full-complex marginal of all measured paths, with no PSD,
trace-one, successful-branch, or output/error certificate input. -/
theorem hcNativeCostedCall_output_sum {n : ℕ} (v : Fin n) (L : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (trials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    ((factoryNativePaths trials).map (fun p => hcNativeCostedCallOutput v L h A p X)).sum =
      hcNativeWordStep v L (factoryNativeEnvironment h A trials) X := by
  have hs := map_list_sum (nativeResponse v L X)
    ((factoryNativePaths trials).map (FactoryNativePath.environment h A))
  simp only [List.map_map,Function.comp_def,nativeResponse_apply,
    factoryNativePaths_environment_sum h A hA trials] at hs
  exact hs.symm

end QuantumAlgorithmResearch.CouplingWarmStart
