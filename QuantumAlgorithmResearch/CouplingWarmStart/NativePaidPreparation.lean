import QuantumAlgorithmResearch.CouplingWarmStart.NativeMeasuredRun
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.PureStateMath.Reflection.Basic
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-! Paid initial preparation followed by the same measured quantum run.
The preheat keeps its actual classical fair-bit CostedLaw. Data initialization,
basis X loading, native coherent preparation and the quantum trace share the
literal source words. Host bit-time and live-slot ownership remain separate. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder ENNReal
set_option autoImplicit false

/-- Initialize all data, load the observed classical string, allocate the
actual common scratch, execute every target occurrence, ordinarily drop scratch. -/
def hcNativePaidPreparationEvents {n : ℕ} (w : ℕ) (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) : List HCNativeEvent :=
  (List.range n).map HCNativeEvent.zero ++
  (hcBasisLoadWord x).map HCNativeEvent.gate ++
  ((List.range w).map (fun i => n+i)).map HCNativeEvent.zero ++
  (hcNativeCoherentWord w Ls vs).map HCNativeEvent.gate ++
  ((List.range w).map (fun i => n+i)).map HCNativeEvent.discard

/-- The explicit zero-work injection for these same physical wires. -/
def hcNativePaidPreparationFrame {n : ℕ} (w : ℕ) : Matrix (Reg (n+w)) (Reg n) ℂ :=
  (1 : Matrix (Reg (n+w)) (Reg (n+w)) ℂ).submatrix id (hcNativeCoherentInput w)

/-- One actual sampled input branch. No normalization, projection on clean
work, or stationary-distribution input is performed. -/
noncomputable def hcNativePaidPreparationOutput {n : ℕ} (w : ℕ)
    (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) (x : Reg n) :
    Matrix (Reg n) (Reg n) ℂ :=
  let U := finiteCodeWordMatrix n (hcBasisLoadWord x)
  let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
  let F := hcNativePaidPreparationFrame (n:=n) w
  Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w)
    (W * (F * (U * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) * Uᴴ) * Fᴴ) * Wᴴ)

/-- Mix only the actual classical preheat outputs. The finite sum is the
instrument denotation; the executed sampler follows its one observed output. -/
noncomputable def hcNativePaidPreparedDensity {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u ∈ Ls v ↔ G.Adj v u) (hn : 0<n)
    (a d h r : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) •
    hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val

theorem hcNativePaidPreparedDensity_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u ∈ Ls v ↔ G.Adj v u) (hn : 0<n)
    (a d h r : ℕ) (vs : List (Fin n)) :
    hcNativePaidPreparedDensity G Ls hmem hn a d h r vs =
      hcNativeCoherentPreparedDensity G Ls hmem hn a d h r vs := by
  unfold hcNativeCoherentPreparedDensity hcNativeCoherentLoadedDensity
  rw [hcListLoadingRecord_discard]
  unfold hcNativePaidPreparedDensity hcNativePaidPreparationOutput hcListLoadedDensity
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  ext x y
  simp only [Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce,Matrix.traceRight,Matrix.reindex_apply,
    Matrix.submatrix_apply,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  rfl

private def paidBillZero : HCNativeBill := ⟨0,0,0,0,0,0,0⟩
private def paidBillThen (a b : HCNativeBill) : HCNativeBill :=
  ⟨a.gates+b.gates,a.zeros+b.zeros,a.measurements+b.measurements,a.discards+b.discards,
   a.net+b.net,min a.low (a.net+b.low),max a.high (a.net+b.high)⟩
private def paidEventBill : HCNativeEvent → HCNativeBill
  | .zero _ => ⟨0,1,0,0,1,0,1⟩
  | .gate _ => ⟨1,0,0,0,0,0,0⟩
  | .measure _ _ => ⟨0,0,1,0,0,0,0⟩
  | .discard _ => ⟨0,0,0,1,-1,-1,0⟩

private theorem paidBill_cons (e : HCNativeEvent) (es : List HCNativeEvent) :
    hcNativeBill (e::es)=paidBillThen (paidEventBill e) (hcNativeBill es) := rfl
private theorem paidBill_assoc (a b c : HCNativeBill) :
    paidBillThen (paidBillThen a b) c=paidBillThen a (paidBillThen b c) := by
  cases a; cases b; cases c
  simp only [paidBillThen,add_assoc,add_min,add_max,min_assoc,max_assoc]
private theorem paidBill_bounds (es : List HCNativeEvent) :
    (hcNativeBill es).low ≤ 0 ∧ 0 ≤ (hcNativeBill es).high := by
  cases es with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e es => rw [paidBill_cons]; cases e <;> simp [paidBillThen,paidEventBill]
private theorem paidBill_zero_left (b : HCNativeBill) (hl : b.low ≤ 0) (hh : 0 ≤ b.high) :
    paidBillThen paidBillZero b=b := by
  cases b; simp_all [paidBillThen,paidBillZero]
private theorem paidBill_append (a b : List HCNativeEvent) :
    hcNativeBill (a++b)=paidBillThen (hcNativeBill a) (hcNativeBill b) := by
  induction a with
  | nil => exact (paidBill_zero_left _ (paidBill_bounds b).1 (paidBill_bounds b).2).symm
  | cons e a ih => change paidBillThen (paidEventBill e) (hcNativeBill (a++b))=_
                   rw [ih]; exact (paidBill_assoc _ _ _).symm
private theorem paidBill_zeros (ws : List ℕ) :
    hcNativeBill (ws.map HCNativeEvent.zero)=⟨0,ws.length,0,0,ws.length,0,ws.length⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change paidBillThen (paidEventBill (.zero w)) (hcNativeBill (ws.map _))=_
                    rw [ih]; simp [paidBillThen,paidEventBill,add_comm]
private theorem paidBill_discards (ws : List ℕ) :
    hcNativeBill (ws.map HCNativeEvent.discard)=
      ⟨0,0,0,ws.length,-(ws.length : ℤ),-(ws.length : ℤ),0⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change paidBillThen (paidEventBill (.discard w)) (hcNativeBill (ws.map _))=_
                    rw [ih]; simp [paidBillThen,paidEventBill]; omega
private theorem paidBill_gates (word : List FiniteGateCode) :
    hcNativeBill (word.map HCNativeEvent.gate)=⟨word.length,0,0,0,0,0,0⟩ := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    change paidBillThen (paidEventBill (.gate g)) (hcNativeBill (word.map HCNativeEvent.gate)) = _
    rw [ih]
    simp [paidBillThen,paidEventBill,add_comm]

/-- Exact initial-phase bill, including retained system initialization. -/
theorem hcNativePaidPreparation_bill {n : ℕ} (w : ℕ) (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) :
    hcNativeBill (hcNativePaidPreparationEvents w Ls vs x)=
      ⟨(hcBasisLoadWord x).length+(hcNativeCoherentWord w Ls vs).length,
       n+w,0,w,n,0,n+w⟩ := by
  simp only [hcNativePaidPreparationEvents,paidBill_append,paidBill_zeros,
    paidBill_gates,paidBill_discards,List.length_map,List.length_range,paidBillThen]
  congr 1 <;> omega

/-- Complete quantum-side event stream, beginning with no data wires. The
classical preheat ledger remains a separate actual CostedLaw component. -/
def hcNativePaidRunEvents {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) (h : ℕ) (A : Bool → ℕ)
    (tr : List (HCNativeMeasuredChoice n)) : List HCNativeEvent :=
  hcNativePaidPreparationEvents (hcNativeCoherentWorkSize Ls vs) Ls vs x ++
    hcNativeMeasuredTraceEvents Ls h A tr

/-- Every source event is counted, with only the n output data wires retained.
The scratch peak and the subsequent quantum-call peak are not simultaneous. -/
theorem hcNativePaidRun_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) (h : ℕ) (A : Bool → ℕ)
    (tr : List (HCNativeMeasuredChoice n)) :
    let w := hcNativeCoherentWorkSize Ls vs
    let q := hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr)
    hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)=
      ⟨(hcBasisLoadWord x).length+(hcNativeCoherentWord w Ls vs).length+q.gates,
       n+w+q.zeros,q.measurements,w+q.discards,n,0,
       (n : ℤ)+max (w : ℤ) (hcNativeMeasuredTracePeak Ls h tr)⟩ := by
  dsimp only
  rw [hcNativePaidRunEvents,paidBill_append,hcNativePaidPreparation_bill,
    hcNativeMeasuredTrace_bill]
  simp only [paidBillThen]
  congr 1 <;> omega

/-- The common scratch derives from actual list lengths, not a peak input. -/
theorem hcNativePaidPreparation_work_bound {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (D : ℕ) (hD : ∀ v,(Ls v).length ≤ D) :
    hcNativeCoherentWorkSize Ls vs ≤ D-2 := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    exact max_le (Nat.sub_le_sub_right (hD v) 2) ih

/-- All repeated target occurrences execute and pay their entire native word. -/
theorem hcNativePaidPreparation_gate_bound {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (D : ℕ) (hD : ∀ v,(Ls v).length ≤ D) :
    (hcNativeCoherentWord (hcNativeCoherentWorkSize Ls vs) Ls vs).length ≤ vs.length*(32*D+19) := by
  have hc := (hcNativeCoherentWord_counts _ Ls vs (hcNativeCoherentWorkSize_sufficient Ls vs)).2
  rw [(finiteCodeCircuit_counts _ _).2] at hc
  rw [hc]
  clear hc
  have hb (v : Fin n) :
      (if (Ls v).length=0 then 1 else if (Ls v).length=1 then 19 else 32*(Ls v).length-29)
         ≤ 32*D+19 := by
    have := hD v
    split_ifs <;> omega
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul vs.length (32*D+19)]
    have ht := Nat.add_le_add (hb v) ih
    omega

/-- Whole loaded/prepared quantum-side hard bounds, not a fee certificate. -/
theorem hcNativePaidRun_resource_bound {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) (x : Reg n)
    (h : ℕ) (hh : 1 ≤ h) (A : Bool → ℕ) (S F D m : ℕ)
    (hD : ∀ v,(Ls v).length ≤ D) (tr : List (HCNativeMeasuredChoice n))
    (htr : tr ∈ hcNativeMeasuredRunPaths n hn S F m) :
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)
    b.gates ≤ n+vs.length*(32*D+19)+m*(S*Nat.clog 2 n+F*(140*h+10)+19+34*D) ∧
      b.zeros ≤ n+(D-2)+m*(S*Nat.clog 2 n+(F+1)*(2*h+2)+2*D+1) ∧
      b.measurements ≤ m*(S*Nat.clog 2 n+F) ∧
      b.discards+n=b.zeros ∧ b.net=n ∧ b.low=0 ∧
      b.high ≤ (n : ℤ)+max ((D-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*D+2)) := by
  have hq := hcNativeMeasuredRun_resource_bound hn Ls h hh A S F D m hD tr htr
  have hl := (hcBasisLoadWord_counts x).2
  rw [(finiteCodeCircuit_counts _ _).2] at hl
  have hw := hcNativePaidPreparation_work_bound Ls vs D hD
  have hg := hcNativePaidPreparation_gate_bound Ls vs D hD
  dsimp only
  rw [hcNativePaidRun_bill]
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,rfl,rfl,?_⟩
  have hp := hcNativeMeasuredTracePeak_le Ls h D hD tr
  rw [factoryNativeWidth_eq h hh] at hp
  have hw' : (hcNativeCoherentWorkSize Ls vs : ℤ) ≤ (D-2 : ℕ) := by exact_mod_cast hw
  have hp' : hcNativeMeasuredTracePeak Ls h tr ≤ max (2*h+2 : ℤ) (2*D+2) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hp
  have ht := max_le_max hw' hp'
  omega

/-- End-to-end mean output from the same actual sampled/prepared input and
complete measured quantum run. No branch is claimed individually close to Q. -/
noncomputable def hcNativePaidControllerOutput {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u ∈ Ls v ↔ G.Adj v u) (hn : 0<n)
    (u v h r m : ℕ) (vs : List (Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m
    (hcNativePaidPreparedDensity G Ls hmem hn u (u+v) h r vs)

/-- The same mean output is exactly the sum of the actual per-x,
chronological unnormalized measured branches. No sampled output is replaced
by a stationary state or by a supplied error/cost witness. -/
theorem hcNativePaidControllerOutput_branches {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u ∈ Ls v ↔ G.Adj v u) (hn : 0<n)
    (u v h r m : ℕ) (hd : 0<u+v) (vs : List (Fin n)) :
    hcNativePaidControllerOutput G Ls hmem hn u v h r m vs =
      ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn u (u+v) h r x).toReal : ℂ) •
        ((hcNativeMeasuredRunPaths n hn h (4*h) m).map (fun tr =>
          hcNativeMeasuredTraceOutput Ls h (factoryRationalThresholds u (u+v) h) tr
            (hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val))).sum := by
  change hcNativePaidControllerOutput G Ls hmem hn u v h r m vs =
    ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn u (u+v) h r x).toReal : ℂ) •
      hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m
        (hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val)
  unfold hcNativePaidControllerOutput hcNativePaidPreparedDensity
  simp_rw [hcNativeMeasuredRunOutput_eq G hn Ls hmem u v h hd m]
  rw [map_sum]
  simp only [map_smul]

theorem hcNativePaidController_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm (hcNativePaidControllerOutput G Ls hmem hn u v h k k vs-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 := by
  dsimp only
  unfold hcNativePaidControllerOutput
  rw [hcNativePaidPreparedDensity_eq]
  exact hcNativeMeasuredCoherentController_integer_budget G e Ls hmem hnd vs
    Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden hsmall

/-- Mean-state correctness and per-realized-input/quantum-trace costs share
the actual preheat source. Classical bit cost is not silently discarded or
identified with host time. These event counters exclude physical realization
of the classical preheat random-bit source. -/
theorem hcNativePaidController_state_resources {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a,G.degree a ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) (hsmall : epsNum<epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm (hcNativePaidControllerOutput G Ls hmem hn u v h k k vs-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((epsNum : ℝ)/epsDen)/32 ∧
    ∀ z ∈ (hcListPreheatRun G Ls hmem hn u (u+v) h k).support,
      z.2 ≤ k*(h*Nat.clog 2 n+h) ∧
      ∀ tr ∈ hcNativeMeasuredRunPaths n hn h (4*h) k,
      let b := hcNativeBill (hcNativePaidRunEvents Ls vs z.1.val h
        (factoryRationalThresholds u (u+v) h) tr)
      b.gates ≤ n+vs.length*(32*Δ+19)+k*(h*Nat.clog 2 n+(4*h)*(140*h+10)+19+34*Δ) ∧
        b.zeros ≤ n+(Δ-2)+k*(h*Nat.clog 2 n+(4*h+1)*(2*h+2)+2*Δ+1) ∧
        b.measurements ≤ k*(h*Nat.clog 2 n+4*h) ∧
        b.discards+n=b.zeros ∧ b.net=n ∧ b.low=0 ∧
        b.high ≤ (n : ℤ)+max ((Δ-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*Δ+2)) := by
  dsimp only
  refine ⟨hcNativePaidController_integer_budget G e Ls hmem hnd vs
    Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden hsmall,?_⟩
  intro z hz
  refine ⟨hcListPreheatRun_bit_bound G Ls hmem hn u (u+v) _ _ z hz,?_⟩
  intro tr htr
  apply hcNativePaidRun_resource_bound hn Ls vs z.1.val _ (by
    have := (hcCoherentIntegerPrecision_error n Δ u v epsNum epsDen vs.toFinset.card hnum hden).1
    omega) _ _ _ Δ _ _ tr htr
  intro a
  rw [hcNeighborList_length_eq_degree G a (Ls a) (hmem a) (hnd a)]
  exact hdeg a

/-- Fee conversion for physically generating c classical preheat fair bits
before allocating data. The outcome word is explicit. This is not a theorem
that an arbitrary bit word decodes to a specified preheat output/cost pair. -/
def hcNativePaidBitBackedEvents {n : ℕ} (c : ℕ) (bits : Reg c)
    (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) (x : Reg n)
    (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) : List HCNativeEvent :=
  hcNativeFairEvents 0 c bits ++ hcNativePaidRunEvents Ls vs x h A tr

/-- Every classical fair bit adds one H/init/measurement/discard. Since n>0,
the prefix bit bank does not raise the subsequent loaded/prepared/run peak.
Actual preheat bit-history/decoder refinement is a separate obligation. -/
theorem hcNativePaidBitBacked_bill {n : ℕ} (hn : 0<n) (c : ℕ) (bits : Reg c)
    (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) (x : Reg n)
    (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)
    hcNativeBill (hcNativePaidBitBackedEvents c bits Ls vs x h A tr)=
      ⟨c+b.gates,c+b.zeros,c+b.measurements,c+b.discards,b.net,b.low,b.high⟩ := by
  dsimp only
  rw [hcNativePaidBitBackedEvents,paidBill_append,hcNativeFairEvents_bill,hcNativePaidRun_bill]
  simp only [paidBillThen]
  have hw : 0 ≤ (hcNativeCoherentWorkSize Ls vs : ℤ) := Int.natCast_nonneg _
  have hm : (hcNativeCoherentWorkSize Ls vs : ℤ) ≤
      max (hcNativeCoherentWorkSize Ls vs : ℤ) (hcNativeMeasuredTracePeak Ls h tr) := le_max_left _ _
  split_ifs <;> congr 1 <;> omega

end QuantumAlgorithmResearch.CouplingWarmStart
