import QuantumAlgorithmResearch.CouplingWarmStart.NativePaidPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.Reflection.Basic
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.TensorRegisters.RegisterModel
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
namespace IndependentNativePaidPreparation

-- The full initialized-data/native-word/ordinary-work-trace source is visible.
theorem literal_initialized_source {n : ℕ} (w : ℕ) (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) :
    hcNativePaidPreparationOutput w Ls vs x =
      let U := finiteCodeWordMatrix n (hcBasisLoadWord x)
      let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
      let F : Matrix (Reg (n+w)) (Reg n) ℂ :=
        (1 : Matrix (Reg (n+w)) (Reg (n+w)) ℂ).submatrix id (hcNativeCoherentInput w)
      Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w)
        (W * (F * (U * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) * Uᴴ) * Fᴴ) * Wᴴ) := rfl

theorem empty_stages_still_initialize :
    hcNativePaidRunEvents (n:=1) (fun _ => []) [] (ZeroStr 1) 1 (fun _ => 0) [] = [.zero 0] ∧
      hcNativeBill (hcNativePaidRunEvents (n:=1) (fun _ => []) [] (ZeroStr 1) 1 (fun _ => 0) []) =
        (⟨0,1,0,0,1,0,1⟩ : HCNativeBill) := by
  constructor <;> with_unfolding_all rfl

-- Vertex 0 is Python integer bit 0, unlike the selector MSB-first decoder.
theorem nonpalindromic_loaded_data :
    hcNativePaidPreparationEvents (n:=3) 0 (fun _ => []) [] (![true,false,false] : Reg 3) =
      [.zero 0,.zero 1,.zero 2,.gate (.x 0)] := by
  with_unfolding_all rfl

theorem repeated_H_is_paid :
    hcNativePaidPreparationEvents (n:=1) 0 (fun _ => []) [0,0] (ZeroStr 1) =
      [.zero 0,.gate (.h 0),.gate (.h 0)] ∧
      hcNativeBill (hcNativePaidPreparationEvents (n:=1) 0 (fun _ => []) [0,0] (ZeroStr 1)) =
        (⟨2,1,0,0,1,0,1⟩ : HCNativeBill) := by
  constructor <;> with_unfolding_all rfl

theorem degree_three_shared_work_paid :
    let Ls : Fin 4 → List (Fin 4) := ![[3,1,2],[0],[0],[0]]
    hcNativeCoherentWorkSize Ls [0,0]=1 ∧
      hcNativeBill (hcNativePaidPreparationEvents 1 Ls [0,0] (ZeroStr 4)) =
        (⟨134,5,0,1,4,0,5⟩ : HCNativeBill) := by
  dsimp only
  constructor
  · decide
  · rw [hcNativePaidPreparation_bill]
    have hg : (hcNativeCoherentWord 1 (![ [3,1,2],[0],[0],[0] ] : Fin 4 → List (Fin 4)) [0,0]).length=134 := by
      with_unfolding_all rfl
    rw [hg]
    have hl : (hcBasisLoadWord (ZeroStr 4)).length=0 := by with_unfolding_all rfl
    rw [hl]
    norm_num

theorem actual_finite_mixture {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (hn : 0<n)
    (a d h r : ℕ) (vs : List (Fin n)) :
    (∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) •
      hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val) =
        hcNativeCoherentPreparedDensity G Ls hmem hn a d h r vs :=
  hcNativePaidPreparedDensity_eq G Ls hmem hn a d h r vs

theorem exact_retained_system_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (vs : List (Fin n)) (x : Reg n) (h : ℕ) (A : Bool → ℕ)
    (tr : List (HCNativeMeasuredChoice n)) :
    let w := hcNativeCoherentWorkSize Ls vs
    let q := hcNativeBill (hcNativeMeasuredTraceEvents Ls h A tr)
    hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr) =
      ⟨(hcBasisLoadWord x).length+(hcNativeCoherentWord w Ls vs).length+q.gates,
       n+w+q.zeros,q.measurements,w+q.discards,n,0,
       (n : ℤ)+max (w : ℤ) (hcNativeMeasuredTracePeak Ls h tr)⟩ :=
  hcNativePaidRun_bill Ls vs x h A tr

-- No stationary/fidelity/warmness/load certificate enters the actual mean.
theorem actual_mean_is_original_run {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (hn : 0<n)
    (u v h r m : ℕ) (vs : List (Fin n)) :
    hcNativePaidControllerOutput G Ls hmem hn u v h r m vs =
      hcNativeMeasuredRunOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) m
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h r vs) := by
  rw [hcNativePaidControllerOutput,hcNativePaidPreparedDensity_eq]

theorem actual_positive_slack_integer_endpoint {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a,a∈Ls v ↔ G.Adj v a)
    (hnd : ∀ v,(Ls v).Nodup) (vs : List (Fin n))
    (Δ u v a b : ℕ) (hdeg : ∀ j,G.degree j≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hs : Δ*u<u+v)
    (ha : 0<a) (hb : 0<b) (hab : a<b) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v a b s
    let h := hcCoherentIntegerPrecision n Δ u v a b s
    Matrix.traceNorm (hcNativeMeasuredRunOutput hn Ls h h
      (factoryRationalThresholds u (u+v) h) (4*h) k
      (∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn u (u+v) h k x).toReal : ℂ) •
        hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val) -
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 15*((a : ℝ)/b)/32 :=
  hcNativePaidController_integer_budget G e Ls hmem hnd vs Δ u v a b hdeg hn hu hv hs ha hb hab


theorem actual_unnormalized_branch_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (hn : 0<n)
    (u v h r m : ℕ) (hd : 0<u+v) (vs : List (Fin n)) :
    hcNativePaidControllerOutput G Ls hmem hn u v h r m vs =
      ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn u (u+v) h r x).toReal : ℂ) •
        ((hcNativeMeasuredRunPaths n hn h (4*h) m).map (fun tr =>
          hcNativeMeasuredTraceOutput Ls h (factoryRationalThresholds u (u+v) h) tr
            (hcNativePaidPreparationOutput (hcNativeCoherentWorkSize Ls vs) Ls vs x.val))).sum :=
  hcNativePaidControllerOutput_branches G Ls hmem hn u v h r m hd vs

-- Arbitrary explicit bits give only a fee conversion, not a decoder witness.
theorem physical_classical_bits_pay_all_four {n : ℕ} (hn : 0<n)
    (c : ℕ) (bits : Reg c) (Ls : Fin n → List (Fin n)) (vs : List (Fin n))
    (x : Reg n) (h : ℕ) (A : Bool → ℕ) (tr : List (HCNativeMeasuredChoice n)) :
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)
    hcNativeBill (hcNativeFairEvents 0 c bits ++ hcNativePaidRunEvents Ls vs x h A tr) =
      ⟨c+b.gates,c+b.zeros,c+b.measurements,c+b.discards,b.net,b.low,b.high⟩ :=
  hcNativePaidBitBacked_bill hn c bits Ls vs x h A tr

theorem literal_prefix_retains_one_system :
    hcNativeBill (hcNativePaidBitBackedEvents (n:=1) 3 (![true,false,true] : Reg 3)
      (fun _ => []) [] (ZeroStr 1) 1 (fun _ => 0) []) =
        (⟨3,4,3,3,1,0,1⟩ : HCNativeBill) := by
  rw [hcNativePaidBitBacked_bill (by decide)]
  have he := empty_stages_still_initialize.2
  rw [he]
  rfl

theorem actual_path_hard_bounds {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (vs : List (Fin n)) (x : Reg n)
    (h : ℕ) (hh : 1 ≤ h) (A : Bool → ℕ) (S F D m : ℕ)
    (hD : ∀ v,(Ls v).length ≤ D) (tr : List (HCNativeMeasuredChoice n))
    (htr : tr ∈ hcNativeMeasuredRunPaths n hn S F m) :
    let b := hcNativeBill (hcNativePaidRunEvents Ls vs x h A tr)
    b.gates ≤ n+vs.length*(32*D+19)+m*(S*Nat.clog 2 n+F*(140*h+10)+19+34*D) ∧
      b.zeros ≤ n+(D-2)+m*(S*Nat.clog 2 n+(F+1)*(2*h+2)+2*D+1) ∧
      b.measurements ≤ m*(S*Nat.clog 2 n+F) ∧
      b.discards+n=b.zeros ∧ b.net=n ∧ b.low=0 ∧
      b.high ≤ (n : ℤ)+max ((D-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*D+2)) :=
  hcNativePaidRun_resource_bound hn Ls vs x h hh A S F D m hD tr htr

theorem unconditional_mean_and_supported_path_resources {n N : ℕ}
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
        b.high ≤ (n : ℤ)+max ((Δ-2 : ℕ) : ℤ) (max (2*h+2 : ℤ) (2*Δ+2)) :=
  hcNativePaidController_state_resources G e Ls hmem hnd vs Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden hsmall

theorem actual_loaded_one_density : hcNativePaidPreparationOutput (n:=1) 0 (fun _ => []) [] (fun _ => true) =
    outerProduct (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => true)) := by
  unfold hcNativePaidPreparationOutput
  dsimp only
  rw [hcBasisLoadWord_density]
  simp only [hcNativeCoherentWord,List.flatMap_nil,finiteCodeWordMatrix]
  ext i j
  simp [Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce,Matrix.traceRight,hcNativePaidPreparationFrame,
    Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.mul_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket]
  simp [Matrix.one_apply,hcNativeCoherentInput]
  have hempty (a b : Reg 0) : a=b ↔ True := ⟨fun _ => trivial,fun _ => Subsingleton.elim _ _⟩
  simp only [hempty,and_true]
  simp only [eq_comm]

end IndependentNativePaidPreparation

#print axioms IndependentNativePaidPreparation.literal_initialized_source
#print axioms IndependentNativePaidPreparation.empty_stages_still_initialize
#print axioms IndependentNativePaidPreparation.nonpalindromic_loaded_data
#print axioms IndependentNativePaidPreparation.repeated_H_is_paid
#print axioms IndependentNativePaidPreparation.degree_three_shared_work_paid
#print axioms IndependentNativePaidPreparation.actual_finite_mixture
#print axioms IndependentNativePaidPreparation.exact_retained_system_bill
#print axioms IndependentNativePaidPreparation.actual_mean_is_original_run
#print axioms IndependentNativePaidPreparation.actual_positive_slack_integer_endpoint
#print axioms IndependentNativePaidPreparation.actual_unnormalized_branch_sum
#print axioms IndependentNativePaidPreparation.physical_classical_bits_pay_all_four
#print axioms IndependentNativePaidPreparation.literal_prefix_retains_one_system
#print axioms IndependentNativePaidPreparation.actual_path_hard_bounds
#print axioms IndependentNativePaidPreparation.unconditional_mean_and_supported_path_resources
#print axioms IndependentNativePaidPreparation.actual_loaded_one_density
