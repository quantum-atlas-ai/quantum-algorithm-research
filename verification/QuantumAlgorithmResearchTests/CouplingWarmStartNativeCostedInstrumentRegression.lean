import QuantumAlgorithmResearch.CouplingWarmStart.NativeCostedInstrument
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.InstrumentCore.PovmBridge

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

namespace IndependentNativeCostedInstrument

theorem zero_budget_paths : factoryNativePaths 0 = [.fallback] := rfl

theorem two_attempt_paths : factoryNativePaths 2 =
    [.success, .failure .success, .failure (.failure .fallback)] := rfl

theorem fallback_literal : factoryNativeFallbackEvents 1 =
    [.zero 0,.zero 1,.zero 2,.zero 3,.discard 1,.discard 2,.discard 3] := by
  with_unfolding_all rfl

-- h=0 is only the mathematical extension: its actual width is three, not 2h+2.
theorem zero_height_actual_width : hcNativeBill (factoryNativeFallbackEvents 0) =
    (⟨0,3,0,2,1,0,3⟩ : HCNativeBill) := by decide

private theorem asymmetric_one_bit_word_length :
    (factoryNativeAttemptWord 1 (fun b => if b then 2 else 0)).length = 21 := by
  simp only [factoryNativeAttemptWord,factoryNativePrefixWord,List.length_append,
    factoryHadamardWord_length]
  rw [factoryGoodFlagWord_length 1 (by decide)]
  have hc : (factoryComparatorWord 1 (fun b => if b then 2 else 0)).length = 1 := by
    with_unfolding_all rfl
  rw [hc]
  norm_num

theorem failed_then_success_bill :
    hcNativeBill ((FactoryNativePath.failure .success).events 1 (fun b => if b then 2 else 0)) =
      (⟨42,8,2,7,1,0,4⟩ : HCNativeBill) := by
  rw [FactoryNativePath.bill,asymmetric_one_bit_word_length]
  norm_num [FactoryNativePath.attempts,FactoryNativePath.fallsBack,factoryNativeWidth]

theorem two_failures_fallback_bill :
    hcNativeBill ((FactoryNativePath.failure (.failure .fallback)).events 1
      (fun b => if b then 2 else 0)) =
      (⟨42,12,2,11,1,0,4⟩ : HCNativeBill) := by
  rw [FactoryNativePath.bill,asymmetric_one_bit_word_length]
  norm_num [FactoryNativePath.attempts,FactoryNativePath.fallsBack,factoryNativeWidth]

-- The bill computes signed prefix extrema; it is not an ownership certificate.
theorem signed_prefix_loss : hcNativeBill [.discard 9,.zero 9] =
    (⟨0,1,0,1,0,-1,0⟩ : HCNativeBill) := by decide

theorem all_physical_zero_source (h : ℕ) (A : Bool → ℕ) :
    let U := finiteCodeWordMatrix (factoryNativeWidth h) (factoryNativeAttemptWord h A)
    U * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (factoryNativeWidth h))) * Uᴴ =
      factoryNativeAttemptRun h A (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) :=
  factoryNativeFreshMatrix_eq h A

theorem generic_actual_bill (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath) :
    hcNativeBill (p.events h A) =
      let zeros := (p.attempts+(if p.fallsBack then 1 else 0))*factoryNativeWidth h
      (⟨p.attempts*(factoryNativeAttemptWord h A).length,zeros,p.attempts,
        zeros-1,1,0,factoryNativeWidth h⟩ : HCNativeBill) :=
  FactoryNativePath.bill h A p

theorem generic_hard_branch_bound (h : ℕ) (A : Bool → ℕ) (hh : 1≤h)
    (L : ℕ) (p : FactoryNativePath) (hp : p∈factoryNativePaths L) :
    let b := hcNativeBill (p.events h A)
    b.gates≤L*(140*h+10) ∧ b.zeros≤(L+1)*(2*h+2) ∧ b.measurements≤L ∧
      b.discards=b.zeros-1 ∧ b.net=1 ∧ b.low=0 ∧ b.high=2*h+2 :=
  FactoryNativePath.resource_bound h A hh L p hp

theorem actual_unnormalized_sum (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (L : ℕ) :
    ((factoryNativePaths L).map (FactoryNativePath.output h A)).sum =
      factoryNativeRetry h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) :=
  factoryNativePaths_output_sum h A hA L

theorem full_relabel_sum (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (L : ℕ) :
    ((factoryNativePaths L).map (fun p =>
      (p.output h A).submatrix boolEquivFin2.symm boolEquivFin2.symm)).sum =
      factoryNativeEnvironment h A L :=
  factoryNativePaths_environment_sum h A hA L

theorem each_branch_positive_including_zero (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (p : FactoryNativePath) : (p.output h A).PosSemidef :=
  FactoryNativePath.output_pos h A hA p

theorem fallback_actual_state (h : ℕ) (A : Bool → ℕ) :
    FactoryNativePath.fallback.output h A = outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := rfl


-- A zero-weight success path still exists and receives its complete native bill.
theorem zero_mass_success_retained :
    FactoryNativePath.success.output 1 (fun _ => 0) = 0 ∧
      (hcNativeBill (FactoryNativePath.success.events 1 (fun _ => 0))).measurements = 1 := by
  constructor
  · change factoryNativeMeasureKeepLabel 1 true (factoryNativeFreshMatrix 1 (fun _ => 0)) = 0
    rw [factoryNativeFreshMatrix_eq, factoryNativeAttempt_success 1 _ (by intro b; norm_num)]
    have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct
      (factoryAttemptGate 1 (fun _ => 0)) (Qatlib.Foundations.PureStateMath.Ket (factoryZero 1))
    change _ = outerProduct (factoryAttemptState 1 (fun _ => 0)) at he
    rw [he]
    change factorySuccessDensity 1 (fun _ => 0) = 0
    ext b c
    rw [factorySuccessDensity_coefficient 1 _ (by intro b; norm_num)]
    norm_num [Matrix.smul_apply,outerProduct]
  · rw [FactoryNativePath.bill]
    rfl

-- Two nonzero label amplitudes remain coherent in the successful instrument.
theorem full_threshold_coherent_success :
    FactoryNativePath.success.output 1 (fun _ => 2) false true = (1/2 : ℂ) := by
  change factoryNativeMeasureKeepLabel 1 true (factoryNativeFreshMatrix 1 (fun _ => 2)) false true = _
  rw [factoryNativeFreshMatrix_eq, factoryNativeAttempt_success 1 _ (by intro b; norm_num)]
  have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct
    (factoryAttemptGate 1 (fun _ => 2)) (Qatlib.Foundations.PureStateMath.Ket (factoryZero 1))
  change _ = outerProduct (factoryAttemptState 1 (fun _ => 2)) at he
  rw [he]
  change factorySuccessDensity 1 (fun _ => 2) false true = _
  rw [factorySuccessDensity_coefficient 1 _ (by intro b; norm_num)]
  norm_num [Matrix.smul_apply,outerProduct,map_ofNat]

-- The second success carries the failure's Born weight, not a normalized state.
theorem delayed_success_retains_failure_mass :
    (FactoryNativePath.failure .success).output 3 (fun b => if b then 3 else 7)
      false true = (735/8192 : ℂ) := by
  let A : Bool → ℕ := fun b => if b then 3 else 7
  have hA : ∀ b,A b≤2^3 := by intro b; cases b <;> norm_num [A]
  have hs : FactoryNativePath.success.output 3 A = factorySuccessDensity 3 A := by
    change factoryNativeMeasureKeepLabel 3 true (factoryNativeFreshMatrix 3 A) = _
    rw [factoryNativeFreshMatrix_eq,factoryNativeAttempt_success 3 A hA]
    have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (factoryAttemptGate 3 A) (Qatlib.Foundations.PureStateMath.Ket (factoryZero 3))
    change _ = outerProduct (factoryAttemptState 3 A) at he
    rw [he]
    rfl
  have hf : Matrix.trace (factoryNativeGoodProjector 3 false * factoryNativeFreshMatrix 3 A *
      (factoryNativeGoodProjector 3 false)ᴴ) = (35/64 : ℂ) := by
    rw [factoryNativeFreshMatrix_eq,factoryNativeAttempt_failure_trace 3 A hA]
    have he := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct (factoryAttemptGate 3 A) (Qatlib.Foundations.PureStateMath.Ket (factoryZero 3))
    change _ = outerProduct (factoryAttemptState 3 A) at he
    rw [he,factoryFailureBranch_trace,factorySuccessMass_formula 3 A hA]
    norm_num [A]
  change (Matrix.trace (factoryNativeGoodProjector 3 false * factoryNativeFreshMatrix 3 A *
    (factoryNativeGoodProjector 3 false)ᴴ) • FactoryNativePath.success.output 3 A) false true = _
  rw [hf,hs,factorySuccessDensity_coefficient 3 A hA]
  norm_num [Matrix.smul_apply,outerProduct,A,map_ofNat]


-- The factory bank begins after all caller data wires; fallback release precedes control init.
theorem graph_bank_offset_literal :
    (hcNativeCostedCallEvents (0 : Fin 2) [1] 1 (fun _ => 0) .fallback).take 7 =
      [.zero 2,.zero 3,.zero 4,.zero 5,.discard 3,.discard 4,.discard 5] := by
  with_unfolding_all rfl

theorem graph_work_dominates_factory_peak :
    hcNativeBill (hcNativeCostedCallEvents (0 : Fin 4) [1,2,3] 1 (fun _ => 0) .fallback) =
      (⟨121,11,0,11,0,0,8⟩ : HCNativeBill) := by
  rw [hcNativeCostedCall_bill]
  norm_num [FactoryNativePath.attempts,FactoryNativePath.fallsBack,factoryNativeWidth]

theorem generic_same_call_bill {n : ℕ} (v : Fin n) (Ls : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : FactoryNativePath) :
    hcNativeBill (hcNativeCostedCallEvents v Ls h A p) =
      let zeros := (p.attempts+(if p.fallsBack then 1 else 0))*factoryNativeWidth h+2*Ls.length+1
      (⟨p.attempts*(factoryNativeAttemptWord h A).length+19+34*Ls.length,
        zeros,p.attempts,zeros,0,0,max (factoryNativeWidth h : ℤ) (2*Ls.length+2)⟩ : HCNativeBill) :=
  hcNativeCostedCall_bill v Ls h A p

-- This consumes the actual full complex matrix, with no positivity or trace-one input.
theorem original_graph_call_full_complex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (Ls : List (Fin n))
    (hmem : ∀ w,w∈Ls ↔ G.Adj v w) (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (trials : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    ((factoryNativePaths trials).map (fun p => hcNativeCostedCallOutput v Ls h A p X)).sum =
      hcMixedEnvironmentStep G v (factoryNativeEnvironment h A trials) X := by
  rw [hcNativeCostedCall_output_sum v Ls h A hA trials X,
    hcNativeWordStep_eq G v Ls hmem]

-- An explicitly imaginary input scales the same unconditional graph output.
theorem imaginary_input_call {n : ℕ} (v : Fin n) (Ls : List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (trials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    ((factoryNativePaths trials).map
      (fun p => hcNativeCostedCallOutput v Ls h A p (Complex.I • X))).sum =
      Complex.I • hcNativeWordStep v Ls (factoryNativeEnvironment h A trials) X := by
  rw [hcNativeCostedCall_output_sum v Ls h A hA trials (Complex.I • X)]
  exact (hcNativeWordStep v Ls (factoryNativeEnvironment h A trials)).map_smul Complex.I X


#print axioms zero_budget_paths
#print axioms two_attempt_paths
#print axioms fallback_literal
#print axioms zero_height_actual_width
#print axioms failed_then_success_bill
#print axioms two_failures_fallback_bill
#print axioms signed_prefix_loss
#print axioms all_physical_zero_source
#print axioms generic_actual_bill
#print axioms generic_hard_branch_bound
#print axioms actual_unnormalized_sum
#print axioms full_relabel_sum
#print axioms each_branch_positive_including_zero
#print axioms fallback_actual_state
#print axioms zero_mass_success_retained
#print axioms full_threshold_coherent_success
#print axioms delayed_success_retains_failure_mass
#print axioms graph_bank_offset_literal
#print axioms graph_work_dominates_factory_peak
#print axioms generic_same_call_bill
#print axioms original_graph_call_full_complex
#print axioms imaginary_input_call
end IndependentNativeCostedInstrument
