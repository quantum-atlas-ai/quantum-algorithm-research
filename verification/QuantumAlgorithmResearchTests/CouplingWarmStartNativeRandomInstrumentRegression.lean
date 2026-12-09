import QuantumAlgorithmResearch.CouplingWarmStart.NativeRandomInstrument
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder ENNReal
set_option autoImplicit false

namespace IndependentNativeRandomInstrument

-- I can include a reference, and X need not be positive, normalized, or Hermitian.
theorem actual_append_H_measure_discard {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (X : Matrix I I ℂ) :
    let H := (1 : Matrix I I ℂ) ⊗ₖ Hadamard
    let P := (1 : Matrix I I ℂ) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket b)
    Matrix.traceRight (P * (H * (X ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) * Hᴴ) * Pᴴ) =
      (1/2 : ℂ) • X :=
  hcNativeFairBitOutput_eq b X

private def referenceCoherence : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun i j => if i=(false,false) ∧ j=(true,true) then Complex.I else 0

-- A trace-zero, imaginary system/reference coherence must survive each bit outcome.
theorem imaginary_reference_coherence (b : Bool) :
    hcNativeFairBitOutput b referenceCoherence (false,false) (true,true) = Complex.I/2 := by
  rw [hcNativeFairBitOutput_eq]
  simp [referenceCoherence,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private noncomputable def bellDensity : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun i j => if i.1=i.2 ∧ j.1=j.2 then 1/2 else 0

theorem bell_coherence_preserved (b : Bool) :
    hcNativeFairBitOutput b bellDensity (false,false) (true,true) = (1/4 : ℂ) := by
  rw [hcNativeFairBitOutput_eq]
  norm_num [bellDensity,Matrix.smul_apply,smul_eq_mul]

theorem zero_bit_events_output {I : Type} [Fintype I] [DecidableEq I]
    (wire : ℕ) (X : Matrix I I ℂ) :
    hcNativeFairEvents wire 0 (ZeroStr 0) = [] ∧
      hcNativeBill (hcNativeFairEvents wire 0 (ZeroStr 0)) = (⟨0,0,0,0,0,0,0⟩ : HCNativeBill) ∧
      hcNativeFairOutput 0 (ZeroStr 0) X = X := by
  exact ⟨rfl,rfl,rfl⟩

-- MSB-first non-palindromic event fixture; a reversal would emit false first.
theorem chronological_three_bit_literal :
    hcNativeFairEvents 9 3 ![true,false,false] =
      [.zero 9,.gate (.h 9),.measure 9 true,.discard 9,
       .zero 9,.gate (.h 9),.measure 9 false,.discard 9,
       .zero 9,.gate (.h 9),.measure 9 false,.discard 9] := by
  with_unfolding_all rfl

theorem actual_msb_decode_distinguishes_reverse :
    (bitVecEquiv 3 ![true,false,false]).val = 4 ∧
      (bitVecEquiv 3 ![false,false,true]).val = 1 := by decide

theorem actual_fair_word_costed {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (bits : Reg k) (X : Matrix I I ℂ) :
    hcNativeFairOutput k bits X = ((fairBitsCosted k (bits,k)).toReal : ℂ) • X :=
  hcNativeFairOutput_costed k bits X

theorem actual_fair_word_bill (wire k : ℕ) (bits : Reg k) :
    hcNativeBill (hcNativeFairEvents wire k bits) =
      (⟨k,k,k,k,0,0,(if k=0 then 0 else 1)⟩ : HCNativeBill) :=
  hcNativeFairEvents_bill wire k bits

theorem three_bit_imaginary_branch_mass :
    hcNativeFairOutput 3 ![true,false,false] referenceCoherence (false,false) (true,true) =
      Complex.I/8 := by
  rw [hcNativeFairOutput_eq]
  norm_num [referenceCoherence,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem incorrect_bit_cost_has_zero_mass (k cost : ℕ) (bits : Reg k) (h : cost≠k) :
    fairBitsCosted k (bits,cost) = 0 := by
  rw [fair_bit_program_joint_distribution,ite_eq_right h]

theorem three_vertices_two_trials_short_paths :
    ((hcNativeSelectorPaths 3 (by decide) 2).map (fun p => (p.vertex.val,p.bitCost))) =
      [(0,2),(1,2),(2,2),(0,4),(1,4),(2,4),(0,4)] := by
  with_unfolding_all rfl

theorem singleton_zero_actual_bits :
    ((hcNativeSelectorPaths 1 (by decide) 3).map (fun p => (p.vertex.val,p.bitCost,p.events 9))) =
      [(0,0,[])] := by
  with_unfolding_all rfl

theorem power_two_zero_vs_one_trial :
    ((hcNativeSelectorPaths 4 (by decide) 0).map (fun p => (p.vertex.val,p.bitCost))) = [(0,0)] ∧
    ((hcNativeSelectorPaths 4 (by decide) 1).map (fun p => (p.vertex.val,p.bitCost))) =
      [(0,2),(1,2),(2,2),(3,2)] := by
  constructor <;> with_unfolding_all rfl

theorem generic_selector_bill {n : ℕ} (wire : ℕ) (p : HCNativeSelectorPath n) :
    hcNativeBill (p.events wire) =
      (⟨p.bitCost,p.bitCost,p.bitCost,p.bitCost,0,0,(if p.bitCost=0 then 0 else 1)⟩ : HCNativeBill) :=
  HCNativeSelectorPath.bill wire p

theorem actual_selector_budget {n : ℕ} (hn : 0<n) (L : ℕ)
    (p : HCNativeSelectorPath n) (hp : p∈hcNativeSelectorPaths n hn L) :
    p.bitCost≤L*Nat.clog 2 n :=
  HCNativeSelectorPath.bit_bound hn L p hp

theorem actual_selector_with_reference {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0<n) (L : ℕ) (i : Fin n) (X : Matrix I I ℂ) :
    ((hcNativeSelectorPaths n hn L).map
      (fun p => if p.vertex=i then p.output X else 0)).sum =
      (hcSelectorProbability n hn L i : ℂ) • X :=
  hcNativeSelectorOutput_eq n hn L i X

theorem three_vertices_fallback_imaginary_mass :
    hcNativeSelectorOutput 3 (by decide) 2 0 referenceCoherence (false,false) (true,true) =
      (3/8 : ℂ)*Complex.I := by
  rw [hcNativeSelectorOutput_eq,hcSelectorProbability_formula]
  norm_num [hcSelectorReject,referenceCoherence,Matrix.smul_apply,smul_eq_mul]

theorem three_vertices_nonzero_imaginary_mass :
    hcNativeSelectorOutput 3 (by decide) 2 1 referenceCoherence (false,false) (true,true) =
      (5/16 : ℂ)*Complex.I := by
  rw [hcNativeSelectorOutput_eq,hcSelectorProbability_formula]
  norm_num [hcSelectorReject,referenceCoherence,Matrix.smul_apply,smul_eq_mul]

theorem single_vertex_all_trials_preserve_input {I : Type} [Fintype I] [DecidableEq I]
    (L : ℕ) (X : Matrix I I ℂ) : hcNativeSelectorOutput 1 (by decide) L 0 X = X := by
  rw [hcNativeSelectorOutput_eq,hcSelectorProbability_formula]
  simp [hcSelectorReject]


theorem complete_measured_call_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : HCNativeSelectorPath n) (q : FactoryNativePath) :
    hcNativeBill (hcNativeMeasuredCallEvents Ls h A p q) =
      let d := (Ls p.vertex).length
      let zeros := p.bitCost+(q.attempts+(if q.fallsBack then 1 else 0))*factoryNativeWidth h+2*d+1
      (⟨p.bitCost+q.attempts*(factoryNativeAttemptWord h A).length+19+34*d,
        zeros,p.bitCost+q.attempts,zeros,0,0,max (factoryNativeWidth h : ℤ) (2*d+2)⟩ : HCNativeBill) :=
  hcNativeMeasuredCall_bill Ls h A p q

private theorem one_bit_asymmetric_word_length :
    (factoryNativeAttemptWord 1 (fun b => if b then 2 else 0)).length = 21 := by
  simp only [factoryNativeAttemptWord,factoryNativePrefixWord,List.length_append,
    factoryHadamardWord_length]
  rw [factoryGoodFlagWord_length 1 (by decide)]
  have hc : (factoryComparatorWord 1 (fun b => if b then 2 else 0)).length = 1 := by
    with_unfolding_all rfl
  rw [hc]
  norm_num

-- Reject 11, accept 01, then one factory failure followed by success at degree two.
theorem delayed_selector_and_factory_exact_bill :
    let Ls : Fin 3 → List (Fin 3) := ![[1],[0,2],[1]]
    let p : HCNativeSelectorPath 3 := ⟨1,[![true,true],![false,true]]⟩
    hcNativeBill (hcNativeMeasuredCallEvents Ls 1 (fun b => if b then 2 else 0) p
      (.failure .success)) = (⟨133,17,6,17,0,0,6⟩ : HCNativeBill) := by
  dsimp only
  rw [hcNativeMeasuredCall_bill,one_bit_asymmetric_word_length]
  norm_num [HCNativeSelectorPath.bitCost,FactoryNativePath.attempts,
    FactoryNativePath.fallsBack,factoryNativeWidth]

-- Both levels of finite paths are the actual selected original graph map.
theorem complete_measured_original_source {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (selectorTrials h : ℕ)
    (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (factoryTrials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    ((hcNativeSelectorPaths n hn selectorTrials).map (fun p =>
      ((factoryNativePaths factoryTrials).map (fun q =>
        hcNativeCostedCallOutput p.vertex (Ls p.vertex) h A q (p.output X))).sum)).sum =
      hcSelectedMap G hn selectorTrials (factoryEnvironment h A factoryTrials) X := by
  change hcNativeMeasuredSelectedOutput hn Ls selectorTrials h A factoryTrials X = _
  rw [hcNativeMeasuredSelectedOutput_eq hn Ls selectorTrials h A hA factoryTrials X,
    hcNativeSelectedMap_eq G hn Ls hmem selectorTrials h A hA factoryTrials]

theorem complete_measured_imaginary_input {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (selectorTrials h : ℕ)
    (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (factoryTrials : ℕ)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredSelectedOutput hn Ls selectorTrials h A factoryTrials (Complex.I • X) =
      Complex.I • hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials X := by
  rw [hcNativeMeasuredSelectedOutput_eq hn Ls selectorTrials h A hA factoryTrials (Complex.I • X)]
  exact (hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials).map_smul Complex.I X

theorem measured_one_call_original_fugacity_error {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (u v h : ℕ)
    (hu : 0<u) (hv : 0<v) (hh : 3≤h)
    (X : Matrix (Reg n) (Reg n) ℂ) (hX : X.PosSemidef) (htX : Matrix.trace X=1) :
    Matrix.traceNorm
      (hcNativeMeasuredSelectedOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) X -
       (hcPhysicalChannel G ((u : ℝ)/v)
         (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)) hn).map X)/2 ≤ 3/(2^h : ℝ) := by
  have hA := factoryRationalThresholds_le u (u+v) h (by omega) (by omega)
  rw [hcNativeMeasuredSelectedOutput_eq hn Ls h h _ hA (4*h) X,
    hcNativeSelectedMap_eq G hn Ls hmem h h _ hA (4*h)]
  exact hcSelectedFactory_error G hn u v h hu hv hh X hX htX


-- Both selector draws reject; both factory attempts fail; the extra full fallback bank is paid.
theorem all_rejections_all_failures_complete_bill :
    let Ls : Fin 3 → List (Fin 3) := ![[1],[0,2],[1]]
    let p : HCNativeSelectorPath 3 := ⟨0,[![true,true],![true,true]]⟩
    hcNativeBill (hcNativeMeasuredCallEvents Ls 1 (fun b => if b then 2 else 0) p
      (.failure (.failure .fallback))) = (⟨99,19,6,19,0,0,4⟩ : HCNativeBill) := by
  dsimp only
  rw [hcNativeMeasuredCall_bill,one_bit_asymmetric_word_length]
  norm_num [HCNativeSelectorPath.bitCost,FactoryNativePath.attempts,
    FactoryNativePath.fallsBack,factoryNativeWidth]

theorem full_actual_branch_hard_budget {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (h : ℕ) (hh : 1≤h) (A : Bool → ℕ)
    (selectorTrials factoryTrials D : ℕ) (hD : ∀ v,(Ls v).length≤D)
    (p : HCNativeSelectorPath n) (hp : p∈hcNativeSelectorPaths n hn selectorTrials)
    (q : FactoryNativePath) (hq : q∈factoryNativePaths factoryTrials) :
    let b := hcNativeBill (hcNativeMeasuredCallEvents Ls h A p q)
    b.gates ≤ selectorTrials*Nat.clog 2 n+factoryTrials*(140*h+10)+19+34*D ∧
      b.zeros ≤ selectorTrials*Nat.clog 2 n+(factoryTrials+1)*(2*h+2)+2*D+1 ∧
      b.measurements ≤ selectorTrials*Nat.clog 2 n+factoryTrials ∧
      b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧ b.high ≤ max (2*h+2 : ℤ) (2*D+2) :=
  hcNativeMeasuredCall_resource_bound hn Ls h hh A selectorTrials factoryTrials D hD p hp q hq


theorem complete_actual_graph_channel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (u v h : ℕ) (hd : 0<u+v)
    (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredSelectedOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) X =
      (hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd).map X :=
  hcNativeMeasuredSelectedOutput_channel G hn Ls hmem u v h hd X


#print axioms actual_append_H_measure_discard
#print axioms imaginary_reference_coherence
#print axioms bell_coherence_preserved
#print axioms zero_bit_events_output
#print axioms chronological_three_bit_literal
#print axioms actual_msb_decode_distinguishes_reverse
#print axioms actual_fair_word_costed
#print axioms actual_fair_word_bill
#print axioms three_bit_imaginary_branch_mass
#print axioms incorrect_bit_cost_has_zero_mass
#print axioms three_vertices_two_trials_short_paths
#print axioms singleton_zero_actual_bits
#print axioms power_two_zero_vs_one_trial
#print axioms generic_selector_bill
#print axioms actual_selector_budget
#print axioms actual_selector_with_reference
#print axioms three_vertices_fallback_imaginary_mass
#print axioms three_vertices_nonzero_imaginary_mass
#print axioms single_vertex_all_trials_preserve_input
#print axioms complete_measured_call_bill
#print axioms delayed_selector_and_factory_exact_bill
#print axioms complete_measured_original_source
#print axioms complete_measured_imaginary_input
#print axioms measured_one_call_original_fugacity_error
#print axioms all_rejections_all_failures_complete_bill
#print axioms full_actual_branch_hard_budget
#print axioms complete_actual_graph_channel
end IndependentNativeRandomInstrument
