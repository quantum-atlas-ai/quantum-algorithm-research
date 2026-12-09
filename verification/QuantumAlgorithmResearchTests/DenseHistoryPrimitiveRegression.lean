import QuantumAlgorithmResearch.DenseHistory.WireReset
import QuantumAlgorithmResearch.DenseHistory.IntegerAccumulation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.SampleBudget
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open QuantumAlgorithmResearch.DenseHistory
open scoped Matrix ComplexOrder

example : wireResetProgram 0 = .halt true := rfl
example (n : ℕ) : observedWellFormed (wireResetProgram n) := wire_reset_wellFormed n
example (n : ℕ) : observedLeafCount (wireResetProgram n)=2^n := wire_reset_leaf_count n
example (n : ℕ) (i : Fin (observedLeafCount (wireResetProgram n))) :
    let l := observedLeaf 1 (wireResetProgram n) i
    l.accepted=true ∧ l.queries=0 ∧ l.measurements=n ∧ l.gates≤n := wire_reset_leaf_counts n i
example (n : ℕ) (j : Fin n) (b : Fin 2) :
    Projector (Finset.univ.filter (fun i=>wireResetLabel n j i=b)) =
      tensorPauliWireGate n j (Projector {b}) := wire_reset_measure_local n j b
example (n : ℕ) (j : Fin n) (x y : Reg n) :
    wireResetX n j (bitVecEquiv n x) (bitVecEquiv n y) =
      if ∀k,k≠j→x k=y k then PauliX (x j) (y j) else 0 := wire_reset_x_support n j x y
example (n : ℕ) (A : Operator (2^n)) :
    wireResetMap n A=resetMap (wireResetZero n) A := wire_reset_map_eq n A
example (n R : ℕ) (σ : Matrix (Fin (2^n)×Fin R) (Fin (2^n)×Fin R) ℂ) :
    tensorLeft (wireResetMap n) σ = TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero n)))
      (Matrix.traceLeft σ) := wire_reset_reference_eq n R σ

private def regressionIntegerTable : ClearedLocalTable :=
  ⟨8,(1,2),(3,4),(5,6),(7,8)⟩
private def regressionIntegerRecords : Fin 3→CachedRecord :=
  ![(false,(false,(false,false))),(true,(false,(false,false))),(true,(true,(false,false)))]
example : (integerGroupSum regressionIntegerTable regressionIntegerRecords).value=2 := by decide +kernel
example : (integerGroupSum regressionIntegerTable regressionIntegerRecords).negations=3 := by decide +kernel
example (q : ℕ) (x : ℚ) : (dyadicFloor q x).den ∣ 2^q := dyadic_floor_den_dvd q x
example (t : ClearedLocalTable) (L : ℕ) (ω : Fin L→CachedRecord) :
    let z := integerGroupSum t ω
    z.value=∑i,integerCachedScore t (ω i) ∧ z.reads=L ∧ z.scoreAdds=L ∧ z.accumulatorAdds=L ∧
    z.negations=∑i,((ω i).1.toNat+(ω i).2.1.toNat) := integer_group_spec t L ω
example (t : ClearedLocalTable) (L k : ℕ) (ω : Fin L→CachedRecord) (hk : k≤L) :
    (integerGroupPrefix t ω k hk).value.natAbs.size≤(clearedMagnitude t).size+L.size+2 :=
  integer_group_prefix_size t L k ω hk
example (t : ClearedLocalTable) (L M : ℕ) (ω : Fin M→Fin L→CachedRecord) :
    let z := integerGroups t L M ω
    z.sumsRev=(List.ofFn (fun j=>(integerGroupSum t (ω j)).value)).reverse ∧
    z.sumsRev.length=M ∧ z.groups=M ∧ z.reads=M*L ∧ z.scoreAdds=M*L ∧
    z.accumulatorAdds=M*L ∧ z.negations≤2*(M*L) := integer_groups_spec t L M ω
example (t : ClearedLocalTable) (L radius : ℕ) (ω : Fin (2*radius+1)→Fin L→CachedRecord) :
    let a := qSelect ((integerGroups t L (2*radius+1) ω).sumsRev.map (fun v : ℤ=>(v:ℚ))) radius
    a.1.den=1 ∧ (a.1.num:ℚ)=a.1 := integer_selection_domain t L radius ω
example (t : ClearedLocalTable) (L radius : ℕ) (ω : Fin (2*radius+1)→Fin L→CachedRecord) :
    (integerGroupSelection t L radius ω).2≤10000*(2*radius+1) ∧
    (integerGroupSelection t L radius ω).1.natAbs.size≤(clearedMagnitude t).size+L.size+2 :=
  ⟨integer_selection_comparisons t L radius ω,integer_selection_size t L radius ω⟩
example (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2*radius+1)→Fin L→CachedRecord) (hL : 0<L) :
    clearedLocalEstimate h l r T Δ τ L radius ω =
      (rationalPauliMedian (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ)) L radius ω).1 :=
  cleared_local_estimate_eq h l r T Δ τ L radius ω hL
example (h l r T Δ τ : ℚ) (L radius : ℕ) (ω : Fin (2*radius+1)→Fin L→CachedRecord) :
    (clearedLocalEstimate h l r T Δ τ L radius ω).den ∣ L*2^(coefficientOutputBits τ) :=
  cleared_estimate_den_dvd h l r T Δ τ L radius ω
example (h l r T τ : ℚ) (hcheck : checkLocalFieldGap h l r=true) (hτ : 0<τ) :
    let Δ := localFieldGap h l r
    let q := coefficientOutputBits τ
    (clearedMagnitude (buildClearedLocalTable h l r T Δ τ)).size≤q+phaseScale (1/Δ+2*τ)+1 :=
  cleared_gap_magnitude_size h l r T τ hcheck hτ
example (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2*radius+1)→Fin L→CachedRecord) (hL : 0<L) :
    (clearedLocalEstimate h l r T Δ τ L radius ω).den.size≤L.size+coefficientOutputBits τ+1 ∧
    (clearedLocalEstimate h l r T Δ τ L radius ω).num.natAbs.size≤
      (clearedMagnitude (buildClearedLocalTable h l r T Δ τ)).size+L.size+2 :=
  ⟨cleared_estimate_den_size h l r T Δ τ L radius ω hL,
   cleared_estimate_num_size h l r T Δ τ L radius ω hL⟩

example {m : ℕ} (q : Fin (m + 1))
    (h : Fin (m + 3) → ℚ) (J : Fin (m + 2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m + 3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hε : 0 < ε) (hη : 0 < η)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤
      (ε : ℝ) / (16 * (min |(T : ℝ)|
        (1 / (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) : ℝ)) + (ε : ℝ) / 4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ (ε / 8) ε) → CachedRecord =>
        (ε : ℝ) < |(clearedIntegerChainEstimate q h J T (ε / 8) ε η ω : ℝ) -
          chainIntegral q (fun i => (h i : ℝ)) (fun e => (J e : ℝ)) ψ (T : ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ (ε / 8) ε) (readoutGroupCount η) ω A) ≤
        (η : ℝ) :=
  cleared_sequential_chain_epsilon q h J ψ φ hψ hφ zero B hB hprepare A hA T ε η hcheck hε hη hfidelity
