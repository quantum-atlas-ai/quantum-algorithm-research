import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceLaw
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReferenceMass
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Exact failure factor of the actual fine-label initialized reference.
The primary factor is defined using every fair/reset/fine branch on one
fixed mathematical density. Factoring reset proves independence from that
density and an exact q^cap formula, without normalizing failure leaves or
equating fine and coarse failure states. Execution is a separate obligation.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceSuccess
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ComplexOrder

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps
  NativeWord.expectedOutput NativeInitialized.emittedSteps rationalLocalGeneratedRun Matrix.trace

def seedDensity (n : ℕ) : Operator (HybridController.Dimension n) :=
  outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero (localPhysicalQubits n)))

theorem seed_density (n : ℕ) : IsDensityOperator (seedDensity n) :=
  outerProduct_density (normalized_ket _)

def failureFunctional (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (X : Operator (HybridController.Dimension n)) : ℂ :=
  ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
    ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
      if FineLabel.accept z then 0 else
        Matrix.trace (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B
          (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z X)

/-- A scalar defined from the true four-label/reset/fair sum. The seed is a
mathematical test density, not a source preparation executed for free. -/
def qComplex (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) : ℂ :=
  failureFunctional A Ω T E Z n p q i₀ B (seedDensity n)

private def kernelTrace (A Ω T E : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (r : ℕ) (z : FineLabel.Outcome) : ℂ :=
  Matrix.trace ((FineLabel.instrument n).branch z
    (outerProduct (relabelState (localPhysicalFinCode n)
      (rationalLocalGeneratedRun n p q B A.value Ω.value T.value E.value i₀ r))))

private def kernelScalar (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) : ℂ :=
  ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),∑ z : FineLabel.Outcome,
    if FineLabel.accept z then 0 else
      (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1))*
        kernelTrace A Ω T E n p q i₀ B
          (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val z

theorem branch_trace_factor (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ) (κ : LocalResetLeaf n)
    (z : FineLabel.Outcome) (X : Operator (HybridController.Dimension n)) :
    Matrix.trace (NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X) =
      Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ X)*
        kernelTrace A Ω T E n p q i₀ B r z := by
  have hb := NativeInitialized.instrument_factored n p q B A.value Ω.value T.value E.value i₀ hB r κ z X
  rw [NativeInitialized.instrument_actual A Ω T E Z ha haw] at hb
  simpa only [Matrix.trace_smul,smul_eq_mul,kernelTrace] using congrArg Matrix.trace hb

private theorem branch_trace_sum (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ)
    (z : FineLabel.Outcome) (X : Operator (HybridController.Dimension n)) :
    (∑ κ : LocalResetLeaf n,
      Matrix.trace (NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X)) =
      Matrix.trace X*kernelTrace A Ω T E n p q i₀ B r z := by
  simp_rw [branch_trace_factor A Ω T E Z ha haw n p q i₀ B hB]
  rw [←Finset.sum_mul]
  have ht := (wireResetInstrument (localPhysicalQubits n)).total X
  have ht' : (∑ κ : LocalResetLeaf n,
      Matrix.trace ((wireResetInstrument (localPhysicalQubits n)).branch κ X))=Matrix.trace X := by
    simpa only [Matrix.trace_sum] using ht
  rw [ht']

private theorem failure_factor_kernel (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    failureFunctional A Ω T E Z n p q i₀ B X =
      kernelScalar A Ω T E Z n p q i₀ B*Matrix.trace X := by
  unfold failureFunctional
  calc
    _ = ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
        ∑ z : FineLabel.Outcome,∑ κ : LocalResetLeaf n,
          if FineLabel.accept z then 0 else
            Matrix.trace (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B
              (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z X) := by
      apply Finset.sum_congr rfl
      intro bits _
      exact Finset.sum_comm
    _ = ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),∑ z : FineLabel.Outcome,
        if FineLabel.accept z then 0 else
          (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1))*
            (Matrix.trace X*kernelTrace A Ω T E n p q i₀ B
              (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val z) := by
      apply Finset.sum_congr rfl
      intro bits _
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : FineLabel.accept z
      · simp only [if_pos hz,Finset.sum_const_zero]
      · simp only [if_neg hz,ReferenceMass.trialQuantum,Matrix.trace_smul,smul_eq_mul]
        rw [←Finset.mul_sum,branch_trace_sum A Ω T E Z ha haw n p q i₀ B hB]
    _ = kernelScalar A Ω T E Z n p q i₀ B*Matrix.trace X := by
      simp only [kernelScalar,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro bits _
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : FineLabel.accept z
      · simp only [if_pos hz,zero_mul]
      · simp only [if_neg hz]
        ring

/-- Exact factorization on ALL matrices. In particular it does not normalize
or discard a zero-mass failure branch before another retry. -/
theorem failure_functional_factor (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    failureFunctional A Ω T E Z n p q i₀ B X =
      qComplex A Ω T E Z n p q i₀ B*Matrix.trace X := by
  have hq : qComplex A Ω T E Z n p q i₀ B = kernelScalar A Ω T E Z n p q i₀ B := by
    rw [qComplex,failure_factor_kernel A Ω T E Z ha haw n p q i₀ B hB,
      (seed_density n).2,mul_one]
  rw [hq]
  exact failure_factor_kernel A Ω T E Z ha haw n p q i₀ B hB X

def failureTrace (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (cap : ℕ) (X : Operator (HybridController.Dimension n)) : ℂ :=
  ((HybridController.reference A Ω T E Z n p q i₀ B cap X).map
    fun (e : HybridController.ReferenceLeaf n) => if e.accepted then 0 else Matrix.trace e.quantum).sum

/-- Fine failure leaves retain their own quantum state. Their aggregate trace
is nevertheless exactly geometric because each subsequent trial resets. -/
theorem capped_failure_trace (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∀ (cap : ℕ) (X : Operator (HybridController.Dimension n)),
      failureTrace A Ω T E Z n p q i₀ B cap X =
        (qComplex A Ω T E Z n p q i₀ B)^cap*Matrix.trace X := by
  intro cap
  induction cap with
  | zero =>
    intro X
    simp only [failureTrace,HybridController.reference,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Bool.false_eq_true,if_false,add_zero,pow_zero,one_mul]
  | succ cap ih =>
    intro X
    unfold failureTrace
    rw [ReferenceLaw.reference_succ_sum]
    have hp : ∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
        ((ReferenceLaw.continuation A Ω T E Z n p q i₀ B cap X r κ z).map
          (fun (e : HybridController.ReferenceLeaf n) => if e.accepted then 0 else Matrix.trace e.quantum)).sum =
          if FineLabel.accept z then 0 else
            (qComplex A Ω T E Z n p q i₀ B)^cap*
              Matrix.trace (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B r κ z X) := by
      intro r κ z
      dsimp only [ReferenceLaw.continuation]
      split_ifs
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,add_zero]
      · simpa only [failureTrace,List.map_map,Function.comp_def,ReferenceMass.trialQuantum] using
          ih (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B r κ z X)
    simp_rw [hp]
    have hf : ∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
        (if FineLabel.accept z then 0 else
          (qComplex A Ω T E Z n p q i₀ B)^cap*
            Matrix.trace (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B r κ z X)) =
        (qComplex A Ω T E Z n p q i₀ B)^cap*
          (if FineLabel.accept z then 0 else
            Matrix.trace (ReferenceMass.trialQuantum A Ω T E Z n p q i₀ B r κ z X)) := by
      intro r κ z
      by_cases hz : FineLabel.accept z <;> simp [hz]
    simp_rw [hf]
    calc
      _ = (qComplex A Ω T E Z n p q i₀ B)^cap*
          failureFunctional A Ω T E Z n p q i₀ B X := by
        simp only [failureFunctional,Finset.mul_sum]
      _ = _ := by
        rw [failure_functional_factor A Ω T E Z ha haw n p q i₀ B hB,pow_succ]
        ring

def successTrace (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (cap : ℕ) (X : Operator (HybridController.Dimension n)) : ℂ :=
  ((HybridController.reference A Ω T E Z n p q i₀ B cap X).map
    fun (e : HybridController.ReferenceLeaf n) => if e.accepted then Matrix.trace e.quantum else 0).sum

private theorem trace_partition {n : ℕ} (xs : List (HybridController.ReferenceLeaf n)) :
    (xs.map (fun (e : HybridController.ReferenceLeaf n) => if e.accepted then Matrix.trace e.quantum else 0)).sum+
      (xs.map (fun (e : HybridController.ReferenceLeaf n) => if e.accepted then 0 else Matrix.trace e.quantum)).sum =
      (xs.map (fun (e : HybridController.ReferenceLeaf n) => Matrix.trace e.quantum)).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,add_zero]
  | cons x xs ih =>
    have hx : (if x.accepted then Matrix.trace x.quantum else 0)+
        (if x.accepted then 0 else Matrix.trace x.quantum)=Matrix.trace x.quantum := by
      by_cases h : x.accepted <;> simp [h]
    simp only [List.map_cons,List.sum_cons]
    calc
      _ = ((if x.accepted then Matrix.trace x.quantum else 0)+
          (if x.accepted then 0 else Matrix.trace x.quantum))+
          ((xs.map (fun (e : HybridController.ReferenceLeaf n) =>
            if e.accepted then Matrix.trace e.quantum else 0)).sum+
            (xs.map (fun (e : HybridController.ReferenceLeaf n) =>
              if e.accepted then 0 else Matrix.trace e.quantum)).sum) := by ac_rfl
      _ = _ := congrArg₂ (fun a b : ℂ => a+b) hx ih

theorem capped_success_trace (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (cap : ℕ)
    (X : Operator (HybridController.Dimension n)) :
    successTrace A Ω T E Z n p q i₀ B cap X =
      (1-(qComplex A Ω T E Z n p q i₀ B)^cap)*Matrix.trace X := by
  have hp := trace_partition (HybridController.reference A Ω T E Z n p q i₀ B cap X)
  rw [ReferenceMass.reference_trace_sum A Ω T E Z ha haw n p q i₀ B hB] at hp
  change successTrace A Ω T E Z n p q i₀ B cap X+
    failureTrace A Ω T E Z n p q i₀ B cap X=Matrix.trace X at hp
  calc
    _ = Matrix.trace X-failureTrace A Ω T E Z n p q i₀ B cap X := eq_sub_iff_add_eq.mpr hp
    _ = _ := by rw [capped_failure_trace A Ω T E Z ha haw n p q i₀ B hB]; ring

theorem qComplex_nonneg (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) : 0≤qComplex A Ω T E Z n p q i₀ B := by
  unfold qComplex failureFunctional
  apply Finset.sum_nonneg
  intro bits _
  apply Finset.sum_nonneg
  intro κ _
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact le_rfl
  · exact (ReferenceMass.trialQuantum_positive A Ω T E Z ha haw n p q i₀ B hB _ κ z
      (seedDensity n) (seed_density n).1).trace_nonneg

def failureRate (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ) : ℝ :=
  (qComplex A Ω T E Z n p q i₀ B).re

theorem failureRate_nonneg (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) : 0≤failureRate A Ω T E Z n p q i₀ B :=
  (RCLike.nonneg_iff.mp (qComplex_nonneg A Ω T E Z ha haw n p q i₀ B hB)).1

theorem qComplex_eq_real (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    qComplex A Ω T E Z n p q i₀ B=(failureRate A Ω T E Z n p q i₀ B : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (RCLike.nonneg_iff.mp (qComplex_nonneg A Ω T E Z ha haw n p q i₀ B hB)).2

theorem density_capped_failure (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (cap : ℕ) (ρ : NativeInitialized.Density n) :
    failureTrace A Ω T E Z n p q i₀ B cap ρ.val=
      (((failureRate A Ω T E Z n p q i₀ B)^cap : ℝ) : ℂ) := by
  rw [capped_failure_trace A Ω T E Z ha haw n p q i₀ B hB,ρ.property.2,
    qComplex_eq_real A Ω T E Z ha haw n p q i₀ B hB]
  simp only [mul_one,Complex.ofReal_pow]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceSuccess
