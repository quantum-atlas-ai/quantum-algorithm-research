import QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridControllerModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeInitializedInstrument
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive

/-! Positivity and exact mass of the existing fine-label capped reference.
No coarse failure-state identity is used. The actual initialized instrument
supplies complete positivity and joint trace preservation for each round.
Every fine outcome, including a zero-mass branch, remains in the list.
This is a reference-law theorem, not execution of the fixed controller.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceMass
open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators ComplexOrder

attribute [local irreducible] computedRawSchedule NativeWord.expectedOps
  NativeWord.expectedOutput NativeInitialized.emittedSteps

def trialQuantum (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome)
    (X : Operator (HybridController.Dimension n)) : Operator (HybridController.Dimension n) :=
  (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1)) •
    NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X

private theorem fair_coefficient_nonneg (s : ℕ) : (0 : ℂ) ≤ 1/(2:ℂ)^(s+1) := by
  have hc : 1/(2:ℂ)^(s+1) = ((1/(2:ℝ)^(s+1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hc]
  have hr : (0 : ℝ) ≤ 1/(2:ℝ)^(s+1) :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hr

theorem trialQuantum_positive (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ) (κ : LocalResetLeaf n)
    (z : FineLabel.Outcome) (X : Operator (HybridController.Dimension n))
    (hX : X.PosSemidef) : (trialQuantum A Ω T E Z n p q i₀ B r κ z X).PosSemidef := by
  have hb := ((NativeInitialized.instrument n p q B A.value Ω.value T.value E.value i₀ hB r).cp
    (κ,z)).positive hX
  rw [NativeInitialized.instrument_actual A Ω T E Z ha haw] at hb
  exact Matrix.PosSemidef.smul hb (fair_coefficient_nonneg _)

/-- Joint trace conservation of the actual reset/word/fine instrument,
before averaging over the genuine s+1 fair coordinates. -/
theorem trialQuantum_trace_sum (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (r : ℕ)
    (X : Operator (HybridController.Dimension n)) :
    (∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
      Matrix.trace (trialQuantum A Ω T E Z n p q i₀ B r κ z X)) =
      (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1))*Matrix.trace X := by
  have ht := (NativeInitialized.instrument n p q B A.value Ω.value T.value E.value i₀ hB r).total X
  have ht' : (∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
      Matrix.trace (NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X)) =
      Matrix.trace X := by
    simpa only [Matrix.trace_sum,Fintype.sum_prod_type,
      NativeInitialized.instrument_actual A Ω T E Z ha haw] using ht
  simp only [trialQuantum,Matrix.trace_smul,smul_eq_mul]
  calc
    _ = (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1))*
        (∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
          Matrix.trace (NativeInitialized.initializedBranch A Ω T E Z n p q i₀ B r κ z X)) := by
      simp only [Finset.mul_sum]
    _ = _ := congrArg (fun t => (1/(2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1))*t) ht'

theorem averaged_trial_trace_sum (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (X : Operator (HybridController.Dimension n)) :
    (∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
      ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
        Matrix.trace (trialQuantum A Ω T E Z n p q i₀ B
          (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z X)) =
      Matrix.trace X := by
  simp_rw [trialQuantum_trace_sum A Ω T E Z ha haw n p q i₀ B hB]
  simp only [Finset.sum_const,Finset.card_univ,card_reg,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  have htwo : (2:ℂ)^(NativeInitialized.windowBits A Ω T E Z+1) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp [htwo]

private def piece (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome) :
    List (HybridController.ReferenceLeaf n) :=
  let Y := trialQuantum A Ω T E Z n p q i₀ B r κ z X
  let price := HybridController.trialCharge A Ω T E Z n p q i₀ r κ
  if FineLabel.accept z then [⟨Y,true,1,price,[z]⟩]
  else (HybridController.reference A Ω T E Z n p q i₀ B cap Y).map fun rest =>
    ⟨rest.quantum,rest.accepted,rest.attempts+1,price.add rest.charge,z::rest.labels⟩

private theorem reference_succ_flatMap (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (cap : ℕ) (X : Operator (HybridController.Dimension n)) :
    HybridController.reference A Ω T E Z n p q i₀ B (cap+1) X =
      (Finset.univ : Finset (Reg (NativeInitialized.windowBits A Ω T E Z+1))).toList.flatMap
        (fun bits => (List.ofFn fun κ : LocalResetLeaf n => κ).flatMap fun κ =>
          (Finset.univ : Finset FineLabel.Outcome).toList.flatMap fun z =>
            piece A Ω T E Z n p q i₀ B cap X
              (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z) := by
  simp only [HybridController.reference,piece,trialQuantum,List.flatMap_def,
    List.map_ofFn,Function.comp_def]

private theorem reference_succ_sum {V : Type} [AddCommMonoid V]
    (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (B : Matrix (Reg n) (Reg n) ℂ) (cap : ℕ) (X : Operator (HybridController.Dimension n))
    (g : HybridController.ReferenceLeaf n → V) :
    ((HybridController.reference A Ω T E Z n p q i₀ B (cap+1) X).map g).sum =
      ∑ bits : Reg (NativeInitialized.windowBits A Ω T E Z+1),
        ∑ κ : LocalResetLeaf n,∑ z : FineLabel.Outcome,
          ((piece A Ω T E Z n p q i₀ B cap X
            (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val κ z).map g).sum := by
  simp only [HybridController.reference,piece,trialQuantum,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def,List.map_ofFn,List.sum_ofFn,Finset.sum_map_toList]

/-- Every full terminal reference branch remains positive. This includes
arbitrary PSD, unnormalized inputs and all zero-mass leaves. -/
theorem reference_positive (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∀ (cap : ℕ) (X : Operator (HybridController.Dimension n)),X.PosSemidef →
      ∀ e∈HybridController.reference A Ω T E Z n p q i₀ B cap X,e.quantum.PosSemidef := by
  intro cap
  induction cap with
  | zero =>
    intro X hX e he
    have he' : e=⟨X,false,0,HybridController.zeroPublic,[]⟩ := List.mem_singleton.mp he
    subst e
    exact hX
  | succ cap ih =>
    intro X hX e he
    rw [reference_succ_flatMap] at he
    obtain ⟨bits,_hbits,he⟩ := List.mem_flatMap.mp he
    obtain ⟨κ,_hκ,he⟩ := List.mem_flatMap.mp he
    obtain ⟨z,_hz,he⟩ := List.mem_flatMap.mp he
    let r := (rationalWindowRound (NativeInitialized.windowBits A Ω T E Z) bits).val
    have hY := trialQuantum_positive A Ω T E Z ha haw n p q i₀ B hB r κ z X hX
    dsimp only [piece] at he
    split_ifs at he with haccept
    · have he' := List.mem_singleton.mp he
      subst e
      exact hY
    · obtain ⟨rest,hrest,rfl⟩ := List.mem_map.mp he
      exact ih _ hY rest hrest

/-- Complex trace is exactly conserved on every matrix, not just densities.
All failed fine outcomes continue on their own post-operator. -/
theorem reference_trace_sum (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∀ (cap : ℕ) (X : Operator (HybridController.Dimension n)),
      ((HybridController.reference A Ω T E Z n p q i₀ B cap X).map
        (fun e => Matrix.trace e.quantum)).sum = Matrix.trace X := by
  intro cap
  induction cap with
  | zero => intro X; simp only [HybridController.reference,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
  | succ cap ih =>
    intro X
    rw [reference_succ_sum]
    have hp : ∀ (r : ℕ) (κ : LocalResetLeaf n) (z : FineLabel.Outcome),
        ((piece A Ω T E Z n p q i₀ B cap X r κ z).map
          (fun e => Matrix.trace e.quantum)).sum =
          Matrix.trace (trialQuantum A Ω T E Z n p q i₀ B r κ z X) := by
      intro r κ z
      dsimp only [piece]
      split_ifs
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      · simpa only [List.map_map,Function.comp_def] using
          ih (trialQuantum A Ω T E Z n p q i₀ B r κ z X)
    simp_rw [hp]
    exact averaged_trial_trace_sum A Ω T E Z ha haw n p q i₀ B hB X

private theorem trace_real_sum {n : ℕ} (xs : List (HybridController.ReferenceLeaf n)) :
    (xs.map fun (e : HybridController.ReferenceLeaf n) => (Matrix.trace e.quantum).re).sum =
      ((xs.map fun (e : HybridController.ReferenceLeaf n) => Matrix.trace e.quantum).sum).re := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Complex.add_re,ih]

theorem reference_density_mass (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (cap : ℕ) (ρ : NativeInitialized.Density n) :
    (∀ e∈HybridController.reference A Ω T E Z n p q i₀ B cap ρ.val,
      e.quantum.PosSemidef ∧ 0≤(Matrix.trace e.quantum).re) ∧
    ((HybridController.reference A Ω T E Z n p q i₀ B cap ρ.val).map
      (fun e => (Matrix.trace e.quantum).re)).sum = 1 := by
  constructor
  · intro e he
    have hp := reference_positive A Ω T E Z ha haw n p q i₀ B hB cap ρ.val ρ.property.1 e he
    exact ⟨hp,(RCLike.nonneg_iff.mp hp.trace_nonneg).1⟩
  · rw [trace_real_sum,reference_trace_sum A Ω T E Z ha haw n p q i₀ B hB,ρ.property.2]
    rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ReferenceMass
