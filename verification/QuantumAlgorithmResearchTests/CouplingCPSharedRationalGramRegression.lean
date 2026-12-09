import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalGramEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Regression tests for cross-state rational Gram identities and Hilbert inner products -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalGramRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RationalGram
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

#check (sourceCompression_cross_gram :
  ∀ {n : ℕ} (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (Q : Compression (n * n)),
    sourceCompression n C = some Q →
    ∀ (a b x y : Fin n),
      (∑ j : Fin Q.indices.length,
        normalizedRow Q (P a x) (finProdFinEquiv (a, x)) j *
          normalizedRow Q (P b y) (finProdFinEquiv (b, y)) j) =
        (C a b x y : ℝ) / (Real.sqrt (P a x : ℝ) * Real.sqrt (P b y : ℝ)))

#check (compileTargets_ideal_cross_gram :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (a b x y : Fin n),
        (∑ j : Fin (2 ^ T.registerBits),
          idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j *
            idealVector T.compression (P b y) (2 ^ T.registerBits) (finProdFinEquiv (b, y)) j) =
          S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y)))

#check (abs_entry_le_one_of_transpose_mul_self :
  ∀ {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ),
    Mᵀ * M = 1 → ∀ (j : Fin m) (a : Fin d), |M j a| ≤ 1)

#check (sum_mul_sub_mul_le_of_scaled_entry_bounds :
  ∀ {r : ℕ} (u v u' v' : Fin (2 ^ r) → ℝ) (B₁ B₂ : ℝ),
    (∀ j, |u j| ≤ 1) →
    (∀ j, |v' j| ≤ 1) →
    (∀ j, ((2 ^ r : ℕ) : ℝ) * |u j - v j| ≤ B₁) →
    (∀ j, ((2 ^ r : ℕ) : ℝ) * |u' j - v' j| ≤ B₂) →
    |(∑ j : Fin (2 ^ r), u j * u' j) - (∑ j : Fin (2 ^ r), v j * v' j)| ≤ B₁ + B₂)

#check (compileCheckedBlock_cross_gram_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (x y a b : Fin n), 0 < P a x → 0 < P b y →
        ∀ (aD bD : Fin (2 ^ T.registerBits)), aD.val = a.val → bD.val = b.val →
          ∀ (checked_x checked_y : CheckedCompletion (2 ^ T.registerBits)),
            compileCheckedBlock T k x = some checked_x →
            compileCheckedBlock T k y = some checked_y →
            let r := T.registerBits
            |(∑ j : Fin (2 ^ r),
                emittedProduct checked_x.block.directions
                  (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j aD *
                  emittedProduct checked_y.block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j bD) -
              S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
              (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ∧
            (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2))

#check (sharedRegister_outerFlag_injective :
  ∀ (s r q : ℕ) (o : Fin (2 ^ s)),
    Function.Injective (fun j : Fin (2 ^ r) =>
      Function.update (sharedRegister s r q o.val j.val) (sharedOuterFlag s r q) true))

#check (sharedFlagControlledReflectionSeq_inner_endpoint :
  ∀ (s r q : ℕ)
    (dirs_x dirs_y : List (Vector ℚ (2 ^ r)))
    (vs_x vs_y : List (List ℚ)),
    (∀ d ∈ dirs_x, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2) →
    vs_x = rationalBlockDirections r dirs_x →
    (∀ d ∈ dirs_y, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2) →
    vs_y = rationalBlockDirections r dirs_y →
    ∀ (o : Fin (2 ^ s)) (j₀ j₁ : Fin (2 ^ r)),
      Qatlib.Foundations.PureStateMath.Inner
        (ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_x)
          (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val j₀.val)
            (sharedOuterFlag s r q) true)))
        (ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_y)
          (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val j₁.val)
            (sharedOuterFlag s r q) true))) =
        ((∑ j : Fin (2 ^ r),
          emittedProduct dirs_x (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ *
            emittedProduct dirs_y (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₁ : ℝ) : ℂ))

#check (sharedCompiledBlocks_gram_endpoint :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (s q : ℕ) (o : Fin (2 ^ s))
        (x y a b : Fin n), 0 < P a x → 0 < P b y →
        ∀ (aD bD : Fin (2 ^ T.registerBits)), aD.val = a.val → bD.val = b.val →
          ∀ (checked_x checked_y : CheckedCompletion (2 ^ T.registerBits)),
            compileCheckedBlock T k x = some checked_x →
            compileCheckedBlock T k y = some checked_y →
            let r := T.registerBits
            let vs_x := rationalBlockDirections r checked_x.block.directions
            let vs_y := rationalBlockDirections r checked_y.block.directions
            let ψ_x := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_x)
              (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val aD.val)
                (sharedOuterFlag s r q) true))
            let ψ_y := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_y)
              (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val bD.val)
                (sharedOuterFlag s r q) true))
            (Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).im = 0 ∧
            |(Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).re -
              S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
              (checked_x.bound : ℝ) + (checked_y.bound : ℝ) ∧
            |(Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).re -
              S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
              1 / (2 : ℝ) ^ (k + 2))

/-- Concrete 2-dimensional dyadic direction pair inner-product example on `r = 1`. -/
theorem two_direction_inner_example (s q : ℕ) (o : Fin (2 ^ s)) (j₀ j₁ : Fin (2 ^ 1)) :
    let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
    let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
    let dirs_x : List (Vector ℚ (2 ^ 1)) := [d₁]
    let dirs_y : List (Vector ℚ (2 ^ 1)) := [d₂]
    let vs_x := rationalBlockDirections 1 dirs_x
    let vs_y := rationalBlockDirections 1 dirs_y
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (sharedFlagControlledReflectionSeqMatrix s 1 q vs_x)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q o.val j₀.val)
          (sharedOuterFlag s 1 q) true)))
      (ApplyGate (sharedFlagControlledReflectionSeqMatrix s 1 q vs_y)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s 1 q o.val j₁.val)
          (sharedOuterFlag s 1 q) true))) =
      ((∑ j : Fin (2 ^ 1),
        emittedProduct dirs_x 1 j j₀ * emittedProduct dirs_y 1 j j₁ : ℝ) : ℂ) := by
  dsimp only
  let d₁ : Vector ℚ (2 ^ 1) := #v[(1 : ℚ), 0]
  let d₂ : Vector ℚ (2 ^ 1) := #v[(3 / 5 : ℚ), 4 / 5]
  have hd₁ : ∀ d ∈ ([d₁] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₁.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₁, Vector.get]
  have hd₂ : ∀ d ∈ ([d₂] : List (Vector ℚ (2 ^ 1))),
      (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ 1), (d.get i) ^ 2 := by
    intro d hd_mem
    simp only [List.mem_singleton] at hd_mem
    subst hd_mem
    change (1 / 2 : ℚ) ≤ ∑ i : Fin 2, (d₂.get i) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [d₂, Vector.get]
  exact sharedFlagControlledReflectionSeq_inner_endpoint s 1 q [d₁] [d₂]
    (rationalBlockDirections 1 [d₁]) (rationalBlockDirections 1 [d₂])
    hd₁ rfl hd₂ rfl o j₀ j₁

/-- Existential cross-state Gram approximation for any two states `x, y : Fin n` of a
compiled target table `T`. -/
theorem sharedCompiledBlocks_gram_exists_example
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (o : Fin (2 ^ s))
    (x y a b : Fin n) (ha : 0 < P a x) (hb : 0 < P b y)
    (aD bD : Fin (2 ^ T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val) :
    ∃ checked_x checked_y : CheckedCompletion (2 ^ T.registerBits),
      compileCheckedBlock T k x = some checked_x ∧
      compileCheckedBlock T k y = some checked_y ∧
      let r := T.registerBits
      let vs_x := rationalBlockDirections r checked_x.block.directions
      let vs_y := rationalBlockDirections r checked_y.block.directions
      let ψ_x := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_x)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val aD.val)
          (sharedOuterFlag s r q) true))
      let ψ_y := ApplyGate (sharedFlagControlledReflectionSeqMatrix s r q vs_y)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update (sharedRegister s r q o.val bD.val)
          (sharedOuterFlag s r q) true))
      (Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).im = 0 ∧
      |(Qatlib.Foundations.PureStateMath.Inner ψ_x ψ_y).re -
        S.coupling a b x y / (Real.sqrt (S.kernel a x) * Real.sqrt (S.kernel b y))| ≤
        1 / (2 : ℝ) ^ (k + 2) := by
  obtain ⟨cx, hcx, _, _, _, _, _, _, _, _, _⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT x
  obtain ⟨cy, hcy, _, _, _, _, _, _, _, _, _⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT y
  have hgram := sharedCompiledBlocks_gram_endpoint S C P hC hP k T hT
    s q o x y a b ha hb aD bD haD hbD cx cy hcx hcy
  exact ⟨cx, cy, hcx, hcy, hgram.1, hgram.2.2⟩

#print axioms sourceCompression_cross_gram
#print axioms compileTargets_ideal_cross_gram
#print axioms compileTargets_idealVector_abs_le_one
#print axioms abs_entry_le_one_of_transpose_mul_self
#print axioms sum_mul_sub_mul_le_of_scaled_entry_bounds
#print axioms compileCheckedBlock_cross_gram_approx
#print axioms sharedRegister_outerFlag_pair_eq
#print axioms sharedRegister_outerFlag_injective
#print axioms inner_sum_real_ket_of_injective
#print axioms sharedFlagControlledReflectionSeq_inner_endpoint
#print axioms sharedCompiledBlocks_gram_endpoint
#print axioms two_direction_inner_example
#print axioms sharedCompiledBlocks_gram_exists_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalGramRegression
