import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalStepChannelBridge
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Regression tests for step-channel Kraus bridge from the full-space shared rational bank to `weightedLift` -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalStepChannelRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

#check (sharedSectorFreshEmbed :
  (s r q : ℕ) → ℕ →
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) (Fin (2 ^ r)) ℂ)

#check (sharedFreshColumns_mul_sharedSectorFreshEmbed :
  ∀ (s r q o : ℕ),
    sharedFreshColumns s r q * sharedSectorFreshEmbed s r q o =
      sharedSectorSystemFrame s r q o)

#check (sharedSectorFreshEmbed_isometry :
  ∀ (s r q : ℕ) (o : Fin (2 ^ s)),
    (sharedSectorFreshEmbed s r q o.val)ᴴ * sharedSectorFreshEmbed s r q o.val = 1)

#check (sharedSectorBlock :
  (s r q : ℕ) → ℕ → ℕ →
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ →
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ)

#check (sharedSectorBlock_sub :
  ∀ (s r q o' o : ℕ)
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ),
    sharedSectorBlock s r q o' o W - sharedSectorBlock s r q o' o U =
      (sharedSectorSystemFrame s r q o')ᴴ * ((W - U) * sharedSectorSystemFrame s r q o))

#check (sharedSectorBlock_apply :
  ∀ (s r q o' o : ℕ)
    (M : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ)
    (j' j : Fin (2 ^ r)),
    sharedSectorBlock s r q o' o M j' j =
      ApplyGate M (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o j.val))
        (sharedRegister s r q o' j'.val))

#check (sharedSectorSystemFrame_error_le_freshColumns_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) (o : Fin (2 ^ s))
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ),
    ‖((W - U) * sharedSectorSystemFrame s r q o.val) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((W - U) * sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖)

#check (sharedSectorBlock_error_le_freshColumns_error :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] (s r q : ℕ) (o' o : Fin (2 ^ s))
    (W U : Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ),
    ‖(sharedSectorBlock s r q o'.val o.val W -
        sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((W - U) * sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖)

#check (sharedSectorBlock_allStatesBankIdealMatrix_selected :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (o : Fin (2 ^ s)) (ho : o.val < n),
        sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf) =
          (emittedProduct (dirsOf ⟨o.val, ho⟩).block.directions
            (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ)).map Complex.ofReal)

#check (sharedSectorBlock_allStatesBankIdealMatrix_unselected :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r))
      (o : Fin (2 ^ s)), n ≤ o.val →
        sharedSectorBlock s r q o.val o.val (allStatesBankIdealMatrix s r q dirsOf) = 1)

#check (sharedSectorBlock_allStatesBankIdealMatrix_of_ne :
  ∀ {n s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q → n ≤ 2 ^ s →
    ∀ (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (o' o : Fin (2 ^ s)), o' ≠ o →
        sharedSectorBlock s r q o'.val o.val (allStatesBankIdealMatrix s r q dirsOf) = 0)

#check (coupling_eq_zero_of_kernel_left_eq_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a b x y : Ω),
    S.kernel a x = 0 → S.coupling a b x y = 0)

#check (coupling_eq_zero_of_kernel_right_eq_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (a b x y : Ω),
    S.kernel b y = 0 → S.coupling a b x y = 0)

#check (kernel_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (a x : Ω),
    0 ≤ S.kernel a x)

#check (kernel_le_one :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (a x : Ω),
    S.kernel a x ≤ 1)

#check (compileTargets_scaled_ideal_cross_gram :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (a b x y : Fin n),
        (∑ j : Fin (2 ^ T.registerBits),
          (Real.sqrt (S.kernel a x) *
            idealVector T.compression (P a x) (2 ^ T.registerBits) (finProdFinEquiv (a, x)) j) *
          (Real.sqrt (S.kernel b y) *
            idealVector T.compression (P b y) (2 ^ T.registerBits) (finProdFinEquiv (b, y)) j)) =
          S.coupling a b x y)

#check (idealStepKraus :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)), StationaryLaw S →
    (Fin n → Fin n → ℚ) → (T : RoundedTargets n) →
    Fin (2 ^ T.registerBits) → Matrix (Fin n) (Fin n) ℂ)

#check (compiledStepKraus :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)), StationaryLaw S →
    n ≤ 2 ^ r → (Fin n → CheckedCompletion (2 ^ r)) →
    Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)

#check (sharedBankStepKraus :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)), StationaryLaw S →
    (s r q : ℕ) → n ≤ 2 ^ r →
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ →
    Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)

#check (stepKrausChannel :
  ∀ {n r : ℕ}, (Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) →
    Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)

#check (sharedBankStepKraus_allStatesBankIdealMatrix_eq :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    n ≤ 2 ^ s → ∀ (hn_r : n ≤ 2 ^ r)
      (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (j : Fin (2 ^ r)),
        sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf) j =
          compiledStepKraus S π hn_r dirsOf j)

#check (stepKrausChannel_idealStepKraus_eq_weightedLift :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ),
        stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A)

#check (compileCheckedBlock_scaled_cross_gram_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (hn_r : n ≤ 2 ^ T.registerBits)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
        ∀ (a b x y : Fin n),
          |(∑ j : Fin (2 ^ T.registerBits),
              (Real.sqrt (S.kernel a x) *
                emittedProduct (checked x).block.directions
                  (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j
                  ⟨a.val, a.isLt.trans_le hn_r⟩) *
              (Real.sqrt (S.kernel b y) *
                emittedProduct (checked y).block.directions
                  (1 : Matrix (Fin (2 ^ T.registerBits)) (Fin (2 ^ T.registerBits)) ℝ) j
                  ⟨b.val, b.isLt.trans_le hn_r⟩)) -
            S.coupling a b x y| ≤ 1 / (2 : ℝ) ^ (k + 2))

#check (sharedRationalStepChannel_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n)
      (hT : compileTargets n C P k = some T)
      (s q : ℕ),
        sharedFullBankSelectorBits n T.registerBits k ≤ q →
        s - 1 ≤ sharedReflectWorkCount T.registerBits q →
        n ≤ 2 ^ s →
        ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          let r := T.registerBits
          let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
          let w := allStatesBankWord s r q checked
          let U := allStatesBankIdealMatrix s r q checked
          (∀ A : Matrix (Fin n) (Fin n) ℂ,
            stepKrausChannel (idealStepKraus S π P T) A = weightedLift S π A) ∧
          (∀ j : Fin (2 ^ r),
            sharedBankStepKraus S π s r q hn_r U j = compiledStepKraus S π hn_r checked j) ∧
          (∀ o' o : Fin (2 ^ s),
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
              1 / (2 : ℝ) ^ (k + 2)) ∧
          (∀ a b x y : Fin n,
            |(∑ j : Fin (2 ^ r),
                (Real.sqrt (S.kernel a x) *
                  emittedProduct (checked x).block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
                    ⟨a.val, a.isLt.trans_le hn_r⟩) *
                (Real.sqrt (S.kernel b y) *
                  emittedProduct (checked y).block.directions
                    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
                    ⟨b.val, b.isLt.trans_le hn_r⟩)) -
              S.coupling a b x y| ≤ 1 / (2 : ℝ) ^ (k + 2)))

/-- Concrete 2-state completion family on `r = 1`. -/
def stepChannelExampleDirsOf : Fin 2 → CheckedCompletion (2 ^ 1)
  | ⟨0, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(1 : ℚ), 0]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩
  | ⟨1, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(3 / 5 : ℚ), 4 / 5]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩

/-- Concrete regression test for `sharedSectorBlock_allStatesBankIdealMatrix_selected`,
`sharedSectorBlock_allStatesBankIdealMatrix_unselected`,
`sharedSectorBlock_allStatesBankIdealMatrix_of_ne`, and `sharedSectorFreshEmbed_isometry`
on `n = 2, r = 1, s = 2`. -/
theorem step_channel_sector_block_classification_example
    (q : ℕ) (hs : 2 - 1 ≤ sharedReflectWorkCount 1 q) :
    let o₀ : Fin (2 ^ 2) := ⟨0, by decide⟩
    let o₁ : Fin (2 ^ 2) := ⟨1, by decide⟩
    let o₂ : Fin (2 ^ 2) := ⟨2, by decide⟩
    sharedSectorBlock 2 1 q o₀.val o₀.val
      (allStatesBankIdealMatrix 2 1 q stepChannelExampleDirsOf) =
      (emittedProduct [#v[(1 : ℚ), 0]]
        (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ)).map Complex.ofReal ∧
    sharedSectorBlock 2 1 q o₁.val o₁.val
      (allStatesBankIdealMatrix 2 1 q stepChannelExampleDirsOf) =
      (emittedProduct [#v[(3 / 5 : ℚ), 4 / 5]]
        (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ)).map Complex.ofReal ∧
    sharedSectorBlock 2 1 q o₂.val o₂.val
      (allStatesBankIdealMatrix 2 1 q stepChannelExampleDirsOf) = 1 ∧
    sharedSectorBlock 2 1 q o₀.val o₁.val
      (allStatesBankIdealMatrix 2 1 q stepChannelExampleDirsOf) = 0 ∧
    (sharedSectorFreshEmbed 2 1 q o₀.val)ᴴ * sharedSectorFreshEmbed 2 1 q o₀.val = 1 := by
  dsimp only
  have hdirs : ∀ x : Fin 2, ∀ d ∈ (stepChannelExampleDirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ 1), (d.get j) ^ 2 := by
    intro x d hd
    fin_cases x
    · simp only [stepChannelExampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(1 : ℚ), 0] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
    · simp only [stepChannelExampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(3 / 5 : ℚ), 4 / 5] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
  have hn : 2 ≤ 2 ^ 2 := by decide
  have h00 := sharedSectorBlock_allStatesBankIdealMatrix_selected hs hn
    stepChannelExampleDirsOf hdirs ⟨0, by decide⟩ (by decide)
  have h11 := sharedSectorBlock_allStatesBankIdealMatrix_selected hs hn
    stepChannelExampleDirsOf hdirs ⟨1, by decide⟩ (by decide)
  have h22 := sharedSectorBlock_allStatesBankIdealMatrix_unselected hs hn
    stepChannelExampleDirsOf ⟨2, by decide⟩ (by decide)
  have h01 := sharedSectorBlock_allStatesBankIdealMatrix_of_ne hs hn
    stepChannelExampleDirsOf hdirs ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hiso := sharedSectorFreshEmbed_isometry 2 1 q ⟨0, by decide⟩
  exact ⟨h00, h11, h22, h01, hiso⟩

#print axioms sharedSectorFreshBasis
#print axioms sharedSectorFreshEmbed
#print axioms sharedSectorFreshEmbed_eq_ket
#print axioms sharedFreshColumns_mul_sharedSectorFreshEmbed
#print axioms sharedSectorFreshEmbed_isometry
#print axioms sharedSectorBlock
#print axioms sharedSectorBlock_sub
#print axioms sharedSectorBlock_apply
#print axioms sharedSectorSystemFrame_error_le_freshColumns_error
#print axioms sharedSectorBlock_error_le_freshColumns_error
#print axioms sharedSectorBlock_allStatesBankIdealMatrix_selected
#print axioms sharedSectorBlock_allStatesBankIdealMatrix_unselected
#print axioms sharedSectorBlock_allStatesBankIdealMatrix_of_ne
#print axioms coupling_eq_zero_of_kernel_left_eq_zero
#print axioms coupling_eq_zero_of_kernel_right_eq_zero
#print axioms kernel_nonneg
#print axioms kernel_le_one
#print axioms compileTargets_scaled_ideal_cross_gram
#print axioms idealStepKraus
#print axioms compiledStepKraus
#print axioms sharedBankStepKraus
#print axioms stepKrausChannel
#print axioms sharedBankStepKraus_allStatesBankIdealMatrix_eq
#print axioms stepKrausChannel_idealStepKraus_eq_weightedLift
#print axioms compileCheckedBlock_scaled_cross_gram_approx
#print axioms sharedRationalStepChannel_endpoint
#print axioms step_channel_sector_block_classification_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalStepChannelRegression
