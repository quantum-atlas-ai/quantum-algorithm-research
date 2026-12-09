import QuantumAlgorithmResearch.RitzQuantumAccess.NormalizationBarrier
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
import QuantumAlgorithmResearch.RitzQuantumAccess.Rescaling
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Coupling
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Consumer
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.BlockEncoding.Basic
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Freeze both algebraic and norm statements, not only their downstream consumer.
example {F C D : Type*} [Fintype F] [DecidableEq F]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (P : Matrix F C ℂ) (W : Matrix F D ℂ) (X : Matrix C D ℂ)
    (hW : Wᴴ * W = 1) (horth : Wᴴ * P = 0) :
    Wᴴ * (W - P * X) = 1 := detail_projection P W X hW horth

example {F C D : Type*} [Fintype F] [DecidableEq F]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    (P : Matrix F C ℂ) (W : Matrix F D ℂ) (X : Matrix C D ℂ)
    (hW : Wᴴ * W = 1) (horth : Wᴴ * P = 0) :
    1 ≤ ‖W - P * X‖ := one_le_detail_norm P W X hW horth

-- Frozen G1: all rectangular dimensions, frames, normalization and error remain explicit.
example {F C D H : Type*}
    [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype H] [DecidableEq H]
    (P : Matrix F C ℂ) (W : Matrix F D ℂ) (X : Matrix C D ℂ)
    (hW : Wᴴ * W = 1) (horth : Wᴴ * P = 0)
    (U : Matrix H H ℂ) (L : Matrix H F ℂ) (R : Matrix H D ℂ)
    (α ε : ℝ) (henc : BlockEncoding (W - P * X) U L R α ε) :
    1 ≤ α + ε :=
  detail_encoding_normalization P W X hW horth U L R α ε henc

-- The barrier is not a vacuous inconsistent premise: identity is encoded at scale one.
example : BlockEncoding (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1 0 := by
  refine ⟨by simp, ?_, ?_, by norm_num, le_rfl, ?_⟩
  · simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
  · simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
  · simp [compress]

-- An explicit low-normalization attempt is rejected with its error retained.
example {H : Type*} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (L R : Matrix H (Fin 1) ℂ) :
    ¬ BlockEncoding (1 : Matrix (Fin 1) (Fin 1) ℂ) U L R (1/4) (1/4) := by
  have h := no_small_detail_encoding
    (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp) U L R (1/4) (1/4) 1 (1/4)
    (by norm_num) (by norm_num)
  simpa using h

-- Frozen G4: the actual coarse-elimination matrix, not a PSD assumption.
example (t₁ t₂ r₁ r₂ s₁ s₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hT : 0 < t₁+t₂)
    (hs₁ : 3 ≤ s₁) (hs₂ : 3 ≤ s₂) (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂ *ᵥ z)).re :=
  Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower t₁ t₂ r₁ r₂ s₁ s₂ ht₁ ht₂ hT hs₁ hs₂ z

-- A vanishing one-dimensional coarse symbol is allowed when the other is positive.
example (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock 0 3 17 0 12 3 *ᵥ z)).re := by
  exact Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower 0 3 17 0 12 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) z

-- Frozen G2: the original inverse hypotheses, and every scaling conclusion.
example {F C D : Type*} [Fintype F] [Fintype C] [Fintype D]
    [DecidableEq F] [DecidableEq C] [DecidableEq D]
    (A : Matrix F F ℂ) (P : Matrix F C ℂ) (W : Matrix F D ℂ)
    (B : Matrix C C ℂ) (T : Matrix D D ℂ) (h : ℝ) (hh : h ≠ 0)
    (hleft : (Wᴴ * A * W - (Pᴴ * A * W)ᴴ * B * (Pᴴ * A * W)) * T = 1)
    (hright : T * (Wᴴ * A * W - (Pᴴ * A * W)ᴴ * B * (Pᴴ * A * W)) = 1) :
    let E := Pᴴ * A * W
    let J := W - P * (B * E)
    let S := Wᴴ * A * W - Eᴴ * B * E
    let Eh := Pᴴ * A * (h • W)
    let Jh := h • W - P * (B * Eh)
    let Sh := (h • W)ᴴ * A * (h • W) - Ehᴴ * B * Eh
    let Th := (h ^ 2)⁻¹ • T
    Eh = h • E ∧ Jh = h • J ∧ Sh = h ^ 2 • S ∧
    Sh * Th = 1 ∧ Th * Sh = 1 ∧
    Jh * Th * Jhᴴ = J * T * Jᴴ :=
  ritz_real_rescaling A P W B T h hh hleft hright

-- Nonzero-coupling two-dimensional rescaling consumer.
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
    let P : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let W : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]
    let B : Matrix (Fin 1) (Fin 1) ℂ := !![1/2]
    let T : Matrix (Fin 1) (Fin 1) ℂ := !![2/3]
    let E := Pᴴ * A * W
    let J := W - P * (B * E)
    let Eh := Pᴴ * A * ((1/2 : ℝ) • W)
    let Jh := (1/2 : ℝ) • W - P * (B * Eh)
    Jh * (((1/2 : ℝ)^2)⁻¹ • T) * Jhᴴ = J * T * Jᴴ := by
  dsimp only
  exact (ritz_real_rescaling
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ)
    (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
    (!![0; 1] : Matrix (Fin 2) (Fin 1) ℂ) !![1/2] !![2/3] (1/2) (by norm_num)
    (by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one])
    (by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one])).2.2.2.2.2

-- Frozen G3, including the coefficient bounds rather than only its final inequality.
example (c₁ c₂ : ℝ) (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    let t : ℝ → ℝ := fun c => 3 * (1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    let s : ℝ → ℝ := fun c => 12*(1+2*c^2)/(4-c^2)
    (0 ≤ t c₁ ∧ t c₁ ≤ 3 ∧ (r c₁)^2 ≤ 3 ∧ 3 ≤ s c₁ ∧ s c₁ ≤ 12) ∧
    (0 ≤ t c₂ ∧ t c₂ ≤ 3 ∧ (r c₂)^2 ≤ 3 ∧ 3 ≤ s c₂ ∧ s c₂ ≤ 12) ∧
    0 < t c₁ + t c₂ ∧
    (t c₂*r c₂/(t c₁+t c₂))^2 +
    (t c₁*r c₁/(t c₁+t c₂))^2 ≤ 3 :=
  q1_alias_coupling_bound c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne

-- Two continuous symbol-parameter instances, including a nonzero coupling.
-- (0, 1/2) need not occur on a dyadic Fourier grid; the grid bridge is not asserted.
example :
    let t : ℝ → ℝ := fun c => 3 * (1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    (t 0*r 0/(t 0+t 0))^2 + (t 0*r 0/(t 0+t 0))^2 ≤ 3 := by
  exact (q1_alias_coupling_bound 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))).2.2.2

example :
    let t : ℝ → ℝ := fun c => 3 * (1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    (t (1/2)*r (1/2)/(t 0+t (1/2)))^2 +
    (t 0*r 0/(t 0+t (1/2)))^2 ≤ 3 := by
  exact (q1_alias_coupling_bound 0 (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))).2.2.2

-- Frozen G5: no spectral or inverse premises survive in the actual symbol consumer.
example (c₁ c₂ : ℝ) (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁ ≠ 1 ∨ c₂ ≠ 1)
    (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (q1SymbolSchur c₁ c₂ *ᵥ z)).re :=
  q1_symbol_schur_lower c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne z

example (c₁ c₂ : ℝ) (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    q1SymbolSchur c₁ c₂ * (q1SymbolSchur c₁ c₂)⁻¹ = 1 ∧
      (q1SymbolSchur c₁ c₂)⁻¹ * q1SymbolSchur c₁ c₂ = 1 :=
  q1_symbol_schur_inverse c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne

example (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (q1SymbolSchur 0 (1/2) *ᵥ z)).re := by
  exact q1_symbol_schur_lower 0 (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num)) z

example : q1SymbolSchur 0 (1/2) * (q1SymbolSchur 0 (1/2))⁻¹ = 1 ∧
    (q1SymbolSchur 0 (1/2))⁻¹ * q1SymbolSchur 0 (1/2) = 1 := by
  exact q1_symbol_schur_inverse 0 (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))

#print axioms q1_symbol_schur_lower
#print axioms q1_symbol_schur_inverse
#print axioms ritz_real_rescaling
#print axioms q1_alias_coupling_bound
#print axioms detail_encoding_normalization
#print axioms no_small_detail_encoding
#print axioms Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_quadratic_sos
#print axioms Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower
