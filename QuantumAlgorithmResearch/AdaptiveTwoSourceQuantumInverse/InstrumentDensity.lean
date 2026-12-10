module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.InstrumentBudget

/-!

# Classical–quantum semantics of the instrument tree
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Matrix NormedSpace
open scoped BigOperators

@[expose] public section

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A] {T : ℕ}

/-- The computational-basis matrix of an operator on the working registers. -/
noncomputable def amplitudeMatrix (L : AmplitudeOperator A) : Matrix A A ℂ :=
  Matrix.toEuclideanLin.symm L.toLinearMap

/-- The usual matrix action agrees with the action on Euclidean amplitudes. -/
theorem amplitudeMatrix_mulVec (L : AmplitudeOperator A) (ψ : Amplitudes A) :
    amplitudeMatrix L *ᵥ (ψ : A → ℂ) = (L ψ : A → ℂ) := by
  have h := congrArg (fun f : Amplitudes A →ₗ[ℂ] Amplitudes A => (f ψ : A → ℂ))
    (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap)
  simpa only [amplitudeMatrix, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    ContinuousLinearMap.coe_coe] using h

/-- The density transition first makes the charged oracle call and then applies the
selected outcome's Kraus operator. Inactive histories carry the zero operator. -/
noncomputable def InstrumentTree.runDensity (P : InstrumentTree I H A T) (θ : ℝ) :
    ℕ → H → Matrix A A ℂ
  | 0, h =>
    let ψ := historySlice P.layout P.initial h
    vecMulVec ψ (star (ψ : A → ℂ))
  | n + 1, h => if hn : n < T then
      let i : Fin T := ⟨n, hn⟩
      if h ∈ P.live (n + 1) then
        let parent := P.parent i h
        let O := exp (θ • (P.action i parent).generator P.oracle)
        let L := amplitudeMatrix (P.kraus i h * O)
        L * runDensity P θ n parent * L.conjTranspose
      else 0
    else runDensity P θ n h

/-- The branch recursion agrees with the operational conjugation update of an
unnormalized density at every prefix. A coarse outcome is obtained by summing
the corresponding Kraus refinements, as in `instrument_branch_dilation`. -/
theorem InstrumentTree.runDensity_eq (P : InstrumentTree I H A T) (θ : ℝ) (n : ℕ) (h : H) :
    P.runDensity θ n h =
      vecMulVec (P.runBranch θ n h) (star (P.runBranch θ n h : A → ℂ)) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · by_cases hh : h ∈ P.live (n + 1)
      · simp only [runDensity, runBranch, hn, ↓reduceDIte, hh, ↓reduceIte, ih,
          conjugate_amplitude, amplitudeMatrix_mulVec, mul_apply_eq_comp]
      · simp [runDensity, runBranch, hn, hh]
    · simpa only [runDensity, runBranch, hn, ↓reduceDIte] using ih h

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
