import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalRepeat
import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshStepError
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! # Direct operator bounds for the actual repeated physical channel

The one-dimensional reference is an explicit proof permutation. The factor
two below is applied to a WHOLE genuine CPTP repeat, never at every time step.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder

private def unitReference {Ω : Type} (A : Matrix Ω Ω ℂ) : Matrix (Ω × Fin 1) (Ω × Fin 1) ℂ :=
  fun x y => A x.1 y.1

private theorem unitReference_traceNorm {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℂ) : Matrix.traceNorm (unitReference A) = Matrix.traceNorm A := by
  let e : Ω × Fin 1 ≃ Ω :=
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  have h := diamond_traceNorm_reindex e (unitReference A)
  change Matrix.traceNorm A = Matrix.traceNorm (unitReference A) at h
  exact h.symm

theorem augmentedGraphEncodedOperator_traceNorm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hq : n ≤ 2 ^ q) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.traceNorm (augmentedGraphEncodedOperator G q degree A) = Matrix.traceNorm A := by
  have h := augmentedGraphRawFrame_traceNorm G q degree hq (unitReference A)
  change Matrix.traceNorm (unitReference (augmentedGraphEncodedOperator G q degree A)) =
    Matrix.traceNorm (unitReference A) at h
  simpa only [unitReference_traceNorm] using h

/-- Positivity of the actual bit-address encoding, from its literal matrix
units. The rectangular matrix is a proof coordinate, not an executed loader. -/
theorem augmentedGraphEncodedOperator_posSemidef {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) :
    (augmentedGraphEncodedOperator G q degree A).PosSemidef := by
  let addr (a : AugmentedConfig G) :=
    bitVecEquiv _ (graphEncode n q degree a.1.val (graphSiteLabel q a.2))
  let V : Matrix (Fin (2 ^ compilerQubits n q degree)) (AugmentedConfig G) ℂ :=
    fun x a => if x = addr a then 1 else 0
  have he : augmentedGraphEncodedOperator G q degree A = V * A * V.conjTranspose := by
    ext x y
    simp only [augmentedGraphEncodedOperator, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hx : x = addr a <;> by_cases hy : y = addr b <;>
      simp [addr, hx, hy, Eq.comm]
  rw [he]
  exact hA.mul_mul_conjTranspose_same V

/-- Every physical repeat is CPTP on all physical inputs. Its raw bound has
one conservative factor two, independent of the number of repetitions. -/
theorem compilerRepeatedChannel_traceNorm_le_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    Matrix.traceNorm ((compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map A) ≤
      2 * Matrix.traceNorm A := by
  let T := compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m
  have h := ContextualSource.channel_reference_raw_le_two T 1 (unitReference A)
  change Matrix.traceNorm (unitReference (T.map A)) ≤ 2 * Matrix.traceNorm (unitReference A) at h
  simpa only [unitReference_traceNorm] using h

/-- The existing all-reference local theorem, transported to the literal
operator frame without a reference. It retains the actual terminal failure. -/
theorem compiler_graph_step_operator_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (hq : n ≤ 2 ^ q) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) (hk : 0 < k)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.traceNorm
      ((compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
        (augmentedGraphEncodedOperator G q degree A) -
        augmentedGraphEncodedOperator G q degree
          (General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A)) / 2 ≤
      2 * (((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) ^ k * Matrix.traceNorm A := by
  have h := compiler_graph_step_original_error G q degree hn hq rows hrows hmem hdegree k hk (unitReference A)
  change (1 / 2 : ℝ) * Matrix.traceNorm (unitReference
    ((compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map
      (augmentedGraphEncodedOperator G q degree A) - augmentedGraphEncodedOperator G q degree
        (General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A))) ≤
      2 * (((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) ^ k * Matrix.traceNorm (unitReference A) at h
  simpa only [unitReference_traceNorm, one_div, inv_mul_eq_div] using h

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
