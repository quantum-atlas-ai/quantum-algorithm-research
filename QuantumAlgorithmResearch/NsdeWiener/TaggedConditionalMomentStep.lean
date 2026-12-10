module

public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!

# A filtration-preserving conditional triangular moment step
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MvPolynomial
open scoped BigOperators

/-- The first physical coordinate and the homogenizing coordinate have weight
one, and the quadratic downstream physical coordinate has weight two. -/
public def taggedMomentWeight (i : Fin 3) : ℕ := if i = 1 then 2 else 1

/-- Averaging a joint cell innovation in a triangular quadratic transition
pulls back every mixed physical monomial to its original weighted-degree
budget. Evaluating the homogenizing variable at one recovers the actual
conditional moment at every incoming physical state. -/
public theorem tagged_joint_cell_moment_pullback {ι : Type*} [Fintype ι]
    (prob noiseX noiseXY noiseY : ι → ℝ) (a b quadratic : ℝ) (r t : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      P.IsWeightedHomogeneous taggedMomentWeight (r + 2 * t) ∧
      ∀ x y : ℝ,
        P.eval (fun i => if i = 0 then x else if i = 1 then y else 1) =
          ∑ j, prob j * (a * x + noiseX j) ^ r *
            (b * y + quadratic * x ^ 2 + noiseXY j * x + noiseY j) ^ t := by
  classical
  let xVar : MvPolynomial (Fin 3) ℝ := X 0
  let yVar : MvPolynomial (Fin 3) ℝ := X 1
  let unitVar : MvPolynomial (Fin 3) ℝ := X 2
  let nextX (j : ι) := C a * xVar + C (noiseX j) * unitVar
  let nextY (j : ι) := C b * yVar + C quadratic * xVar ^ 2 +
    C (noiseXY j) * (xVar * unitVar) + C (noiseY j) * unitVar ^ 2
  let term (j : ι) := C (prob j) * nextX j ^ r * nextY j ^ t
  have hx : xVar.IsWeightedHomogeneous taggedMomentWeight 1 := by
    simpa [xVar, taggedMomentWeight] using
      (isWeightedHomogeneous_X (R := ℝ) taggedMomentWeight 0)
  have hy : yVar.IsWeightedHomogeneous taggedMomentWeight 2 := by
    simpa [yVar, taggedMomentWeight] using
      (isWeightedHomogeneous_X (R := ℝ) taggedMomentWeight 1)
  have hu : unitVar.IsWeightedHomogeneous taggedMomentWeight 1 := by
    simpa [unitVar, taggedMomentWeight] using
      (isWeightedHomogeneous_X (R := ℝ) taggedMomentWeight 2)
  have hxSq : (xVar ^ 2).IsWeightedHomogeneous taggedMomentWeight 2 := by
    simpa using hx.pow 2
  have hxu : (xVar * unitVar).IsWeightedHomogeneous taggedMomentWeight 2 :=
    hx.mul hu
  have huSq : (unitVar ^ 2).IsWeightedHomogeneous taggedMomentWeight 2 := by
    simpa using hu.pow 2
  have hNextX (j : ι) : (nextX j).IsWeightedHomogeneous taggedMomentWeight 1 :=
    (hx.C_mul a).add (hu.C_mul (noiseX j))
  have hNextY (j : ι) : (nextY j).IsWeightedHomogeneous taggedMomentWeight 2 :=
    (((hy.C_mul b).add (hxSq.C_mul quadratic)).add (hxu.C_mul (noiseXY j))).add
      (huSq.C_mul (noiseY j))
  refine ⟨∑ j, term j, IsWeightedHomogeneous.sum Finset.univ term _ ?_, ?_⟩
  · intro j _
    have h := (((hNextX j).pow r).C_mul (prob j)).mul ((hNextY j).pow t)
    simpa [term, Nat.nsmul_eq_mul, Nat.mul_comm t 2] using h
  · intro x y
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [term, nextX, nextY, xVar, yVar, unitVar, eval_sum, eval_add, eval_mul, eval_pow,
      h10, h20, h21]

end QuantumAlgorithmResearch.NsdeWiener
