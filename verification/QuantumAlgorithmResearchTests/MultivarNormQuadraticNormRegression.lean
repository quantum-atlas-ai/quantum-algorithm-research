import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticFilter
import Qatlib.Concepts.BlockEncoding.Postselection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Exact original-domain norm and the remaining variable-template limitation. -/
namespace Tests.MultivarNormQuadraticNorm
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example :
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 → ‖A false * A true‖ ≤ 1/2) ∧
    ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
      (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
        Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          packingJointBlock quadraticF quadraticSharpTuple ∧
      ‖quadraticSharpTuple false * quadraticSharpTuple true‖ = 1/2 := quadratic_xy_joint_norm

example : ∀ (t u v β : ℚ), 0 < β → adaptiveQuadraticCheck t 0 u v = true →
    t^2*v = 1/β → 1 ≤ β := adaptive_quadratic_xy_scale_floor

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_xy_joint_norm
#print axioms QuantumAlgorithmResearch.MultivarNorm.adaptive_quadratic_xy_scale_floor
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_raw_domain_iff

example : quadraticSharpTuple false * quadraticSharpTuple true ≠
    quadraticSharpTuple true * quadraticSharpTuple false := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [quadraticSharpTuple, Matrix.mul_apply, Fin.sum_univ_succ] at he

-- No certificate in this family attains (1+tau)*B when tau<1 and B_xy=1/2.
example (t u v β τ : ℚ) (hβ : 0 < β) (hτ : τ < 1)
    (hc : adaptiveQuadraticCheck t 0 u v = true) (he : t^2*v = 1/β) :
    ¬ β ≤ (1+τ)*(1/2) := by
  have h := adaptive_quadratic_xy_scale_floor t u v β hβ hc he
  linarith

-- Empty signal dimensions are included rather than ruled out by a nonempty hypothesis.
example (A : Bool → Matrix (Fin 0) (Fin 0) ℂ)
    (hA : ‖packingJointBlock quadraticF A‖ ≤ 1) : ‖A false * A true‖ ≤ 1/2 :=
  quadratic_xy_norm_bound A hA

-- The original oracle predicate, not a different row-access model, implies the bound.
example {S : Type} [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (quadraticFrame.kronecker (1 : Matrix S S ℂ))ᴴ * U *
      quadraticFrame.kronecker (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    ‖A false * A true‖ ≤ 1/2 :=
  quadratic_xy_norm_bound A ((quadratic_raw_domain_iff A).mp ⟨U,hU,hs⟩)

#eval adaptiveQuadraticCheck 1 0 0 1
example : adaptiveQuadraticCheck 1 0 0 1 = true := by norm_num [adaptiveQuadraticCheck]

-- The boundary certificate produces xy itself on the sharp physical tuple.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF quadraticSharpTuple ∧
    let cs := adaptiveQuadraticWord (S := Fin 2) 1 0 1 D P
    let E := quadraticExternal (S := Fin 2)
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 1/4 := by
  obtain ⟨D,P,h⟩ := adaptive_quadratic_filter 1 0 0 1 (by norm_num [adaptiveQuadraticCheck])
  obtain ⟨_,U,hU,hs,_⟩ := quadratic_xy_joint_norm
  obtain ⟨_,hw,hq,hg,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  refine ⟨D,P,U,hU,hs,hw,hq,hg,?_⟩
  have hv : quadraticFamilyTarget 0 ((1 : ℚ)^2*1) (2*1^2*0) quadraticSharpTuple *ᵥ
      Pi.single 0 1 = (1/2 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [quadraticFamilyTarget, quadraticSharpTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  rw [(hb (Pi.single 0 1)).2.1, hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

end Tests.MultivarNormQuadraticNorm
