module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # Reenter through port one to use the original weighted y corner

The source F and physical input/output frames are unchanged. The response
starts at port one, visits port zero, and is collected at port one.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def reenteredQuadraticA (u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![u,0,0; 0,0,0; 0,0,0]

noncomputable def reenteredQuadraticC (t : ℝ) : Fin 3 → ℂ := ![0,(t : ℂ),0]

/-- The factor two is from quadraticF true, not a stronger oracle. -/
noncomputable def reenteredQuadraticH (t : ℝ) (u : ℂ) :
    List Bool → EuclideanSpace ℂ (Fin 3)
  | [] => WithLp.toLp 2 ![0,(t : ℂ),0]
  | [true] => WithLp.toLp 2 ![2*(t : ℂ)*u,0,0]
  | _ => 0

noncomputable def reenteredQuadraticPoly (d z : ℂ) : NCPoly Bool :=
  Finsupp.single [] d + Finsupp.single [false,true] z

noncomputable def reenteredQuadraticTarget {S : Type} [Fintype S] [DecidableEq S]
    (d z : ℂ) (A : Bool → Matrix S S ℂ) : Matrix S S ℂ :=
  d • 1 + z • (A false * A true)

/-- The existing counted feedback construction consumes the new response. -/
noncomputable def reenteredQuadraticWord {S : Type} [Fintype S] [DecidableEq S]
    (t : ℝ) (u : ℂ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  packingFeedbackWord (S := S) (packingMemoryWork (Fin 3) quadraticFrame)
    (packingMemorySaved (Fin 3) quadraticFrame) (reenteredQuadraticH t u) 2 D P

end QuantumAlgorithmResearch.MultivarNorm
