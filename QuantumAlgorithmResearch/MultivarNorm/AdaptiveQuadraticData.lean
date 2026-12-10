module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyData
/-! # Variable rational certificates on the unchanged quadratic access layout

Unlike the fixed Frobenius certificate, injection and collection both use
an adjustable rational amplitude. The guard bounds the actual operator norm.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Executable sufficient conditions; the zero-amplitude boundary is included. -/
def adaptiveQuadraticCheck (t d u v : ℚ) : Bool :=
  decide (0 ≤ t ∧ |u| ≤ 1 ∧ |v| ≤ 1 ∧ t ^ 2 + |d| ≤ 1)

/-- Internal transitions are independent rational input data. -/
def adaptiveQuadraticARat (u v : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,0,0; 0,u,0; 0,0,v]

def adaptiveQuadraticCRat (t : ℚ) : Fin 3 → ℚ := ![t,0,0]

/-- The complete response is generated, not supplied by the caller. -/
def adaptiveQuadraticHRat (t u v : ℚ) : List Bool → Fin 3 → ℚ
  | [] => ![t,0,0]
  | [false] => ![0,t*u,0]
  | [true] => ![0,0,t*v]
  | _ => 0

noncomputable def adaptiveQuadraticA (u v : ℚ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (adaptiveQuadraticARat u v).map (fun x => (x : ℂ))

noncomputable def adaptiveQuadraticC (t : ℚ) : Fin 3 → ℂ :=
  fun i => (adaptiveQuadraticCRat t i : ℂ)

noncomputable def adaptiveQuadraticH (t u v : ℚ) (w : List Bool) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun i => (adaptiveQuadraticHRat t u v w i : ℂ))

/-- The oracle frames and memory layout are unchanged, including reverse access. -/
noncomputable def adaptiveQuadraticWord {S : Type} [Fintype S] [DecidableEq S]
    (t u v : ℚ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  packingFeedbackWord (S := S) (packingMemoryWork (Fin 3) quadraticFrame)
    (packingMemorySaved (Fin 3) quadraticFrame) (adaptiveQuadraticH t u v) 2 D P

end QuantumAlgorithmResearch.MultivarNorm
