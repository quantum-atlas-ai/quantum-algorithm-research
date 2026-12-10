module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # Executable rational certificate generation for a quadratic coefficient family

The Boolean guard is sufficient, not necessary, for this fixed realization.
Its rational arithmetic does not implement the subsequent ideal numerical gates.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- An executable sufficient certificate check; rejection is not an impossibility result. -/
def quadraticCertificateCheck (d xy yx : ℚ) : Bool :=
  decide (64 * yx ^ 2 + 256 * xy ^ 2 + d ^ 2 + 1/8 ≤ 1)

/-- Actual finite rational transition data generated from the two ordered coefficients. -/
def quadraticFamilyARat (xy yx : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,0,0; 0,8*yx,0; 0,0,16*xy]

/-- The full rational response is generated, including zero values at all longer words. -/
def quadraticFamilyHRat (xy yx : ℚ) : List Bool → Fin 3 → ℚ
  | [] => ![1/4,0,0]
  | [false] => ![0,2*yx,0]
  | [true] => ![0,0,4*xy]
  | _ => 0

/-- Embed the computed rational matrix into the existing complex representation. -/
noncomputable def quadraticFamilyA (xy yx : ℚ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (quadraticFamilyARat xy yx).map (fun r : ℚ => (r : ℂ))

/-- Embed the computed response rather than assuming its existence. -/
noncomputable def quadraticFamilyH (xy yx : ℚ) (w : List Bool) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun x => (quadraticFamilyHRat xy yx w x : ℂ))

noncomputable def quadraticFamilyPoly (d xy yx : ℚ) : NCPoly Bool :=
  Finsupp.single [] (d : ℂ) + Finsupp.single [false,true] (xy : ℂ) +
    Finsupp.single [true,false] (yx : ℂ)

noncomputable def quadraticFamilyTarget {S : Type} [Fintype S] [DecidableEq S]
    (d xy yx : ℚ) (A : Bool → Matrix S S ℂ) : Matrix S S ℂ :=
  (d : ℂ) • 1 + (xy : ℂ) • (A false * A true) + (yx : ℂ) • (A true * A false)

/-- Fixed original layout; the guard does not grant a different oracle. -/
noncomputable def quadraticFamilyWord {S : Type} [Fintype S] [DecidableEq S]
    (xy yx : ℚ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  packingFeedbackWord (S := S) (packingMemoryWork (Fin 3) quadraticFrame)
    (packingMemorySaved (Fin 3) quadraticFrame) (quadraticFamilyH xy yx) 2 D P

/-- A computable sufficient scale for every rational three-term quadratic. -/
def quadraticScale (d xy yx : ℚ) : ℚ :=
  2 * (1 + 8 * |yx| + 16 * |xy| + |d|)

end QuantumAlgorithmResearch.MultivarNorm
