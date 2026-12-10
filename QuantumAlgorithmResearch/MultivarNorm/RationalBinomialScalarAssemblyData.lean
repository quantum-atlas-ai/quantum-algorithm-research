module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalData

@[expose] public section

open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Finite scalar packets and fixed wiring for the original auxiliary gate -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def binomialRationalCoupling (t : ℚ) (d : ℚ × ℚ) : ℚ × ℚ :=
  (d.1/(1-t^2), d.2/(1-t^2))

noncomputable def binomialPlaneFrame (right : Bool) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if i = (if j=0 then 1 else if right then 3 else 2) then 1 else 0

noncomputable def binomialMiddlePermutation : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,0,1; 0,1,0,0; 1,0,0,0; 0,0,1,0]

noncomputable def binomialApproxRotation (t : ℚ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v := binomialScalarSphere (t,0) N
  !![(v.2.2 : ℂ),(v.1 : ℂ); (v.1 : ℂ),-(v.2.2 : ℂ)]

noncomputable def binomialApproxPlane (right : Bool) (t : ℚ) (N : ℕ) :=
  binomialFrameExtension (binomialPlaneFrame right) (binomialApproxRotation t N)

noncomputable def binomialApproxMiddle (a : ℚ × ℚ) (N : ℕ) :=
  binomialMiddlePermutation * binomialFrameExtension (binomialPlaneFrame false) (binomialScalarGate a N)

noncomputable def binomialApproxPair (t : ℚ) (d : ℚ × ℚ) (N : ℕ) :=
  binomialApproxPlane false t N * binomialApproxMiddle (binomialRationalCoupling t d) N *
    binomialApproxPlane true t N

/-- Three rational sphere packets, fixed permutations and matrix arithmetic suffice. -/
noncomputable def binomialApproxSmall (t : ℚ) (d u : ℚ × ℚ) (N : ℕ) :=
  Qatlib.Foundations.PureStateMath.BornBridge.relabelGate binomialDilationEquiv.symm
    (Matrix.fromBlocks (binomialScalarGate u N) 0 0
      (Matrix.fromBlocks (binomialApproxPair t d N) 0 0 (binomialScalarDilation 0)))

noncomputable def binomialApproxNumericalGate (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :=
  binomialFrameExtension binomialDoubleFrame
    (binomialApproxSmall t d u (binomialScalarPrecisionGrid η))

end QuantumAlgorithmResearch.MultivarNorm
