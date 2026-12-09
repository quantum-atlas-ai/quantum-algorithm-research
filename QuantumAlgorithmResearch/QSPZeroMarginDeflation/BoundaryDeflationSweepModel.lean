module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Candidate locations are not multiplicities. Each actual extraction discovers
its own count; the returned factor list is constructed from these counts.
Duplicates and nonroots are allowed. There is no root-location oracle here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure BoundaryDeflationSweepResult where
  residue : BoundaryReinsertionPacket
  roots : List GaussianIntegerFraction

/-- Only this call's recovered count controls repetition in the output root table. -/
def boundaryDeflationSweep (a : BoundaryReinsertionPacket) :
    List GaussianIntegerFraction → BoundaryDeflationSweepResult
  | [] => ⟨a,[]⟩
  | r :: rs =>
    let h := boundaryDeflationExtract a r
    let t := boundaryDeflationSweep h.residue rs
    ⟨t.residue,List.replicate h.removed r ++ t.roots⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
