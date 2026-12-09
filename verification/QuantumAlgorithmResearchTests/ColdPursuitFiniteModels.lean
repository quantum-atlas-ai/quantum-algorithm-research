module

import QuantumAlgorithmResearch.WeldedTreePath.Witness

namespace QuantumAlgorithmResearchTests.ColdPursuitFiniteModels

open QuantumAlgorithmResearch

open WeldedTreePath in
theorem weldedPathReconstruction (n : Nat) (hn : 2 ≤ n) (word : List Color)
    (hw : word ∈ colorWords n) :
    (dbOf word).length = n ∧ acceptsPath (dbOf word) (labelSeq word) :=
  ⟨(witness_reconstruction_tight n hn word hw).2.1, (witness_reconstruction_tight n hn word hw).2.2.1⟩

end QuantumAlgorithmResearchTests.ColdPursuitFiniteModels
