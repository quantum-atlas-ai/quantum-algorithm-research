import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleAtomMinimaxWitness
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleAtomOrderWitness

open Filter Set
open scoped Topology
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The proven sech--Gaussian witness factor instantiates the abstract bound. -/
example (r : ℝ → ℝ) (hr : Tendsto r (𝓝[>] 0) (𝓝 2)) :
    Tendsto (fun x : ℝ => singleAtomMinimaxBound (r (x/2)) (singleAtomWitnessChi (x/2))/x^2)
      (𝓝[>] 0) (𝓝 (9/64 : ℝ)) :=
  singleAtomMinimax_quadratic_rescaled r singleAtomWitnessChi hr singleAtomWitnessChi_quadratic

/-- The unmixed limit has zero obstruction at every positive energy ratio. -/
example (r : ℝ) : singleAtomMinimaxBound r 1 = 0 := by simp [singleAtomMinimaxBound]

#print axioms singleAtomMinimax_necessary
#print axioms singleAtomMinimax_normalize
#print axioms singleAtomMinimax_quadratic
#print axioms singleAtomMinimax_quadratic_rescaled
#print axioms singleAtomMinimax_eventual_obstruction
