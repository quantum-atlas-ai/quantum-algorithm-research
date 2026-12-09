module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic

@[expose] public section

/-! Product differentiation in a real Hilbert space. A derivative jet is
differentiated via identities, not via upper bounds. -/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def energyJetTerm (v : ℕ → ℝ → E) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j, t => inner ℝ (v i t) (v j t)
  | d+1, i, j, t => energyJetTerm v d i (j+1) t + energyJetTerm v d (i+1) j t

private theorem energyJetTerm_deriv (v : ℕ → ℝ → E)
    (hv : ∀ i t, HasDerivAt (v i) (v (i+1) t) t) (d i j : ℕ) (t : ℝ) :
    HasDerivAt (energyJetTerm v d i j) (energyJetTerm v (d+1) i j t) t := by
  induction d generalizing i j with
  | zero => exact (hv i t).inner ℝ (hv j t)
  | succ d ih => exact HasDerivAt.add (ih i (j+1)) (ih (i+1) j)

private theorem iteratedDeriv_sq_norm_jet (v : ℕ → ℝ → E)
    (hv : ∀ i t, HasDerivAt (v i) (v (i+1) t) t) (d : ℕ) :
    iteratedDeriv d (fun t => ‖v 0 t‖^2) = energyJetTerm v d 0 0 := by
  induction d with
  | zero =>
    rw [iteratedDeriv_zero]
    exact funext fun t => (real_inner_self_eq_norm_sq _).symm
  | succ d ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (energyJetTerm_deriv v hv d 0 0 t).deriv

/-- Nonnegative scalar Leibniz majorant at arbitrary order. For order d
the expansion equals the binomial convolution of the two norm sequences. -/
def clockLeibnizCost (c : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => c i*c j
  | d+1,i,j => clockLeibnizCost c d i (j+1)+clockLeibnizCost c d (i+1) j

/-- At order d only vector-norm bounds through that same order are needed. -/
theorem clockEnergy_iteratedDeriv_le (v : ℕ → ℝ → E)
    (hv : ∀ i t, HasDerivAt (v i) (v (i+1) t) t) (d : ℕ) (t R : ℝ) (hR : 0≤R)
    (c : ℕ → ℝ) (hc : ∀ j≤d, 0≤c j)
    (h : ∀ j≤d, ‖v j t‖ ≤ c j * R) :
    |iteratedDeriv d (fun u => ‖v 0 u‖^2) t| ≤ clockLeibnizCost c d 0 0 * R^2 := by
  rw [iteratedDeriv_sq_norm_jet v hv]
  have hbound (b i j : ℕ) (hij : i+j+b≤d) :
      |energyJetTerm v b i j t| ≤ clockLeibnizCost c b i j * R^2 := by
    induction b generalizing i j with
    | zero =>
      calc
        _ ≤ ‖v i t‖ * ‖v j t‖ := abs_real_inner_le_norm _ _
        _ ≤ (c i*R)*(c j*R) := mul_le_mul (h _ (by omega)) (h _ (by omega))
          (norm_nonneg _) (mul_nonneg (hc _ (by omega)) hR)
        _ = _ := by simp only [clockLeibnizCost]; ring
    | succ b ih =>
      exact (abs_add_le _ _).trans ((add_le_add (ih i (j+1) (by omega))
        (ih (i+1) j (by omega))).trans_eq (by simp only [clockLeibnizCost,add_mul]))
  exact hbound d 0 0 (by omega)

/-- The exact 2:8:6 fourth-derivative constants. -/
theorem clockLeibnizCost_four (c : ℕ → ℝ) :
    clockLeibnizCost c 4 0 0 = 2*c 0*c 4+8*c 1*c 3+6*(c 2)^2 := by
  simp only [clockLeibnizCost, Nat.reduceAdd]
  ring

#print axioms clockEnergy_iteratedDeriv_le
end QuantumAlgorithmResearch.GibbsParentHamiltonian
