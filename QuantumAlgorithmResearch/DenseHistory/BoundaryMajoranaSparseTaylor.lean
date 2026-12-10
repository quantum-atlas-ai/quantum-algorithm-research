import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAction
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable
set_option backward.isDefEq.respectTransparency false
/-!
Matrix-free actual rational Taylor actions for the original finite chain.
Each recursive state stores only three Array-backed rational Vectors: the
current term, its exponential partial sum, and its normalized-average sum.
Each new term calls the actual neighbor-only SparseAction.matvec once on
OLD term, then both accumulators reuse that same materialized new vector.
No dense matrix, real exponential or approximation law enters a constructor.

run r includes the terms 0,...,r. initializeAction N uses run(N-1), so N=0
and N=1 both return the initial source/source/source; N-term sum statements
therefore require N>0. produce uses N=p+2. The complete rational and real
finite-power identities below use dense matrices only on their proof side.
Signed tau, zero dimension, zero source and zero couplings are included.
There is no floor, outer doubling, analytic error, CPU/bit-cost or completed
G5 theorem. Local and full verification receipts are recorded by the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseTaylor

open Matrix
open BoundaryMajoranaSparseGenerator (Input n)
open BoundaryMajoranaTaylorTable (vectorView vectorTable matrixView)
open scoped Classical BigOperators Matrix.Norms.L2Operator

structure State (d : ℕ) where
  term : Vector ℚ d
  Eaction : Vector ℚ d
  aAction : Vector ℚ d
  deriving Repr

def initial {d : ℕ} (source : Vector ℚ d) : State d := ⟨source,source,source⟩

/-- The new index r is positive in run. This total standalone operation
still uses only signed rational arithmetic and actual stored vector data. -/
def step (x : Input) (τ : ℚ) (r : ℕ) (old : State (2*n x)) : State (2*n x) :=
  let nextTerm := vectorTable ((τ/(r : ℚ)) •
    vectorView (BoundaryMajoranaSparseAction.matvec x old.term))
  { term := nextTerm
    Eaction := vectorTable (vectorView old.Eaction+vectorView nextTerm)
    aAction := vectorTable (vectorView old.aAction+((r+1 : ℕ) : ℚ)⁻¹ • vectorView nextTerm) }

theorem step_term (x : Input) (τ : ℚ) (r : ℕ) (old : State (2*n x)) :
    vectorView (step x τ r old).term=(τ/(r : ℚ)) •
      (matrixView (BoundaryMajoranaSparseGenerator.table x)*ᵥvectorView old.term) := by
  simp only [step,BoundaryMajoranaTaylorTable.vectorView_table,
    BoundaryMajoranaSparseAction.matvec_eq_mulVec]

theorem step_Eaction (x : Input) (τ : ℚ) (r : ℕ) (old : State (2*n x)) :
    vectorView (step x τ r old).Eaction=
      vectorView old.Eaction+vectorView (step x τ r old).term := by
  simp only [step,BoundaryMajoranaTaylorTable.vectorView_table]

theorem step_aAction (x : Input) (τ : ℚ) (r : ℕ) (old : State (2*n x)) :
    vectorView (step x τ r old).aAction=vectorView old.aAction+
      ((r+1 : ℕ) : ℚ)⁻¹ • vectorView (step x τ r old).term := by
  simp only [step,BoundaryMajoranaTaylorTable.vectorView_table]

def run (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) : ℕ → State (2*n x)
  | 0 => initial source
  | r+1 => step x τ (r+1) (run x τ source r)

/-- Dense signed generator only in proof statements; step/run never call it. -/
def rationalGenerator (x : Input) (τ : ℚ) : Matrix (Fin (2*n x)) (Fin (2*n x)) ℚ :=
  τ • matrixView (BoundaryMajoranaSparseGenerator.table x)

theorem step_term_generator (x : Input) (τ : ℚ) (r : ℕ) (old : State (2*n x)) :
    vectorView (step x τ r old).term=(r : ℚ)⁻¹ •
      (rationalGenerator x τ*ᵥvectorView old.term) := by
  rw [step_term]
  simp only [rationalGenerator,Matrix.smul_mulVec,smul_smul,div_eq_mul_inv]
  rw [mul_comm τ ((r : ℚ)⁻¹)]

def termFormula (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) : Fin (2*n x) → ℚ :=
  (r.factorial : ℚ)⁻¹ • ((rationalGenerator x τ)^r*ᵥvectorView source)

def averageFormula (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) : Fin (2*n x) → ℚ :=
  ((r+1).factorial : ℚ)⁻¹ • ((rationalGenerator x τ)^r*ᵥvectorView source)

private theorem factorial_inverse_step (r : ℕ) :
    ((r+1 : ℕ) : ℚ)⁻¹*(r.factorial : ℚ)⁻¹=((r+1).factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ,Nat.cast_mul,_root_.mul_inv_rev]
  exact mul_comm _ _

theorem run_term (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    vectorView (run x τ source r).term=termFormula x τ source r := by
  induction r with
  | zero => simp [run,initial,termFormula]
  | succ r ih =>
    rw [run,step_term_generator,ih]
    unfold termFormula
    rw [Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec,← pow_succ',factorial_inverse_step]

private theorem term_average (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    ((r+1 : ℕ) : ℚ)⁻¹ • termFormula x τ source r=averageFormula x τ source r := by
  unfold termFormula averageFormula
  rw [smul_smul,factorial_inverse_step]

theorem run_Eaction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    vectorView (run x τ source r).Eaction=
      ∑ l ∈ Finset.range (r+1), termFormula x τ source l := by
  induction r with
  | zero => simp [run,initial,termFormula]
  | succ r ih =>
    have ht : vectorView (step x τ (r+1) (run x τ source r)).term=termFormula x τ source (r+1) :=
      run_term x τ source (r+1)
    rw [run,step_Eaction,ih,ht]
    exact (Finset.sum_range_succ _ _).symm

theorem run_aAction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    vectorView (run x τ source r).aAction=
      ∑ l ∈ Finset.range (r+1), averageFormula x τ source l := by
  induction r with
  | zero => simp [run,initial,averageFormula]
  | succ r ih =>
    have ht : vectorView (step x τ (r+1) (run x τ source r)).term=termFormula x τ source (r+1) :=
      run_term x τ source (r+1)
    rw [run,step_aAction,ih,ht,term_average]
    exact (Finset.sum_range_succ _ _).symm

def initializeAction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (N : ℕ) : State (2*n x) :=
  run x τ source (N-1)

theorem initialize_zero (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) :
    initializeAction x τ source 0=initial source := rfl

theorem initialize_one (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) :
    initializeAction x τ source 1=initial source := rfl

theorem initialize_Eaction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x))
    (N : ℕ) (hN : 0 < N) :
    vectorView (initializeAction x τ source N).Eaction=
      ∑ l ∈ Finset.range N, termFormula x τ source l := by
  have he : N-1+1=N := by omega
  simpa only [initializeAction,he] using run_Eaction x τ source (N-1)

theorem initialize_aAction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x))
    (N : ℕ) (hN : 0 < N) :
    vectorView (initializeAction x τ source N).aAction=
      ∑ l ∈ Finset.range N, averageFormula x τ source l := by
  have he : N-1+1=N := by omega
  simpa only [initializeAction,he] using run_aAction x τ source (N-1)

def produce (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (p : ℕ) : State (2*n x) :=
  initializeAction x τ source (p+2)

theorem produce_Eaction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (p : ℕ) :
    vectorView (produce x τ source p).Eaction=
      ∑ r ∈ Finset.range (p+2), termFormula x τ source r :=
  initialize_Eaction x τ source (p+2) (by omega)

theorem produce_aAction (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (p : ℕ) :
    vectorView (produce x τ source p).aAction=
      ∑ r ∈ Finset.range (p+2), averageFormula x τ source r :=
  initialize_aAction x τ source (p+2) (by omega)

/-- Proof-side real generator and source-action formulas. -/
noncomputable def realGenerator (x : Input) (τ : ℚ) : Matrix (Fin (2*n x)) (Fin (2*n x)) ℝ :=
  (τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x

theorem rationalGenerator_cast (x : Input) (τ : ℚ) :
    (rationalGenerator x τ).map (Rat.castHom ℝ)=realGenerator x τ := by
  ext i j
  change ((τ*BoundaryMajoranaSparseGenerator.tableEntry x i j : ℚ) : ℝ)=
    (τ : ℝ)*(BoundaryMajoranaSparseGenerator.tableEntry x i j : ℝ)
  exact Rat.cast_mul _ _

private theorem cast_power_entry (x : Input) (τ : ℚ) (r : ℕ) (i j : Fin (2*n x)) :
    (((rationalGenerator x τ)^r) i j : ℝ)=((realGenerator x τ)^r) i j := by
  have hh := Matrix.map_pow (rationalGenerator x τ) (Rat.castHom ℝ) r
  rw [rationalGenerator_cast] at hh
  simpa only [Matrix.map_apply,Rat.coe_castHom] using
    congrArg (fun M : Matrix (Fin (2*n x)) (Fin (2*n x)) ℝ => M i j) hh

private theorem cast_termFormula (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    (fun i => (termFormula x τ source r i : ℝ))=
      (r.factorial : ℝ)⁻¹ •
        ((realGenerator x τ)^r*ᵥBoundaryMajoranaSparseAction.realView source) := by
  funext i
  simp only [termFormula,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,cast_power_entry,
    BoundaryMajoranaSparseAction.realView]

private theorem cast_averageFormula (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (r : ℕ) :
    (fun i => (averageFormula x τ source r i : ℝ))=
      ((r+1).factorial : ℝ)⁻¹ •
        ((realGenerator x τ)^r*ᵥBoundaryMajoranaSparseAction.realView source) := by
  funext i
  simp only [averageFormula,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,cast_power_entry,
    BoundaryMajoranaSparseAction.realView]

theorem produce_Eaction_real (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (p : ℕ) :
    BoundaryMajoranaSparseAction.realView (produce x τ source p).Eaction=
      ∑ r ∈ Finset.range (p+2), (r.factorial : ℝ)⁻¹ •
        (((τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x)^r*ᵥ
          BoundaryMajoranaSparseAction.realView source) := by
  funext i
  change (vectorView (produce x τ source p).Eaction i : ℝ)=_
  rw [produce_Eaction]
  simp only [Finset.sum_apply,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (cast_termFormula x τ source r) i

theorem produce_aAction_real (x : Input) (τ : ℚ) (source : Vector ℚ (2*n x)) (p : ℕ) :
    BoundaryMajoranaSparseAction.realView (produce x τ source p).aAction=
      ∑ r ∈ Finset.range (p+2), ((r+1).factorial : ℝ)⁻¹ •
        (((τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x)^r*ᵥ
          BoundaryMajoranaSparseAction.realView source) := by
  funext i
  change (vectorView (produce x τ source p).aAction i : ℝ)=_
  rw [produce_aAction]
  simp only [Finset.sum_apply,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (cast_averageFormula x τ source r) i

theorem stored_shape (x : Input) (s : State (2*n x)) :
    s.term.toArray.size=2*n x ∧ s.Eaction.toArray.size=2*n x ∧ s.aAction.toArray.size=2*n x :=
  ⟨s.term.size_toArray,s.Eaction.size_toArray,s.aAction.size_toArray⟩

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseTaylor
