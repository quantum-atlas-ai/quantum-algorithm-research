import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseTaylor
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorAverage
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDoublingStability
set_option backward.isDefEq.respectTransparency false
/-!
One actual matrix-free small-time step with two stored signed integer vectors.
The Taylor action is produced once from the OLD decoded u. Both new fields
share that same materialized Taylor result; the integral update adds tau times
its normalized average to the OLD decoded v. Only outer outputs are floored.
No dense table, real exp/integral, numerical endpoint or action law enters
the constructor. Exact dense Taylor formulas are consumed only in proofs.

The local analytic premises norm(tau L)<=1/2 and norm(OLD u)<=2 are explicit
middle-layer bounds, not a claimed completed original-input ODE bootstrap.
All error norms are real Euclidean vector norms. Negative tau, negative floor
numerators, dimension zero and precision zero are total. No CPU/bit theorem
or global precision/failure-probability claim is made here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseStep

open Matrix
open BoundaryMajoranaSparseGenerator (Input n)
open BoundaryMajoranaTaylorTable (vectorView vectorTable)
open BoundaryMajoranaDoublingStability (vectorNorm vectorNorm_sub_triangle
  vectorNorm_smul vectorNorm_mulVec)
open scoped BigOperators Matrix.Norms.L2Operator

structure State (d : ℕ) where
  u : Vector ℤ d
  v : Vector ℤ d
  deriving Repr

/-- Actually materialize the rational dyadic decode, with a shared scale. -/
def decodeVector {d : ℕ} (p : ℕ) (z : Vector ℤ d) : Vector ℚ d :=
  let S : ℚ := 2^p
  Vector.ofFn (fun i => (z[i.val] : ℚ)/S)

/-- Signed integer floor, never truncation-to-zero or toNat. -/
def roundVector {d : ℕ} (p : ℕ) (q : Vector ℚ d) : Vector ℤ d :=
  let S : ℚ := 2^p
  Vector.ofFn (fun i => ⌊S*vectorView q i⌋)

theorem decode_entry {d : ℕ} (p : ℕ) (z : Vector ℤ d) (i : Fin d) :
    vectorView (decodeVector p z) i = (z[i.val] : ℚ)/(2 : ℚ)^p := by
  simp only [decodeVector, vectorView, Vector.getElem_ofFn]

theorem round_entry {d : ℕ} (p : ℕ) (q : Vector ℚ d) (i : Fin d) :
    (roundVector p q)[i.val] = ⌊(2 : ℚ)^p*vectorView q i⌋ := by
  simp only [roundVector, Vector.getElem_ofFn]

def decodedU {d : ℕ} (p : ℕ) (old : State d) : Vector ℚ d := decodeVector p old.u
def decodedV {d : ℕ} (p : ℕ) (old : State d) : Vector ℚ d := decodeVector p old.v

/-- Actual rational addition of the signed local integral increment. -/
def increment {d : ℕ} (τ : ℚ) (oldV averageAction : Vector ℚ d) : Vector ℚ d :=
  vectorTable (vectorView oldV+τ • vectorView averageAction)

/-- A stand-alone name for the same stored Taylor action used by step. -/
def localTaylor (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    BoundaryMajoranaSparseTaylor.State (2*n x) :=
  BoundaryMajoranaSparseTaylor.produce x τ (decodedU p old) p

/-- Both outputs use this one OLD source and this one Taylor result. The
NEW u is not read when constructing the NEW integral vector. -/
def step (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) : State (2*n x) :=
  let oldU := decodedU p old
  let oldV := decodedV p old
  let approx := BoundaryMajoranaSparseTaylor.produce x τ oldU p
  { u := roundVector p approx.Eaction
    v := roundVector p (increment τ oldV approx.aAction) }

theorem decode_round_entry {d : ℕ} (p : ℕ) (q : Vector ℚ d) (i : Fin d) :
    vectorView (decodeVector p (roundVector p q)) i =
      FilteredEvolution.Clock.dyadicRound p (vectorView q i) := by
  simp only [decodeVector, roundVector, vectorView, Vector.getElem_ofFn,
    FilteredEvolution.Clock.dyadicRound]

theorem step_decodeU (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    vectorView (decodedU p (step x τ p old)) = fun i =>
      FilteredEvolution.Clock.dyadicRound p (vectorView (localTaylor x τ p old).Eaction i) := by
  funext i
  change vectorView (decodeVector p (roundVector p (localTaylor x τ p old).Eaction)) i = _
  exact decode_round_entry p _ i

theorem step_decodeV (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    vectorView (decodedV p (step x τ p old)) = fun i =>
      FilteredEvolution.Clock.dyadicRound p
        (vectorView (decodedV p old) i+τ*vectorView (localTaylor x τ p old).aAction i) := by
  funext i
  change vectorView (decodeVector p (roundVector p
    (increment τ (decodedV p old) (localTaylor x τ p old).aAction))) i = _
  rw [decode_round_entry]
  simp only [increment, BoundaryMajoranaTaylorTable.vectorView_table,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem stored_shape {d : ℕ} (old : State d) :
    old.u.toArray.size=d ∧ old.v.toArray.size=d :=
  ⟨old.u.size_toArray,old.v.size_toArray⟩

noncomputable def realU {d : ℕ} (p : ℕ) (old : State d) : Fin d → ℝ :=
  BoundaryMajoranaSparseAction.realView (decodedU p old)

noncomputable def realV {d : ℕ} (p : ℕ) (old : State d) : Fin d → ℝ :=
  BoundaryMajoranaSparseAction.realView (decodedV p old)

theorem increment_real {d : ℕ} (τ : ℚ) (v a : Vector ℚ d) :
    BoundaryMajoranaSparseAction.realView (increment τ v a) =
      BoundaryMajoranaSparseAction.realView v+
        (τ : ℝ) • BoundaryMajoranaSparseAction.realView a := by
  funext i
  simp only [BoundaryMajoranaSparseAction.realView, increment,
    BoundaryMajoranaTaylorTable.vectorView_table, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Rat.cast_add, Rat.cast_mul]

theorem round_entry_error_real {d : ℕ} (p : ℕ) (q : Vector ℚ d) (i : Fin d) :
    |BoundaryMajoranaSparseAction.realView (decodeVector p (roundVector p q)) i-
      BoundaryMajoranaSparseAction.realView q i| ≤ 1/(2 : ℝ)^p := by
  change |(vectorView (decodeVector p (roundVector p q)) i : ℝ)-
    (vectorView q i : ℝ)| ≤ _
  rw [decode_round_entry]
  have hh := (Rat.cast_le (K := ℝ)).mpr
    (FilteredEvolution.Clock.dyadicRound_error p (vectorView q i))
  push_cast at hh
  calc
    _ = |(vectorView q i : ℝ)-(FilteredEvolution.Clock.dyadicRound p (vectorView q i) : ℝ)| :=
      abs_sub_comm _ _
    _ ≤ _ := hh

/-- Genuine full Euclidean signed-floor residual; no coordinate-error law
is supplied by the caller, and the empty-dimensional case is included. -/
theorem round_norm {d : ℕ} (p : ℕ) (q : Vector ℚ d) :
    vectorNorm (BoundaryMajoranaSparseAction.realView (decodeVector p (roundVector p q))-
      BoundaryMajoranaSparseAction.realView q) ≤ ((d : ℝ)+1)/(2 : ℝ)^p := by
  have hh := BoundaryMajoranaDyadicRoundNorm.vector_norm_le_of_abs_coordinate
    (BoundaryMajoranaSparseAction.realView (decodeVector p (roundVector p q))-
      BoundaryMajoranaSparseAction.realView q)
    (1/(2 : ℝ)^p) (by positivity) (round_entry_error_real p q)
  simpa only [vectorNorm, div_eq_mul_inv, one_mul] using hh

theorem step_u_round_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    vectorNorm (realU p (step x τ p old)-
      BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).Eaction) ≤
        (((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p := by
  change vectorNorm (BoundaryMajoranaSparseAction.realView
    (decodeVector p (roundVector p (localTaylor x τ p old).Eaction))-
      BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).Eaction) ≤ _
  exact round_norm p _

theorem step_v_round_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    vectorNorm (realV p (step x τ p old)-
      (realV p old+(τ : ℝ) •
        BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).aAction)) ≤
      (((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p := by
  have hh := round_norm p (increment τ (decodedV p old) (localTaylor x τ p old).aAction)
  rw [increment_real] at hh
  exact hh

private theorem norm_sub_rev {d : ℕ} (a b : Fin d → ℝ) :
    vectorNorm (a-b)=vectorNorm (b-a) :=
  _root_.norm_sub_rev (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b)

theorem localTaylor_Eaction (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).Eaction =
      BoundaryMajoranaRealTaylor.taylorSum
        ((τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x) (p+2)*ᵥrealU p old := by
  rw [localTaylor, BoundaryMajoranaSparseTaylor.produce_Eaction_real]
  simp only [BoundaryMajoranaRealTaylor.taylorSum, Matrix.sum_mulVec, Matrix.smul_mulVec,
    realU]

theorem localTaylor_aAction (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x)) :
    BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).aAction =
      BoundaryMajoranaTaylorAverage.averagePolynomial
        ((τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x) (p+2) (realU p old) := by
  rw [localTaylor, BoundaryMajoranaSparseTaylor.produce_aAction_real]
  rfl

/-- Full local Taylor-action error on the actual OLD decoded vector. -/
theorem taylor_u_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (hL : ‖(τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2)
    (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).Eaction-
      BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaSparseGenerator.realMatrix x)
        (τ : ℝ)*ᵥrealU p old) ≤ 1/(2 : ℝ)^p := by
  let A := (τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x
  let P := BoundaryMajoranaRealTaylor.taylorSum A (p+2)
  have ht : ‖P-NormedSpace.exp A‖ ≤ 1/(2*(2 : ℝ)^p) := by
    rw [_root_.norm_sub_rev]
    exact BoundaryMajoranaRealTaylor.exp_taylor_half A p hL
  rw [localTaylor_Eaction]
  change vectorNorm (P*ᵥrealU p old-NormedSpace.exp A*ᵥrealU p old) ≤ _
  rw [← Matrix.sub_mulVec]
  calc
    _ ≤ ‖P-NormedSpace.exp A‖*vectorNorm (realU p old) := vectorNorm_mulVec _ _
    _ ≤ (1/(2*(2 : ℝ)^p))*2 :=
      mul_le_mul ht hu (BoundaryMajoranaDoublingStability.vectorNorm_nonneg _) (by positivity)
    _ = 1/(2 : ℝ)^p := by field_simp

/-- Normalized average error for the same actual Taylor source, uniformly
for signed tau. There is no division by tau or by the generator. -/
theorem taylor_a_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (hL : ‖(τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2)
    (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).aAction-
      BoundaryMajoranaExactDoubling.average (BoundaryMajoranaSparseGenerator.realMatrix x)
        (τ : ℝ) (realU p old)) ≤ 1/(2 : ℝ)^p := by
  have ht := BoundaryMajoranaTaylorAverage.signed_time_average_error
    (BoundaryMajoranaSparseGenerator.realMatrix x) (τ : ℝ) p (realU p old) hL
  rw [localTaylor_aAction, norm_sub_rev]
  calc
    _ ≤ (1/(2*(2 : ℝ)^p))*vectorNorm (realU p old) := ht
    _ ≤ (1/(2*(2 : ℝ)^p))*2 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 1/(2 : ℝ)^p := by field_simp

/-- The actual newly stored u: floor residual plus the true exp-series tail. -/
theorem step_u_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (hL : ‖(τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2)
    (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (realU p (step x τ p old)-
      BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaSparseGenerator.realMatrix x)
        (τ : ℝ)*ᵥrealU p old) ≤
      (((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p+1/(2 : ℝ)^p := by
  exact (vectorNorm_sub_triangle _
    (BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).Eaction) _).trans
      (add_le_add (step_u_round_error x τ p old) (taylor_u_error x τ p old hL hu))

/-- The actual newly stored integral vector. Its local true target retains
OLD v and OLD u, and multiplication by signed tau is paid by abs(tau). -/
theorem step_v_error (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (hL : ‖(τ : ℝ) • BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ 1/2)
    (hu : vectorNorm (realU p old) ≤ 2) :
    vectorNorm (realV p (step x τ p old)-
      (realV p old+(τ : ℝ) •
        BoundaryMajoranaExactDoubling.average (BoundaryMajoranaSparseGenerator.realMatrix x)
          (τ : ℝ) (realU p old))) ≤
      (((2*n x : ℕ) : ℝ)+1)/(2 : ℝ)^p+|(τ : ℝ)|/(2 : ℝ)^p := by
  let a := BoundaryMajoranaSparseAction.realView (localTaylor x τ p old).aAction
  let b := BoundaryMajoranaExactDoubling.average (BoundaryMajoranaSparseGenerator.realMatrix x)
    (τ : ℝ) (realU p old)
  have he : (realV p old+(τ : ℝ) • a)-(realV p old+(τ : ℝ) • b) =
      (τ : ℝ) • (a-b) := by
    funext i
    change realV p old i+(τ : ℝ)*a i-(realV p old i+(τ : ℝ)*b i) =
      (τ : ℝ)*(a i-b i)
    ring
  have hh : vectorNorm ((realV p old+(τ : ℝ) • a)-(realV p old+(τ : ℝ) • b)) ≤
      |(τ : ℝ)|/(2 : ℝ)^p := by
    rw [he, vectorNorm_smul]
    exact (mul_le_mul_of_nonneg_left (taylor_a_error x τ p old hL hu)
      (abs_nonneg (τ : ℝ))).trans_eq (by rw [mul_one_div])
  exact (vectorNorm_sub_triangle _ (realV p old+(τ : ℝ) • a) _).trans
    (add_le_add (step_v_round_error x τ p old) hh)

theorem step_zero_chain (x : Input) (τ : ℚ) (p : ℕ) (old : State (2*n x))
    (hn : n x = 0) :
    (step x τ p old).u.toArray = #[] ∧ (step x τ p old).v.toArray = #[] := by
  constructor <;> apply Array.eq_empty_of_size_eq_zero <;>
    rw [Vector.size_toArray, hn, mul_zero]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseStep
