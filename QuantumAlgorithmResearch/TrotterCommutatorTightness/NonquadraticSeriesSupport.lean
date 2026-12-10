import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSpatialSupport
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingCoefficientSeries
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Exact formal conjugation and pruning use only the source-label commutant.
No tensor-factorization assertion or norm on polynomial rings is introduced. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff coefficientExp_add)
open scoped Classical BigOperators

def SeriesSpatialSupport {N : ℕ} (lo hi : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) : Prop :=
  ∀ n, SpatialSupport lo hi (PowerSeries.coeff n F)

def sourceSeriesExp {N : ℕ} (z : TaggedStage N) (a : ℝ) :
    PowerSeries (Joint (RegisterMatrix N)) := coefficientExp (taggedValue z) a

private theorem constantSeries_commute_iff {R : Type} [Ring R]
    (a : R) (F : PowerSeries R) :
    Commute (PowerSeries.C a) F ↔ ∀ n, Commute a (PowerSeries.coeff n F) := by
  constructor
  · intro h n
    have hc := congrArg (PowerSeries.coeff n) h.eq
    change a * PowerSeries.coeff n F = PowerSeries.coeff n F * a
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] using hc
  · intro h
    change PowerSeries.C a * F = F * PowerSeries.C a
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
    exact (h n).eq

private theorem series_commute_of_coeff_commute {R : Type} [Ring R]
    (F G : PowerSeries R)
    (h : ∀ i j, Commute (PowerSeries.coeff i F) (PowerSeries.coeff j G)) :
    Commute F G := by
  change F*G=G*F
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun ij _ => (ij.2,ij.1)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij _ kl _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro ij hij
    refine ⟨(ij.2,ij.1), ?_, rfl⟩
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij _
    exact (h ij.1 ij.2).eq

private theorem coefficientExp_commute_series {R : Type} [Ring R] [Algebra ℝ R]
    (z : R) (a : ℝ) (F : PowerSeries R)
    (h : ∀ n, Commute z (PowerSeries.coeff n F)) :
    Commute (coefficientExp z a) F := by
  apply series_commute_of_coeff_commute
  intro i j
  rw [coefficientExp_coeff]
  change (a^i/(i.factorial : ℝ)) • z^i * PowerSeries.coeff j F =
    PowerSeries.coeff j F * ((a^i/(i.factorial : ℝ)) • z^i)
  rw [smul_mul_assoc, mul_smul_comm, ((h j).pow_left i).eq]

/-- The coefficient predicate is exactly commutation with constant source series. -/
theorem seriesSpatialSupport_iff_commute_C {N : ℕ} (lo hi : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) :
    SeriesSpatialSupport lo hi F ↔
      ∀ u : SourceLabel N, ¬ labelTouches lo hi u →
        Commute (PowerSeries.C (labelJoint u)) F := by
  constructor
  · intro h u hu
    apply (constantSeries_commute_iff (labelJoint u) F).mpr
    intro n
    exact sub_eq_zero.mp (h n u hu)
  · intro h n u hu
    exact sub_eq_zero.mpr
      (((constantSeries_commute_iff (labelJoint u) F).mp (h u hu) n).eq)

theorem seriesSpatialSupport_mono {N : ℕ} (lo hi lo' hi' : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : SeriesSpatialSupport lo' hi' F :=
  fun n => spatialSupport_mono lo hi lo' hi' _ (hF n) hl hh

theorem seriesSpatialSupport_C {N : ℕ} (lo hi : ℕ)
    (q : Joint (RegisterMatrix N)) (hq : SpatialSupport lo hi q) :
    SeriesSpatialSupport lo hi (PowerSeries.C q) := by
  intro n u hu
  by_cases hn : n=0
  · subst n
    simpa only [PowerSeries.coeff_zero_C] using hq u hu
  · rw [PowerSeries.coeff_C, if_neg hn, mul_zero, zero_mul]
    change (0 : Joint (RegisterMatrix N))-0=0
    abel

theorem seriesSpatialSupport_mul {N : ℕ} (lo hi : ℕ)
    (F G : PowerSeries (Joint (RegisterMatrix N)))
    (hF : SeriesSpatialSupport lo hi F) (hG : SeriesSpatialSupport lo hi G) :
    SeriesSpatialSupport lo hi (F*G) := by
  apply (seriesSpatialSupport_iff_commute_C lo hi (F*G)).mpr
  intro u hu
  exact ((seriesSpatialSupport_iff_commute_C lo hi F).mp hF u hu).mul_right
    ((seriesSpatialSupport_iff_commute_C lo hi G).mp hG u hu)

/-- Every exponential coefficient stays in the source commutant of the gate interval. -/
theorem sourceSeriesExp_support {N : ℕ} (lo hi : ℕ) (z : TaggedStage N)
    (hz : labelInside lo hi z.2) (a : ℝ) :
    SeriesSpatialSupport lo hi (sourceSeriesExp z a) := by
  apply (seriesSpatialSupport_iff_commute_C lo hi (sourceSeriesExp z a)).mpr
  intro u hu
  apply (constantSeries_commute_iff (labelJoint u) (sourceSeriesExp z a)).mpr
  intro n
  change labelJoint u * PowerSeries.coeff n (coefficientExp (taggedValue z) a) =
    PowerSeries.coeff n (coefficientExp (taggedValue z) a) * labelJoint u
  rw [coefficientExp_coeff (taggedValue z) a n]
  have hc : Commute (labelJoint u) (taggedValue z) :=
    sub_eq_zero.mp (taggedValue_spatialSupport lo hi z hz u hu)
  change labelJoint u * ((a^n/(n.factorial : ℝ)) • (taggedValue z)^n) =
    ((a^n/(n.factorial : ℝ)) • (taggedValue z)^n) * labelJoint u
  rw [mul_smul_comm, smul_mul_assoc, (hc.pow_right n).eq]

/-- Both time signs are formal inverse factors over the joint noncommutative ring. -/
theorem sourceSeriesExp_inverse {N : ℕ} (z : TaggedStage N) (a : ℝ) :
    sourceSeriesExp z a * sourceSeriesExp z (-a) = 1 := by
  unfold sourceSeriesExp
  rw [coefficientExp_add, add_neg_cancel,
    TrotterNearOppositeResearch.coefficientExp_zero_time]

/-- A non-touching source gate is exactly absent from formal conjugation.
The result preserves every time and joint-parameter coefficient. -/
theorem series_prune_of_not_touches {N : ℕ} (lo hi : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F)
    (z : TaggedStage N) (hz : ¬ labelTouches lo hi z.2) (a : ℝ) :
    sourceSeriesExp z a * F * sourceSeriesExp z (-a) = F := by
  have hc : ∀ n, Commute (taggedValue z) (PowerSeries.coeff n F) := by
    intro n
    have h : labelJoint z.2 * PowerSeries.coeff n F =
        PowerSeries.coeff n F * labelJoint z.2 := sub_eq_zero.mp (hF n z.2 hz)
    change z.1 • labelJoint z.2 * PowerSeries.coeff n F =
      PowerSeries.coeff n F * (z.1 • labelJoint z.2)
    rw [smul_mul_assoc, mul_smul_comm, h]
  have he : Commute (sourceSeriesExp z a) F :=
    coefficientExp_commute_series (taggedValue z) a F hc
  rw [he.eq, mul_assoc, sourceSeriesExp_inverse, mul_one]

/-- A gate inside a containing interval preserves that interval's source commutant. -/
theorem seriesSpatialSupport_conjugation {N : ℕ} (lo hi lo' hi' : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') (z : TaggedStage N)
    (hz : labelInside lo' hi' z.2) (a : ℝ) :
    SeriesSpatialSupport lo' hi'
      (sourceSeriesExp z a * F * sourceSeriesExp z (-a)) :=
  seriesSpatialSupport_mul lo' hi' _ _
    (seriesSpatialSupport_mul lo' hi' _ _ (sourceSeriesExp_support lo' hi' z hz a)
      (seriesSpatialSupport_mono lo hi lo' hi' F hF hl hh))
    (sourceSeriesExp_support lo' hi' z hz (-a))

theorem seriesSpatialSupport_conjugation_hull {N : ℕ} (lo hi : ℕ)
    (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F)
    (z : TaggedStage N) (a : ℝ) :
    SeriesSpatialSupport (extendLo lo z.2) (extendHi hi z.2)
      (sourceSeriesExp z a * F * sourceSeriesExp z (-a)) :=
  seriesSpatialSupport_conjugation lo hi _ _ F hF
    (extend_interval_contains lo hi z.2).1
    (extend_interval_contains lo hi z.2).2.1 z
    (extend_interval_contains lo hi z.2).2.2 a

#print axioms SeriesSpatialSupport
#print axioms sourceSeriesExp
#print axioms seriesSpatialSupport_iff_commute_C
#print axioms seriesSpatialSupport_mono
#print axioms seriesSpatialSupport_C
#print axioms seriesSpatialSupport_mul
#print axioms sourceSeriesExp_support
#print axioms sourceSeriesExp_inverse
#print axioms series_prune_of_not_touches
#print axioms seriesSpatialSupport_conjugation
#print axioms seriesSpatialSupport_conjugation_hull
end TrotterNonquadraticResearch
