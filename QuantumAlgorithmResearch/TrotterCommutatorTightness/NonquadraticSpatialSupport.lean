import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticIntervalGeometry
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticEpsilonShift
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPairBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Spatial support is proved for the epsilon residues of actual labelled
commutators. Nonzero outer steps must touch the previous interval. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def SpatialSupport {N : ℕ} (lo hi : ℕ) (p : Joint (RegisterMatrix N)) : Prop :=
  ∀ u : SourceLabel N, ¬ labelTouches lo hi u → labelJoint u*p-p*labelJoint u=0

private theorem commute_of_comm_zero {N : ℕ} (p q : Joint (RegisterMatrix N))
    (h : p*q-q*p=0) : Commute p q := sub_eq_zero.mp h

private theorem comm_zero_commutator {N : ℕ} (p q r : Joint (RegisterMatrix N))
    (hq : p*q-q*p=0) (hr : p*r-r*p=0) :
    p*(q*r-r*q)-(q*r-r*q)*p=0 := by
  have hq' := commute_of_comm_zero p q hq
  have hr' := commute_of_comm_zero p r hr
  have hqr := (hq'.mul_right hr').eq
  have hrq := (hr'.mul_right hq').eq
  have hleft : p*(q*r-r*q)=p*(q*r)-p*(r*q) := by
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_mul, Polynomial.coeff_sub]
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hright : (q*r-r*q)*p=(q*r)*p-(r*q)*p := by
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_mul, Polynomial.coeff_sub]
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hleft, hright, hqr, hrq]
  abel

theorem source_comm_zero_of_not_potential {N : ℕ} (u s : SourceLabel N)
    (h : ¬ potentialPair u s) : labelJoint u*labelJoint s-labelJoint s*labelJoint u=0 := by
  rw [labelJoint_commutator_epsilonShift,
    sourcePairCore_eq_zero_of_not_potential u s h, epsilonShift_zero]

theorem labelJoint_spatialSupport {N : ℕ} (lo hi : ℕ) (s : SourceLabel N)
    (hs : labelInside lo hi s) : SpatialSupport lo hi (labelJoint s) := by
  intro u hu
  exact source_comm_zero_of_not_potential u s
    (not_potentialPair_of_not_touches lo hi u s hs hu)

theorem spatialSupport_smul {N : ℕ} (lo hi : ℕ) (p : Joint (RegisterMatrix N))
    (hp : SpatialSupport lo hi p) (r : ℝ) : SpatialSupport lo hi (r • p) := by
  intro u hu
  have hc := (commute_of_comm_zero _ _ (hp u hu)).eq
  simp only [mul_smul_comm, smul_mul_assoc, hc]
  abel

theorem spatialSupport_mono {N : ℕ} (lo hi lo' hi' : ℕ)
    (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p)
    (hl : lo'≤lo) (hh : hi≤hi') : SpatialSupport lo' hi' p := by
  intro u hu
  exact hp u (fun ht => hu (labelTouches_mono lo hi lo' hi' u hl hh ht))

/-- Cancellation is by the injectivity of the formal epsilon shift, not by
assuming epsilon is nonzero or that the matrix ring has no zero divisors. -/
theorem sourcePairCore_spatialSupport {N : ℕ} (s t : SourceLabel N) :
    SpatialSupport (min (labelLo s) (labelLo t)) (max (labelHi s) (labelHi t))
      (sourcePairCore s t) := by
  let lo := min (labelLo s) (labelLo t)
  let hi := max (labelHi s) (labelHi t)
  have hs := labelJoint_spatialSupport lo hi s (labels_inside_hull s t).1
  have ht := labelJoint_spatialSupport lo hi t (labels_inside_hull s t).2
  intro u hu
  apply (epsilonShift_commutator_eq_zero_iff (labelJoint u) (sourcePairCore s t)).mp
  rw [← labelJoint_commutator_epsilonShift]
  exact comm_zero_commutator _ _ _ (hs u hu) (ht u hu)

theorem taggedValue_spatialSupport {N : ℕ} (lo hi : ℕ) (z : TaggedStage N)
    (hz : labelInside lo hi z.2) : SpatialSupport lo hi (taggedValue z) :=
  spatialSupport_smul lo hi _ (labelJoint_spatialSupport lo hi z.2 hz) z.1

theorem spatialSupport_tagged_commutator {N : ℕ} (lo hi : ℕ)
    (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p) (z : TaggedStage N) :
    SpatialSupport (extendLo lo z.2) (extendHi hi z.2)
      (taggedValue z*p-p*taggedValue z) := by
  have he := extend_interval_contains lo hi z.2
  have hps := spatialSupport_mono lo hi _ _ p hp he.1 he.2.1
  have hzs := taggedValue_spatialSupport _ _ z he.2.2
  intro u hu
  exact comm_zero_commutator _ _ _ (hzs u hu) (hps u hu)

theorem tagged_commutator_eq_zero_of_not_touches {N : ℕ} (lo hi : ℕ)
    (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p) (z : TaggedStage N)
    (hz : ¬ labelTouches lo hi z.2) : taggedValue z*p-p*taggedValue z=0 := by
  have hc := (commute_of_comm_zero _ _ (hp z.2 hz)).eq
  simp only [taggedValue, smul_mul_assoc, mul_smul_comm, hc]
  abel

def taggedAdList {N : ℕ} : List (TaggedStage N) → Joint (RegisterMatrix N) → Joint (RegisterMatrix N)
  | [],p => p
  | z::zs,p => taggedAdList zs (taggedValue z*p-p*taggedValue z)

@[simp] theorem taggedAdList_zero {N : ℕ} (zs : List (TaggedStage N)) :
    taggedAdList zs (0 : Joint (RegisterMatrix N))=0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have he : (0 : Joint (RegisterMatrix N))-0=0 := by abel
    simpa only [taggedAdList, mul_zero, zero_mul, he] using ih

/-- No width bound is assumed for an intermediate step. It follows from
nonvanishing of the final expression and exact disjoint commutation. -/
theorem taggedAdList_spatialSupport {N : ℕ} (zs : List (TaggedStage N))
    (lo hi : ℕ) (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p)
    (hlohi : lo≤hi) (hne : taggedAdList zs p ≠ 0) :
    ∃ lo' hi', lo'≤hi' ∧ hi'-lo'≤hi-lo+zs.length ∧
      SpatialSupport lo' hi' (taggedAdList zs p) := by
  induction zs generalizing lo hi p with
  | nil => exact ⟨lo,hi,hlohi,by simp, hp⟩
  | cons z zs ih =>
    have hz : labelTouches lo hi z.2 := by
      by_contra hz
      have he := tagged_commutator_eq_zero_of_not_touches lo hi p hp z hz
      exact hne (by rw [taggedAdList, he, taggedAdList_zero])
    have hwidth := extend_width_le lo hi z.2 hlohi hz
    have hsupport := spatialSupport_tagged_commutator lo hi p hp z
    obtain ⟨lo',hi',horder,hsize,hs⟩ := ih _ _ _ hsupport
      (extend_interval_ordered lo hi z.2 hlohi) hne
    refine ⟨lo',hi',horder,?_,hs⟩
    simp only [List.length_cons]
    omega

def nestedResidue {N : ℕ} (a b : TaggedStage N) (zs : List (TaggedStage N)) :
    Joint (RegisterMatrix N) := taggedAdList zs (taggedPairCore b a)

/-- Actual source-derived residues, with the [b,a] inner orientation of
pfNestedCommList. The interval and its width are outputs, not hypotheses. -/
theorem nestedResidue_locality {N : ℕ} (a b : TaggedStage N)
    (zs : List (TaggedStage N)) (hne : nestedResidue a b zs ≠ 0) :
    ∃ lo hi, lo≤hi ∧ hi-lo≤2+zs.length ∧
      SpatialSupport lo hi (nestedResidue a b zs) ∧
      (touchingLabels N lo hi).card≤7+3*zs.length := by
  have hp : potentialPair b.2 a.2 := by
    by_contra hn
    have he : taggedPairCore b a=0 := by
      simp only [taggedPairCore, sourcePairCore_eq_zero_of_not_potential b.2 a.2 hn,
        smul_zero]
    exact hne (by rw [nestedResidue, he, taggedAdList_zero])
  let lo := min (labelLo b.2) (labelLo a.2)
  let hi := max (labelHi b.2) (labelHi a.2)
  have hs : SpatialSupport lo hi (taggedPairCore b a) :=
    spatialSupport_smul lo hi _ (sourcePairCore_spatialSupport b.2 a.2) _
  have horder : lo≤hi := by
    have he := (labels_inside_hull b.2 a.2).1
    have hl := labelLo_lt_hi b.2
    change lo≤labelLo b.2 ∧ labelHi b.2≤hi at he
    omega
  have hwidth : hi-lo≤2 := potentialPair_hull_width b.2 a.2 hp
  obtain ⟨lo',hi',horder',hsize,hsp⟩ :=
    taggedAdList_spatialSupport zs lo hi (taggedPairCore b a) hs horder hne
  have hsize' : hi'-lo'≤2+zs.length := by omega
  exact ⟨lo',hi',horder',hsize',hsp,
    touchingLabels_card_le_seven_add N lo' hi' zs.length horder' hsize'⟩

#print axioms source_comm_zero_of_not_potential
#print axioms labelJoint_spatialSupport
#print axioms spatialSupport_smul
#print axioms spatialSupport_mono
#print axioms sourcePairCore_spatialSupport
#print axioms taggedValue_spatialSupport
#print axioms spatialSupport_tagged_commutator
#print axioms tagged_commutator_eq_zero_of_not_touches
#print axioms taggedAdList_zero
#print axioms taggedAdList_spatialSupport
#print axioms nestedResidue_locality
end TrotterNonquadraticResearch
