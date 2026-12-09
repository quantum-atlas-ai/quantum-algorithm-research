module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.StaggeredModeAlgebra
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-! Finite complex CAR recovery from nonorthogonal modes and mixed seeds.
Actual coordinate pairings and both CAR orientations remain explicit. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical creation matrices on the full finite operator space. -/
def SourceCarRelations (C : ι → Operator D) : Prop :=
  (∀ i j, C i*C j+C j*C i=0) ∧
  (∀ i j, (C i)ᴴ*C j+C j*(C i)ᴴ=(if i=j then (1:ℂ) else 0) • (1 : Operator D))

/-- Creation is linear in the actual complex one-body coordinates. -/
noncomputable def carCreation (C : ι → Operator D) (u : ι → ℂ) : Operator D :=
  ∑ i, u i • C i

/-- Annihilation is the actual matrix adjoint of creation. -/
noncomputable def carAnnihilation (C : ι → Operator D) (u : ι → ℂ) : Operator D :=
  (carCreation C u)ᴴ

/-- The conjugate-first coordinate pairing. -/
noncomputable def carPairing (u v : ι → ℂ) : ℂ :=
  ∑ i, star (u i)*v i

noncomputable def carQuadratic (C : ι → Operator D) (u v : ι → ℂ) : Operator D :=
  carCreation C u*carAnnihilation C v

omit [DecidableEq ι] in
theorem carAnnihilation_sum (C : ι → Operator D) (u : ι → ℂ) :
    carAnnihilation C u=∑ i, star (u i) • (C i)ᴴ := by
  simp [carAnnihilation, carCreation, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

omit [DecidableEq ι] in
theorem carPairing_swap (u v : ι → ℂ) : carPairing v u=star (carPairing u v) := by
  simp [carPairing, mul_comm]

omit [DecidableEq ι] in
private theorem car_sum_mul
    (f g : ι → ℂ) (A B : ι → Operator D) :
    (∑ i, f i • A i)*(∑ j, g j • B j)=
      ∑ i, ∑ j, (f i*g j) • (A i*B j) := by
  classical
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The two finite source sums retain all cross-mode CAR relations. -/
theorem carCreation_anticommute (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) : carCreation C u*carCreation C v+carCreation C v*carCreation C u=0 := by
  classical
  unfold carCreation
  rw [car_sum_mul, car_sum_mul]
  rw [Finset.sum_comm (f:=fun i j => (v i*u j) • (C i*C j))]
  simp_rw [mul_comm (v _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← smul_add, hC.1, smul_zero]

theorem carAnnihilation_creation (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) :
    carAnnihilation C u*carCreation C v+carCreation C v*carAnnihilation C u=
      carPairing u v • (1 : Operator D) := by
  classical
  rw [carAnnihilation_sum]
  unfold carCreation
  rw [car_sum_mul, car_sum_mul]
  rw [Finset.sum_comm (f:=fun i j => (v i*star (u j)) • (C i*(C j)ᴴ))]
  simp_rw [mul_comm (v _)]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∑ j, (star (u i)*v j) • ((C i)ᴴ*C j+C j*(C i)ᴴ) := by
      simp only [smul_add, Finset.sum_add_distrib]
    _ = carPairing u v • (1 : Operator D) := by
      simp [hC.2, carPairing, ← Finset.sum_smul]

theorem carAnnihilation_anticommute (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) :
    carAnnihilation C u*carAnnihilation C v+carAnnihilation C v*carAnnihilation C u=0 := by
  have h := congrArg Matrix.conjTranspose (carCreation_anticommute C hC v u)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero, carAnnihilation] using h

/-- Quartic cancellation for four actual CAR matrices. -/
theorem car_quadratic_commutator
    (c a d b : Operator D) (q r : ℂ)
    (had : a*d+d*a=q • (1 : Operator D))
    (hbc : b*c+c*b=r • (1 : Operator D))
    (hcd : c*d+d*c=0) (hab : a*b+b*a=0) :
    (c*a)*(d*b)-(d*b)*(c*a)=q • (c*b)-r • (d*a) := by
  calc
    _ = c*(a*d+d*a)*b-d*(b*c+c*b)*a-
        (c*d+d*c)*(a*b)+(d*c)*(a*b+b*a) := by noncomm_ring
    _ = _ := by simp [had, hbc, hcd, hab]

/-- All pairings in the quadratic Lie relation are the actual complex Gram entries. -/
theorem carQuadratic_commutator (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v w z : ι → ℂ) :
    carQuadratic C u v*carQuadratic C w z-carQuadratic C w z*carQuadratic C u v=
      carPairing v w • carQuadratic C u z-carPairing z u • carQuadratic C w v :=
  car_quadratic_commutator _ _ _ _ _ _
    (carAnnihilation_creation C hC v w) (carAnnihilation_creation C hC z u)
    (carCreation_anticommute C hC u w) (carAnnihilation_anticommute C hC v z)

/-- The first number commutator retains opposite conjugate coefficients. -/
theorem carNumber_commutator (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) :
    carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u=
      carPairing u v • carQuadratic C u v-star (carPairing u v) • carQuadratic C v u := by
  rw [carQuadratic_commutator C hC, carPairing_swap u v]

/-- A normalized first mode supplies the exact double-commutator identity. -/
theorem carNumber_double_commutator (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) (hu : carPairing u u=1) :
    carQuadratic C u u*
        (carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u)-
      (carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u)*
        carQuadratic C u u=
      carPairing u v • carQuadratic C u v+star (carPairing u v) • carQuadratic C v u-
        (2*carPairing u v*star (carPairing u v)) • carQuadratic C u u := by
  rw [carNumber_commutator C hC u v]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [show
    carPairing u v • (carQuadratic C u u*carQuadratic C u v)-
      star (carPairing u v) • (carQuadratic C u u*carQuadratic C v u)-
      (carPairing u v • (carQuadratic C u v*carQuadratic C u u)-
        star (carPairing u v) • (carQuadratic C v u*carQuadratic C u u))=
    carPairing u v • (carQuadratic C u u*carQuadratic C u v-carQuadratic C u v*carQuadratic C u u)-
      star (carPairing u v) •
        (carQuadratic C u u*carQuadratic C v u-carQuadratic C v u*carQuadratic C u u) by module]
  rw [carQuadratic_commutator C hC, carQuadratic_commutator C hC, hu, carPairing_swap u v]
  simp only [one_smul, smul_sub, smul_smul]
  module

/-- Neighbor recovery divides by the actual nonzero complex overlap. -/
theorem carQuadratic_neighbor_recovery (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) (hu : carPairing u u=1) (hq : carPairing u v≠0) :
    carQuadratic C u v=
      (2*carPairing u v)⁻¹ •
        (carQuadratic C u u*
            (carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u)-
          (carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u)*
            carQuadratic C u u+
          (carQuadratic C u u*carQuadratic C v v-carQuadratic C v v*carQuadratic C u u)+
          (2*carPairing u v*star (carPairing u v)) • carQuadratic C u u) := by
  rw [carNumber_double_commutator C hC u v hu, carNumber_commutator C hC u v]
  have he :
      carPairing u v • carQuadratic C u v+star (carPairing u v) • carQuadratic C v u-
        (2*carPairing u v*star (carPairing u v)) • carQuadratic C u u+
      (carPairing u v • carQuadratic C u v-star (carPairing u v) • carQuadratic C v u)+
      (2*carPairing u v*star (carPairing u v)) • carQuadratic C u u=
      (2*carPairing u v) • carQuadratic C u v := by module
  rw [he, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hq), one_smul]

/-- A midpoint recovers the long row from two shorter rows and its number. -/
theorem carQuadratic_midpoint (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v w : ι → ℂ) (hv : carPairing v v=1) :
    carQuadratic C u w=
      carQuadratic C u v*carQuadratic C v w-carQuadratic C v w*carQuadratic C u v+
        carPairing w u • carQuadratic C v v := by
  rw [carQuadratic_commutator C hC, hv, one_smul, sub_add_cancel]

/-- Number commutators extract a creation component from any mixed seed. -/
theorem carQuadratic_creation_commutator (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v f : ι → ℂ) :
    carQuadratic C u v*carCreation C f-carCreation C f*carQuadratic C u v=
      carPairing v f • carCreation C u := by
  calc
    _ = carCreation C u*
        (carAnnihilation C v*carCreation C f+carCreation C f*carAnnihilation C v)-
      (carCreation C u*carCreation C f+carCreation C f*carCreation C u)*carAnnihilation C v := by
        unfold carQuadratic
        noncomm_ring
    _ = _ := by rw [carAnnihilation_creation C hC, carCreation_anticommute C hC]; simp

/-- The annihilation direction carries the negative conjugate pairing. -/
theorem carQuadratic_annihilation_commutator (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v f : ι → ℂ) :
    carQuadratic C u v*carAnnihilation C f-carAnnihilation C f*carQuadratic C u v=
      -(carPairing f u • carAnnihilation C v) := by
  calc
    _ = carCreation C u*
        (carAnnihilation C v*carAnnihilation C f+carAnnihilation C f*carAnnihilation C v)-
      (carAnnihilation C f*carCreation C u+carCreation C u*carAnnihilation C f)*
        carAnnihilation C v := by
        unfold carQuadratic
        noncomm_ring
    _ = _ := by rw [carAnnihilation_anticommute C hC, carAnnihilation_creation C hC]; simp


/-- The existing full-Fock cubic contraction applies to arbitrary complex
wavepackets, with its three actual pairings retained. -/
theorem car_secondSpin_contraction (C : ι → Operator D) (hC : SourceCarRelations C)
    (u r p q : ι → ℂ) :
    let V := carCreation C r*(1-2*(carCreation C p*carAnnihilation C q))
    (-1/2:ℂ) •
      (carCreation C u*(carAnnihilation C u*V+V*carAnnihilation C u)-
        (carAnnihilation C u*V+V*carAnnihilation C u)*carCreation C u)=
      (carPairing u p*carPairing q u) • carCreation C r-
        (carPairing u r*carPairing q u) • carCreation C p := by
  have h := secondSpin_car_contraction
    (carCreation C u) (carAnnihilation C u) (carCreation C r)
    (carCreation C p) (carAnnihilation C q)
    (carPairing u p) (carPairing u r) (carPairing q u)
    (carAnnihilation_creation C hC u r) (carAnnihilation_creation C hC u p)
    (carAnnihilation_anticommute C hC u q) (carCreation_anticommute C hC u r)
    (carCreation_anticommute C hC u p)
    (by simpa only [add_comm] using carAnnihilation_creation C hC q u)
  dsimp only at h ⊢
  rw [h]
  simp only [smul_sub, smul_smul]
  module

/-- A right inverse of the actual mode matrix recovers every bare creation row. -/
theorem carCreation_frame_expansion (C : ι → Operator D) (U A : Matrix ι ι ℂ)
    (hUA : U*A=1) (a : ι) :
    C a=∑ i, A i a • carCreation C (fun b => U b i) := by
  classical
  symm
  simp only [carCreation, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, (U*A) b a • C b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])
    _ = C a := by rw [hUA]; simp [Matrix.one_apply, ite_smul]

theorem carAnnihilation_frame_expansion (C : ι → Operator D) (U A : Matrix ι ι ℂ)
    (hUA : U*A=1) (a : ι) :
    (C a)ᴴ=∑ i, star (A i a) • carAnnihilation C (fun b => U b i) := by
  have h := congrArg Matrix.conjTranspose (carCreation_frame_expansion C U A hUA a)
  simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, carAnnihilation] using h

/-- Both inverse columns enter the bare quadratic row, with conjugation on
the annihilation column. -/
theorem carQuadratic_frame_expansion (C : ι → Operator D) (U A : Matrix ι ι ℂ)
    (hUA : U*A=1) (a b : ι) :
    C a*(C b)ᴴ=
      ∑ i, ∑ j, (A i a*star (A j b)) •
        carQuadratic C (fun k => U k i) (fun k => U k j) := by
  calc
    _ = (∑ i, A i a • carCreation C (fun k => U k i))*
        (∑ j, star (A j b) • carAnnihilation C (fun k => U k j)) :=
      congrArg₂ (·*·) (carCreation_frame_expansion C U A hUA a)
        (carAnnihilation_frame_expansion C U A hUA b)
    _ = _ := car_sum_mul _ _ _ _

/-- Adjacent nonorthogonal number operators recover an actual directed row. -/
theorem carQuadratic_mem_of_neighbors
    (B : Subalgebra ℂ (Operator D)) (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v : ι → ℂ) (hu : carPairing u u=1) (hq : carPairing u v≠0)
    (hNu : carQuadratic C u u∈B) (hNv : carQuadratic C v v∈B) :
    carQuadratic C u v∈B := by
  have hcomm := B.sub_mem (B.mul_mem hNu hNv) (B.mul_mem hNv hNu)
  have hdouble := B.sub_mem (B.mul_mem hNu hcomm) (B.mul_mem hcomm hNu)
  rw [carQuadratic_neighbor_recovery C hC u v hu hq]
  exact B.smul_mem (B.add_mem (B.add_mem hdouble hcomm)
    (B.smul_mem hNu (2*carPairing u v*star (carPairing u v)))) _

theorem carQuadratic_mem_of_midpoint
    (B : Subalgebra ℂ (Operator D)) (C : ι → Operator D) (hC : SourceCarRelations C)
    (u v w : ι → ℂ) (hv : carPairing v v=1)
    (huv : carQuadratic C u v∈B) (hvw : carQuadratic C v w∈B)
    (hNv : carQuadratic C v v∈B) : carQuadratic C u w∈B := by
  rw [carQuadratic_midpoint C hC u v w hv]
  exact B.add_mem (B.sub_mem (B.mul_mem huv hvw) (B.mul_mem hvw huv))
    (B.smul_mem hNv _)

/-- Every finite overlap path recovers both orientations, including paths
whose endpoints have zero direct overlap. -/
theorem carQuadratic_pair_mem_of_path
    {κ : Type*} (B : Subalgebra ℂ (Operator D))
    (C : ι → Operator D) (hC : SourceCarRelations C)
    (u : κ → ι → ℂ) (hunit : ∀ i, carPairing (u i) (u i)=1)
    (hN : ∀ i, carQuadratic C (u i) (u i)∈B)
    {i j : κ}
    (hpath : Relation.ReflTransGen (fun a b => carPairing (u a) (u b)≠0) i j) :
    carQuadratic C (u i) (u j)∈B ∧ carQuadratic C (u j) (u i)∈B := by
  induction hpath with
  | refl => exact ⟨hN i, hN i⟩
  | @tail j k _ hjk ih =>
    have hkj : carPairing (u k) (u j)≠0 := by
      rw [carPairing_swap (u j) (u k)]
      exact star_ne_zero.mpr hjk
    have hjkMem := carQuadratic_mem_of_neighbors B C hC (u j) (u k)
      (hunit j) hjk (hN j) (hN k)
    have hkjMem := carQuadratic_mem_of_neighbors B C hC (u k) (u j)
      (hunit k) hkj (hN k) (hN j)
    exact ⟨carQuadratic_mem_of_midpoint B C hC (u i) (u j) (u k)
        (hunit j) ih.1 hjkMem (hN j),
      carQuadratic_mem_of_midpoint B C hC (u k) (u j) (u i)
        (hunit j) hkjMem ih.2 (hN j)⟩

/-- A mixed seed with a nonzero actual anchor coordinate recovers creation
and annihilation together. -/
theorem carPair_mem_of_number_seed
    (B : Subalgebra ℂ (Operator D)) (C : ι → Operator D) (hC : SourceCarRelations C)
    (u f : ι → ℂ) (hq : carPairing u f≠0)
    (hN : carQuadratic C u u∈B)
    (hcreate : carCreation C f∈B) (hannihilate : carAnnihilation C f∈B) :
    carCreation C u∈B ∧ carAnnihilation C u∈B := by
  have hc := B.sub_mem (B.mul_mem hN hcreate) (B.mul_mem hcreate hN)
  rw [carQuadratic_creation_commutator C hC] at hc
  have ha := B.sub_mem (B.mul_mem hN hannihilate) (B.mul_mem hannihilate hN)
  rw [carQuadratic_annihilation_commutator C hC, carPairing_swap u f] at ha
  constructor
  · simpa [smul_smul, hq] using B.smul_mem hc (carPairing u f)⁻¹
  · have hn := B.neg_mem ha
    have hqs : star (carPairing u f)≠0 := star_ne_zero.mpr hq
    simpa only [neg_neg, smul_smul, inv_mul_cancel₀ hqs, one_smul] using
      B.smul_mem hn (star (carPairing u f))⁻¹

theorem carPair_mem_of_anchor_transport
    (B : Subalgebra ℂ (Operator D)) (C : ι → Operator D) (hC : SourceCarRelations C)
    (u a : ι → ℂ) (ha : carPairing a a=1)
    (hua : carQuadratic C u a∈B) (hau : carQuadratic C a u∈B)
    (hc : carCreation C a∈B) (hd : carAnnihilation C a∈B) :
    carCreation C u∈B ∧ carAnnihilation C u∈B := by
  have hp := B.sub_mem (B.mul_mem hua hc) (B.mul_mem hc hua)
  rw [carQuadratic_creation_commutator C hC, ha, one_smul] at hp
  have hm := B.sub_mem (B.mul_mem hau hd) (B.mul_mem hd hau)
  rw [carQuadratic_annihilation_commutator C hC, ha, one_smul] at hm
  exact ⟨hp, by simpa only [neg_neg] using B.neg_mem hm⟩

/-- Inverse-frame reconstruction completes a finite CAR recovery from number
rows, overlap paths, and mixed creation/annihilation seed pairs. -/
theorem carGenerators_mem_of_frame
    (B : Subalgebra ℂ (Operator D)) (C : ι → Operator D) (hC : SourceCarRelations C)
    (U A : Matrix ι ι ℂ) (hUA : U*A=1)
    (hunit : ∀ i, carPairing (fun k => U k i) (fun k => U k i)=1)
    (hN : ∀ i, carQuadratic C (fun k => U k i) (fun k => U k i)∈B)
    (anchor : ι → ι) (seed : ι → ι → ℂ)
    (hseed : ∀ i, carCreation C (seed i)∈B ∧ carAnnihilation C (seed i)∈B)
    (hoverlap : ∀ i, carPairing (fun k => U k (anchor i)) (seed i)≠0)
    (hpath : ∀ i, Relation.ReflTransGen
      (fun a b => carPairing (fun k => U k a) (fun k => U k b)≠0) i (anchor i))
    (a : ι) : C a∈B ∧ (C a)ᴴ∈B := by
  have hmode (i : ι) :
      carCreation C (fun k => U k i)∈B ∧ carAnnihilation C (fun k => U k i)∈B := by
    have ha := carPair_mem_of_number_seed B C hC (fun k => U k (anchor i)) (seed i)
      (hoverlap i) (hN (anchor i)) (hseed i).1 (hseed i).2
    have ht := carQuadratic_pair_mem_of_path B C hC (fun i k => U k i) hunit hN (hpath i)
    exact carPair_mem_of_anchor_transport B C hC (fun k => U k i) (fun k => U k (anchor i))
      (hunit (anchor i)) ht.1 ht.2 ha.1 ha.2
  constructor
  · rw [carCreation_frame_expansion C U A hUA a]
    exact B.sum_mem (fun i _ => B.smul_mem (hmode i).1 _)
  · rw [carAnnihilation_frame_expansion C U A hUA a]
    exact B.sum_mem (fun i _ => B.smul_mem (hmode i).2 _)


/-- The algebra generated by every original Gaussian-filtered local Pauli. -/
noncomputable def physicalFilteredPauliAlgebra
    {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) :
    Subalgebra ℂ (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
  Algebra.adjoin ℂ (Set.range fun p =>
    physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))

/-- Finite CAR recovery supplies the full original DLL Gibbs kernel.
The bare Pauli representation is checked for a concrete JW realization in
the regression consumer. Frame and filtered-control inputs remain explicit. -/
theorem physicalDllPlainEnergy_eq_zero_iff_of_carFrame
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hC : SourceCarRelations C)
    (U A : Matrix (Fin n) (Fin n) ℂ) (hUA : U*A=1)
    (hunit : ∀ i, carPairing (fun k => U k i) (fun k => U k i)=1)
    (haxes : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p∈
      Algebra.adjoin ℂ (Set.range C ∪ Set.range (fun i => (C i)ᴴ)))
    (hN : ∀ i, carQuadratic C (fun k => U k i) (fun k => U k i)∈
      physicalFilteredPauliAlgebra H hH β)
    (anchor : Fin n → Fin n) (seed : Fin n → Fin n → ℂ)
    (hseed : ∀ i, carCreation C (seed i)∈physicalFilteredPauliAlgebra H hH β ∧
      carAnnihilation C (seed i)∈physicalFilteredPauliAlgebra H hH β)
    (hoverlap : ∀ i, carPairing (fun k => U k (anchor i)) (seed i)≠0)
    (hpath : ∀ i, Relation.ReflTransGen
      (fun a b => carPairing (fun k => U k a) (fun k => U k b)≠0) i (anchor i))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X=0 ↔
      ∃ c : ℂ, X=c • CFC.sqrt (hermGibbs H hH β) := by
  apply physicalDllPlainEnergy_eq_zero_iff_of_filteredAlgebra hn H hH β _ X
  have hc := carGenerators_mem_of_frame (physicalFilteredPauliAlgebra H hH β)
    C hC U A hUA hunit hN anchor seed hseed hoverlap hpath
  have hle : Algebra.adjoin ℂ (Set.range C ∪ Set.range (fun i => (C i)ᴴ))≤
      physicalFilteredPauliAlgebra H hH β := by
    apply Algebra.adjoin_le
    rintro Y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hc i).1
    · exact (hc i).2
  intro p
  exact hle (haxes p)

/-- A genuine all-input weighted commutator norm bound. -/
def KmsCommutatorBound (ρ A : Operator D) (K : ℝ) : Prop :=
  ∀ Z, kmsNorm ρ (A*Z-Z*A)≤K*kmsNorm ρ Z

open scoped Matrix.Norms.L2Operator in
theorem kmsCommutatorBound_of_sharp_flat {ρ : Operator D} (hρ : ρ.PosDef)
    (A : Operator D) :
    KmsCommutatorBound ρ A (‖sharp ρ A‖+‖flat ρ A‖) :=
  kmsNorm_commutator_le_sharp_flat hρ A

/-- Jacobi propagates the actual all-input commutator constants. -/
theorem kmsNorm_jacobi_bound (ρ A B Y : Operator D) (KA KB : ℝ)
    (hA : KmsCommutatorBound ρ A KA) (hB : KmsCommutatorBound ρ B KB) :
    kmsNorm ρ ((A*B-B*A)*Y-Y*(A*B-B*A))≤
      KA*kmsNorm ρ (B*Y-Y*B)+KB*kmsNorm ρ (A*Y-Y*A) := by
  have he : (A*B-B*A)*Y-Y*(A*B-B*A)=
      (A*(B*Y-Y*B)-(B*Y-Y*B)*A)-
        (B*(A*Y-Y*A)-(A*Y-Y*A)*B) := by noncomm_ring
  rw [he]
  exact (kmsNorm_sub_le_source _ _ _).trans (add_le_add (hA _) (hB _))

/-- Paired creation and annihilation gradients in the same Gibbs metric. -/
noncomputable def carPairedGradient (ρ Y : Operator D)
    (C : ι → Operator D) (u : ι → ℂ) : ℝ :=
  Real.sqrt (kmsNorm ρ (carCreation C u*Y-Y*carCreation C u)^2+
    kmsNorm ρ (carAnnihilation C u*Y-Y*carAnnihilation C u)^2)

private theorem car_pair_norm (x y : ℝ) :
    ‖(WithLp.toLp 2 ![x,y] : EuclideanSpace ℝ (Fin 2))‖=Real.sqrt (x^2+y^2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem car_pair_triangle (x y z w : ℝ) :
    Real.sqrt ((x+z)^2+(y+w)^2)≤Real.sqrt (x^2+y^2)+Real.sqrt (z^2+w^2) := by
  have he : (WithLp.toLp 2 ![x+z,y+w] : EuclideanSpace ℝ (Fin 2))=
      WithLp.toLp 2 ![x,y]+WithLp.toLp 2 ![z,w] := by
    ext i
    fin_cases i <;> rfl
  rw [← car_pair_norm, he, ← car_pair_norm, ← car_pair_norm]
  exact norm_add_le _ _

private theorem car_pair_scale (a x y : ℝ) (ha : 0≤a) :
    Real.sqrt ((a*x)^2+(a*y)^2)=a*Real.sqrt (x^2+y^2) := by
  rw [show (a*x)^2+(a*y)^2=a^2*(x^2+y^2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_nonneg ha]

private theorem car_pair_mono {x y z w : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hxz : x≤z) (hyw : y≤w) :
    Real.sqrt (x^2+y^2)≤Real.sqrt (z^2+w^2) := by
  apply Real.sqrt_le_sqrt
  nlinarith

private theorem car_pair_minkowski (a b x y z w : ℝ) (ha : 0≤a) (hb : 0≤b) :
    Real.sqrt ((a*x+b*z)^2+(a*y+b*w)^2)≤
      a*Real.sqrt (x^2+y^2)+b*Real.sqrt (z^2+w^2) := by
  have h := car_pair_triangle (a*x) (a*y) (b*z) (b*w)
  rwa [car_pair_scale a x y ha, car_pair_scale b z w hb] at h

/-- A mixed seed pays both orientations using the genuine number and seed
commutator constants. The inequality includes zero overlap and zero gradients. -/
theorem carPairedGradient_number_seed
    (C : ι → Operator D) (hC : SourceCarRelations C)
    (ρ Y : Operator D) (u f : ι → ℂ) (KN KF : ℝ)
    (hKN : 0≤KN) (hKF : 0≤KF)
    (hN : KmsCommutatorBound ρ (carQuadratic C u u) KN)
    (hcreate : KmsCommutatorBound ρ (carCreation C f) KF)
    (hannihilate : KmsCommutatorBound ρ (carAnnihilation C f) KF) :
    ‖carPairing u f‖*carPairedGradient ρ Y C u≤
      KN*carPairedGradient ρ Y C f+
        Real.sqrt 2*KF*kmsNorm ρ (carQuadratic C u u*Y-Y*carQuadratic C u u) := by
  have hc := kmsNorm_jacobi_bound ρ (carQuadratic C u u) (carCreation C f) Y KN KF hN hcreate
  rw [carQuadratic_creation_commutator C hC, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, kmsNorm_smul_source] at hc
  have ha := kmsNorm_jacobi_bound ρ (carQuadratic C u u) (carAnnihilation C f) Y KN KF hN hannihilate
  rw [carQuadratic_annihilation_commutator C hC, carPairing_swap u f,
    ← neg_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNorm_smul_source,
    norm_neg, norm_star] at ha
  let g := kmsNorm ρ (carQuadratic C u u*Y-Y*carQuadratic C u u)
  have hpair := car_pair_mono
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hc ha
  rw [car_pair_scale _ _ _ (norm_nonneg _)] at hpair
  have hm := car_pair_minkowski KN KF
    (kmsNorm ρ (carCreation C f*Y-Y*carCreation C f))
    (kmsNorm ρ (carAnnihilation C f*Y-Y*carAnnihilation C f)) g g hKN hKF
  have hg : Real.sqrt (g^2+g^2)=Real.sqrt 2*g := by
    rw [show g^2+g^2=2*g^2 by ring, Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0≤g by exact Real.sqrt_nonneg _)]
  rw [hg] at hm
  change _≤KN*carPairedGradient ρ Y C f+KF*(Real.sqrt 2*g) at hm
  have h := hpair.trans hm
  simpa only [carPairedGradient, g, mul_assoc, mul_left_comm KF (Real.sqrt 2)] using! h

/-- Transport along the two oriented quadratic rows preserves the paired
budget and uses their actual all-input commutator bounds. -/
theorem carPairedGradient_anchor_transport
    (C : ι → Operator D) (hC : SourceCarRelations C)
    (ρ Y : Operator D) (u a : ι → ℂ) (ha : carPairing a a=1)
    (KT KC : ℝ) (hKT : 0≤KT) (hKC : 0≤KC)
    (hua : KmsCommutatorBound ρ (carQuadratic C u a) KT)
    (hau : KmsCommutatorBound ρ (carQuadratic C a u) KT)
    (hc : KmsCommutatorBound ρ (carCreation C a) KC)
    (hd : KmsCommutatorBound ρ (carAnnihilation C a) KC) :
    carPairedGradient ρ Y C u≤KT*carPairedGradient ρ Y C a+
      KC*Real.sqrt
        (kmsNorm ρ (carQuadratic C u a*Y-Y*carQuadratic C u a)^2+
          kmsNorm ρ (carQuadratic C a u*Y-Y*carQuadratic C a u)^2) := by
  have hp := kmsNorm_jacobi_bound ρ (carQuadratic C u a) (carCreation C a) Y KT KC hua hc
  rw [carQuadratic_creation_commutator C hC, ha, one_smul] at hp
  have hm := kmsNorm_jacobi_bound ρ (carQuadratic C a u) (carAnnihilation C a) Y KT KC hau hd
  rw [carQuadratic_annihilation_commutator C hC, ha, one_smul] at hm
  have hneg (X : Operator D) : kmsNorm ρ (-X)=kmsNorm ρ X := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using kmsNorm_smul_source ρ X (-1)
  have he (X : Operator D) : (-X)*Y-Y*(-X)=-(X*Y-Y*X) := by noncomm_ring
  rw [he, hneg] at hm
  have hs := car_pair_minkowski KT KC
    (kmsNorm ρ (carCreation C a*Y-Y*carCreation C a))
    (kmsNorm ρ (carAnnihilation C a*Y-Y*carAnnihilation C a))
    (kmsNorm ρ (carQuadratic C u a*Y-Y*carQuadratic C u a))
    (kmsNorm ρ (carQuadratic C a u*Y-Y*carQuadratic C a u)) hKT hKC
  exact (car_pair_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp hm).trans hs


omit [DecidableEq ι] in
/-- Complete finite linear combinations use the actual complex coefficient mass. -/
theorem kmsNorm_linearCombination_commutator
    (ρ Y : Operator D) (c : ι → ℂ) (X : ι → Operator D) :
    kmsNorm ρ ((∑ i, c i • X i)*Y-Y*(∑ i, c i • X i))≤
      ∑ i, ‖c i‖*kmsNorm ρ (X i*Y-Y*X i) := by
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, kmsNorm ρ ((c i • X i)*Y-Y*(c i • X i)) :=
      kmsNorm_sum_le_source _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNorm_smul_source]

/-- The inverse frame pays both columns in an actual bare quadratic row. -/
theorem carQuadratic_frame_gradient
    (C : ι → Operator D) (U A : Matrix ι ι ℂ) (hUA : U*A=1)
    (ρ Y : Operator D) (a b : ι) (R : ℝ)
    (hrows : ∀ i j, kmsNorm ρ
      (carQuadratic C (fun k => U k i) (fun k => U k j)*Y-
        Y*carQuadratic C (fun k => U k i) (fun k => U k j))≤R) :
    kmsNorm ρ ((C a*(C b)ᴴ)*Y-Y*(C a*(C b)ᴴ))≤
      (∑ i, ‖A i a‖)*(∑ j, ‖A j b‖)*R := by
  classical
  rw [carQuadratic_frame_expansion C U A hUA a b]
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  apply (kmsNorm_sum_le_source ρ _ _).trans
  calc
    _ ≤ ∑ i, ∑ j, ‖A i a*star (A j b)‖*R := by
      apply Finset.sum_le_sum
      intro i _
      apply (kmsNorm_linearCombination_commutator ρ Y
        (fun j => A i a*star (A j b))
        (fun j => carQuadratic C (fun k => U k i) (fun k => U k j))).trans
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hrows i j) (norm_nonneg _))
    _ = _ := by
      simp only [norm_mul, norm_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

private theorem car_pair_sum {κ : Type*} (s : Finset κ) (x y : κ → ℝ) :
    Real.sqrt ((∑ i∈s, x i)^2+(∑ i∈s, y i)^2)≤
      ∑ i∈s, Real.sqrt ((x i)^2+(y i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (car_pair_triangle _ _ _ _).trans (add_le_add le_rfl ih)

/-- Bare creation and annihilation are reconstructed with the same inverse
column mass in their paired Gibbs norm. -/
theorem carPairedGradient_frame
    (C : ι → Operator D) (U A : Matrix ι ι ℂ) (hUA : U*A=1)
    (ρ Y : Operator D) (a : ι) :
    Real.sqrt (kmsNorm ρ (C a*Y-Y*C a)^2+kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)≤
      ∑ i, ‖A i a‖*carPairedGradient ρ Y C (fun k => U k i) := by
  have hc : kmsNorm ρ (C a*Y-Y*C a)≤
      ∑ i, ‖A i a‖*kmsNorm ρ
        (carCreation C (fun k => U k i)*Y-Y*carCreation C (fun k => U k i)) := by
    rw [carCreation_frame_expansion C U A hUA a]
    exact kmsNorm_linearCombination_commutator ρ Y _ _
  have ha : kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)≤
      ∑ i, ‖A i a‖*kmsNorm ρ
        (carAnnihilation C (fun k => U k i)*Y-Y*carAnnihilation C (fun k => U k i)) := by
    rw [carAnnihilation_frame_expansion C U A hUA a]
    simpa only [norm_star] using kmsNorm_linearCombination_commutator ρ Y
      (fun i => star (A i a)) (fun i => carAnnihilation C (fun k => U k i))
  apply (car_pair_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc ha).trans
  have h := car_pair_sum Finset.univ
    (fun i => ‖A i a‖*kmsNorm ρ
      (carCreation C (fun k => U k i)*Y-Y*carCreation C (fun k => U k i)))
    (fun i => ‖A i a‖*kmsNorm ρ
      (carAnnihilation C (fun k => U k i)*Y-Y*carAnnihilation C (fun k => U k i)))
  simpa only [car_pair_scale _ _ _ (norm_nonneg _), carPairedGradient] using h

/-- The balanced integer split has the cubic savings used by source budgets. -/
theorem car_balanced_cubic_split (ell : ℕ) (hell : 2≤ell) :
    ((ell/2:ℕ):ℝ)^3+((ell-ell/2:ℕ):ℝ)^3≤(ell:ℝ)^3/3 := by
  let m := ell/2
  have hm : 1≤m := by dsimp [m]; omega
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hcases : ell=2*m ∨ ell=2*m+1 := by dsimp [m]; omega
  rcases hcases with he | he
  · have hd : ell-ell/2=m := by dsimp [m] at *; omega
    change (m:ℝ)^3+((ell-ell/2:ℕ):ℝ)^3≤(ell:ℝ)^3/3
    rw [hd, he]
    push_cast
    nlinarith [pow_nonneg (show 0≤(m:ℝ) by linarith) 3]
  · have hd : ell-ell/2=m+1 := by dsimp [m] at *; omega
    change (m:ℝ)^3+((ell-ell/2:ℕ):ℝ)^3≤(ell:ℝ)^3/3
    rw [hd, he]
    push_cast
    have hp := mul_nonneg (show 0≤(m:ℝ)-1 by linarith)
      (show 0≤2*(m:ℝ)^2+5*m+2 by nlinarith [sq_nonneg (m:ℝ)])
    nlinarith

/-- A parameterized cubic envelope accommodates any proved all-input
commutator constant. The source offset is charged at every midpoint. -/
theorem car_balanced_cubic_envelope
    (F : ℕ → ℝ) (K R b : ℝ) (hK : 0≤K) (hK3 : K≤3) (hR : 0≤R)
    (hbase : F 1≤R) (hpaid : b≤8*(1-K/3)*R)
    (hstep : ∀ ell, 2≤ell → F ell≤K*(F (ell/2)+F (ell-ell/2))+b)
    (ell : ℕ) (hell : 1≤ell) : F ell≤R*(ell:ℝ)^3 := by
  induction ell using Nat.strong_induction_on with
  | h ell ih =>
    by_cases he : ell=1
    · simpa only [he, Nat.cast_one, one_pow, mul_one] using hbase
    have htwo : 2≤ell := by omega
    have hl : 1≤ell/2 := by omega
    have hr : 1≤ell-ell/2 := by omega
    have hlt : ell/2<ell := by omega
    have hrt : ell-ell/2<ell := by omega
    have hL := ih (ell/2) hlt hl
    have hRr := ih (ell-ell/2) hrt hr
    have hc := car_balanced_cubic_split ell htwo
    have hsmall := mul_le_mul_of_nonneg_left hc (mul_nonneg hK hR)
    have hp : 0≤(1-K/3)*R := mul_nonneg (by linarith) hR
    have hellR : (2:ℝ)≤ell := by exact_mod_cast htwo
    have hell3 : (8:ℝ)≤(ell:ℝ)^3 := by nlinarith [sq_nonneg ((ell:ℝ)-2)]
    have hpaid' := mul_le_mul_of_nonneg_left hell3 hp
    have hrec := (hstep ell htwo).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hL hRr) hK) le_rfl)
    nlinarith


theorem carCreation_single (C : ι → Operator D) (a : ι) :
    carCreation C (Pi.single a 1)=C a := by
  classical
  simp [carCreation, Pi.single_apply, ite_smul]

theorem carPairing_single_left (a : ι) (f : ι → ℂ) :
    carPairing (Pi.single a 1) f=f a := by
  classical
  simp [carPairing, Pi.single_apply, apply_ite, ite_mul]

theorem carPairing_single_right (a : ι) (f : ι → ℂ) :
    carPairing f (Pi.single a 1)=star (f a) := by
  rw [carPairing_swap (Pi.single a 1) f, carPairing_single_left]

/-- A recovered bare number extracts the actual creation coordinate. -/
theorem car_bare_number_creation_commutator
    (C : ι → Operator D) (hC : SourceCarRelations C) (a : ι) (f : ι → ℂ) :
    (C a*(C a)ᴴ)*carCreation C f-carCreation C f*(C a*(C a)ᴴ)=f a • C a := by
  simpa only [carQuadratic, carCreation_single, carAnnihilation, carPairing_single_left] using
    carQuadratic_creation_commutator C hC (Pi.single a 1) (Pi.single a 1) f

/-- The paired bare annihilation row uses the negative conjugate coordinate. -/
theorem car_bare_number_annihilation_commutator
    (C : ι → Operator D) (hC : SourceCarRelations C) (a : ι) (f : ι → ℂ) :
    (C a*(C a)ᴴ)*carAnnihilation C f-carAnnihilation C f*(C a*(C a)ᴴ)=
      -(star (f a) • (C a)ᴴ) := by
  simpa only [carQuadratic, carCreation_single, carAnnihilation, carPairing_single_right] using
    carQuadratic_annihilation_commutator C hC (Pi.single a 1) (Pi.single a 1) f

end QuantumAlgorithmResearch.GibbsParentHamiltonian
