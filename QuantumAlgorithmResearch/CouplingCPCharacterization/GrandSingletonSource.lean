import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandSlots
import Mathlib.Data.Fintype.Card
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! A single seed and a single complete preimage slot force the original
source to be a permutation. Its stationary-ratio quantum lift executes the
inverse permutation, with phase one. This classification supplies classical
facts to the actual image/preimage compiler; the mathematical inverse below
is not an additional access oracle or a convergence assumption. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonSource
set_option autoImplicit false
open Matrix
open scoped BigOperators

variable {n : ℕ} {S : CouplingSource (Fin n)}

/-- The height-zero seed capacity cannot hide an empty random source. -/
theorem seed_count_eq_one {κ : ℕ} (G : GrandRepresentation S κ) (hκ : κ≤1) : κ=1 := by
  cases κ with
  | zero => have h := G.normalized; simp at h
  | succ κ => omega

variable (G : GrandRepresentation S 1)

theorem probability_one : G.probability 0=1 := by
  simpa using G.normalized

theorem kernel_entry (a x : Fin n) :
    S.kernel a x=if G.image 0 x=a then 1 else 0 := by
  simpa only [Fin.sum_univ_one,probability_one] using grand_kernel G a x

theorem coupling_entry (a b x y : Fin n) :
    S.coupling a b x y=if G.image 0 x=a ∧ G.image 0 y=b then 1 else 0 := by
  simpa only [Fin.sum_univ_one,probability_one] using G.coupling_eq a b x y

variable (P : WeightedGrandSlots G 1)
include P

/-- Completeness at the sole slot excludes two different preimages. -/
theorem image_injective : Function.Injective (G.image 0) := by
  intro x y hxy
  have hp : 0<G.probability 0 := by rw [probability_one]; norm_num
  obtain ⟨j,hj⟩ := P.complete_pos 0 hp x
  obtain ⟨k,hk⟩ := P.complete_pos 0 hp y
  have hjk : j=k := Subsingleton.elim _ _
  rw [hxy,hjk] at hj
  exact Option.some.inj (hj.symm.trans hk)

theorem image_bijective : Function.Bijective (G.image 0) :=
  ⟨image_injective G P,Finite.surjective_of_injective (image_injective G P)⟩

/-- A proof-level name for the original image and its unique inverse. Actual
execution must still consume and pay for the supplied preimage DAG. -/
noncomputable def imageEquiv : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (G.image 0) (image_bijective G P)

@[simp] theorem imageEquiv_apply (x : Fin n) : imageEquiv G P x=G.image 0 x := rfl

theorem image_inverse (a : Fin n) :
    G.image 0 ((imageEquiv G P).symm a)=a :=
  (imageEquiv G P).apply_symm_apply a

theorem inverse_image (x : Fin n) :
    (imageEquiv G P).symm (G.image 0 x)=x :=
  (imageEquiv G P).symm_apply_apply x

/-- The preimage used by the physical copy/cleanup word is a returned slot,
not a freely evaluated abstract inverse. -/
theorem lookup_inverse (a : Fin n) :
    P.lookup a 0 0=some ((imageEquiv G P).symm a) := by
  have hp : 0<G.probability 0 := by rw [probability_one]; norm_num
  obtain ⟨j,hj⟩ := P.complete_pos 0 hp ((imageEquiv G P).symm a)
  have hj0 : j=0 := Subsingleton.elim _ _
  simpa only [image_inverse,hj0] using hj

variable (π : StationaryLaw S)

/-- Stationary masses agree along each permutation cycle; they need not be
uniform across different cycles. -/
theorem stationary_image (x : Fin n) : π.prob (G.image 0 x)=π.prob x := by
  have h := (π.stationary (G.image 0 x)).symm
  simpa [kernel_entry G,(image_injective G P).eq_iff,ite_mul] using h

/-- The original stationary-ratio Kraus entry, including its exact phase. -/
theorem seedKraus_entry (x a : Fin n) :
    seedKraus G π 0 x a=if G.image 0 x=a then 1 else 0 := by
  by_cases h : G.image 0 x=a
  · have hm : π.prob a=π.prob x := by simpa only [h] using stationary_image G P π x
    have ha : sourceAmplitude π a=sourceAmplitude π x := by simp only [sourceAmplitude,hm]
    simp only [seedKraus,h,if_true,probability_one,Real.sqrt_one,Complex.ofReal_one,one_mul,ha]
    exact div_self (sourceAmplitude_ne_zero π x)
  · simp only [seedKraus,h,if_false]

omit P in
/-- The singleton specialization remains the original weighted map. -/
theorem weightedMap_conjugate (X : Matrix (Fin n) (Fin n) ℂ) :
    weightedMap S π X=seedKraus G π 0*X*(seedKraus G π 0).conjTranspose := by
  simpa only [Fin.sum_univ_one] using seedKraus_form G π X

/-- Pullback on matrix entries: in the ket convention this is the inverse
permutation, rather than the forward classical image. -/
theorem weightedMap_entry (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    weightedMap S π X x y=X (G.image 0 x) (G.image 0 y) := by
  rw [weightedMap_conjugate G π X]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,seedKraus_entry G P π,ite_mul,mul_ite]

/-- The same phase-one action on an arbitrary complex vector. -/
theorem seedKraus_mulVec (ψ : Fin n → ℂ) :
    seedKraus G π 0 *ᵥ ψ=fun x => ψ (G.image 0 x) := by
  funext x
  simp [Matrix.mulVec,dotProduct,seedKraus_entry G P π,ite_mul]

/-- All basis columns are transported with amplitude +1; arbitrary complex
superpositions follow by linearity, without a zero-system-input restriction. -/
theorem seedKraus_basis (a : Fin n) :
    seedKraus G π 0 *ᵥ Qatlib.Foundations.PureStateMath.Ket a=Qatlib.Foundations.PureStateMath.Ket ((imageEquiv G P).symm a) := by
  funext x
  have he : G.image 0 x=a ↔ x=(imageEquiv G P).symm a :=
    (imageEquiv G P).apply_eq_iff_eq_symm_apply
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,seedKraus_entry G P π,he]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonSource
