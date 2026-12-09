module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliFiberGap
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSectors
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliDephasing
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Actual coordinates of the oriented one-mismatch sectors

A single disagreement is parametrized by the zero-bit fiber of its physical
site and the orientation of the first bit.  These are bijective coordinates
on the actual fine sector, in the original computational enumeration.
-/

open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

/-- Equality of every physical bit determines the computational coordinate. -/
theorem fullPauli_eq_of_bits (n : ℕ) (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (h : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i y) : x = y := by
  apply (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)).symm.injective
  exact funext h

/-- Actual flips commute, including when the sites coincide. -/
theorem fullPauliFlip_commute (n : ℕ) (i j : Fin n)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip, Equiv.symm_apply_apply]
  congr 1
  abel

private theorem binary_ne_eq_add_one (a b : ZMod 2) (h : a ≠ b) :
    b = a + 1 := by
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
  · exact (h rfl).elim
  · decide
  · decide
  · exact (h rfl).elim

/-- Agreement away from one site identifies its actual flip. -/
theorem fullPauli_eq_flip_of_bits (n : ℕ) (j : Fin n)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hj : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j y)
    (hother : ∀ i, i ≠ j → Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i y) :
    y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x := by
  apply fullPauli_eq_of_bits
  intro i
  by_cases hij : i = j
  · subst i
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self]
    exact binary_ne_eq_add_one _ _ hj
  · rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n j i hij]
    exact (hother i hij).symm

/-- A pair with one disagreeing site consists of a state and its site flip. -/
theorem fullPauliMismatchCount_one_exists_flip (n : ℕ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (h : fullPauliMismatchCount n x y = 1) :
    ∃ j : Fin n, y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  refine ⟨j, fullPauli_eq_flip_of_bits n j x y ?_ ?_⟩
  · have hm : j ∈ (Finset.univ.filter fun i : Fin n =>
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i y) := by rw [hj]; simp
    exact (Finset.mem_filter.mp hm).2
  · intro i hij
    by_contra hbit
    have hm : i ∈ (Finset.univ.filter fun k : Fin n =>
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n k x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n k y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbit⟩
    rw [hj, Finset.mem_singleton] at hm
    exact hij hm

/-- Coordinate map for the two orientations of the one-mismatch sector. -/
noncomputable def fullPauliSingleMismatchCoord (n : ℕ) (j : Fin n)
    (a : Fin 2) (x : FullPauliZeroFiber n j) : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  if a = 0 then (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
  else (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val)

@[simp] theorem fullPauliSingleMismatchCoord_zero (n : ℕ) (j : Fin n)
    (x : FullPauliZeroFiber n j) :
    fullPauliSingleMismatchCoord n j 0 x = (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) := by
  simp [fullPauliSingleMismatchCoord]

@[simp] theorem fullPauliSingleMismatchCoord_one (n : ℕ) (j : Fin n)
    (x : FullPauliZeroFiber n j) :
    fullPauliSingleMismatchCoord n j 1 x = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val) := by
  simp [fullPauliSingleMismatchCoord]

theorem fullPauliSingleMismatchCoord_injective (n : ℕ) (j : Fin n)
    (a : Fin 2) : Function.Injective (fullPauliSingleMismatchCoord n j a) := by
  intro x y h
  fin_cases a
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · apply Subtype.ext
    exact congrArg Prod.snd h

/-- Fine label retaining the unique mismatch site and its orientation. -/
noncomputable def fullPauliSingleMismatchSector (n : ℕ) (j : Fin n)
    (a : Fin 2) : Fin n → Option (ZMod 2) :=
  fun i => if i = j then some (a.val : ZMod 2) else none

theorem fullPauliSector_eq_none_iff (n : ℕ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (i : Fin n) :
    fullPauliSector n p i = none ↔ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 := by
  classical
  by_cases h : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 <;>
    simp [fullPauliSector, h]

theorem fullPauliSector_eq_some_iff (n : ℕ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (i : Fin n) (b : ZMod 2) :
    fullPauliSector n p i = some b ↔
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = b ∧ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 := by
  classical
  by_cases h : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 <;>
    simp [fullPauliSector, h]

theorem fullPauliSector_singleMismatchCoord (n : ℕ) (j : Fin n)
    (a : Fin 2) (x : FullPauliZeroFiber n j) :
    fullPauliSector n (fullPauliSingleMismatchCoord n j a x) =
      fullPauliSingleMismatchSector n j a := by
  classical
  funext i
  by_cases hij : i = j
  · subst i
    fin_cases a <;>
      simp [fullPauliSingleMismatchSector, fullPauliSector,
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, x.property]
  · fin_cases a <;>
      simp [fullPauliSingleMismatchSector, fullPauliSector, hij,
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n j i hij]

/-- The concrete coordinate image is exactly the corresponding fine sector. -/
theorem fullPauliSingleMismatchCoord_range_iff (n : ℕ) (j : Fin n)
    (a : Fin 2) (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPauliSector n p = fullPauliSingleMismatchSector n j a ↔
      ∃ x : FullPauliZeroFiber n j, fullPauliSingleMismatchCoord n j a x = p := by
  classical
  constructor
  · intro h
    have hj : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.1 = (a.val : ZMod 2) ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.1 ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.2 := by
      apply (fullPauliSector_eq_some_iff n p j _).mp
      simpa [fullPauliSingleMismatchSector] using congrFun h j
    have hother (i : Fin n) (hij : i ≠ j) :
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 := by
      apply (fullPauliSector_eq_none_iff n p i).mp
      simpa [fullPauliSingleMismatchSector, hij] using congrFun h i
    have hflip := fullPauli_eq_flip_of_bits n j p.1 p.2 hj.2 hother
    fin_cases a
    · have hb : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.1 = 0 := by simpa using hj.1
      refine ⟨⟨p.1, hb⟩, ?_⟩
      apply Prod.ext
      · simp
      · simpa using hflip.symm
    · have hb1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.1 = 1 := by simpa using hj.1
      have hb0 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.2 = 0 := by
        rw [hflip, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, hb1]
        decide
      refine ⟨⟨p.2, hb0⟩, ?_⟩
      apply Prod.ext
      · simpa only [fullPauliSingleMismatchCoord_one, Prod.fst, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using!
          congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j) hflip
      · simp
  · rintro ⟨x, rfl⟩
    exact fullPauliSector_singleMismatchCoord n j a x

/-- The mismatch count is constant throughout an actual fine sector. -/
theorem fullPauliMismatchCount_eq_of_sector_eq (n : ℕ)
    (p q : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (h : fullPauliSector n p = fullPauliSector n q) :
    fullPauliMismatchCount n p.1 p.2 = fullPauliMismatchCount n q.1 q.2 := by
  classical
  unfold fullPauliMismatchCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he := congrFun h i
  by_cases hp : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i p.2 <;>
    by_cases hq : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i q.1 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i q.2 <;>
    simp_all [fullPauliSector]

/-- Every one-mismatch fine sector has the concrete site/orientation label. -/
theorem fullPauliSector_of_mismatchCount_one (n : ℕ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (h : fullPauliMismatchCount n p.1 p.2 = 1) :
    ∃ j : Fin n, ∃ a : Fin 2,
      fullPauliSector n p = fullPauliSingleMismatchSector n j a := by
  classical
  obtain ⟨j, hj⟩ := fullPauliMismatchCount_one_exists_flip n p.1 p.2 h
  by_cases hzero : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.1 = 0
  · refine ⟨j, 0, ?_⟩
    apply (fullPauliSingleMismatchCoord_range_iff n j 0 p).mpr
    refine ⟨⟨p.1, hzero⟩, ?_⟩
    apply Prod.ext
    · simp
    · simpa using hj.symm
  · have hone := fullPauliBit_eq_one_of_ne_zero n j p.1 hzero
    have hb : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j p.2 = 0 := by
      rw [hj, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, hone]
      decide
    refine ⟨j, 1, ?_⟩
    apply (fullPauliSingleMismatchCoord_range_iff n j 1 p).mpr
    refine ⟨⟨p.2, hb⟩, ?_⟩
    apply Prod.ext
    · simpa only [fullPauliSingleMismatchCoord_one, Prod.fst, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using
        congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j) hj
    · simp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
