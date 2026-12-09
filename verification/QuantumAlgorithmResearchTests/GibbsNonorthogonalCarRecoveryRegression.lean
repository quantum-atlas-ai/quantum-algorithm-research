import QuantumAlgorithmResearch.GibbsParentHamiltonian.NonorthogonalCarRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! Complete two-mode Fock matrices, complex nonorthogonal coordinates,
original physical Pauli reconstruction, and necessary-condition checks. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

noncomputable section

private def jwCreate : Fin 2 → Operator 4 :=
  ![!![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,1,0,0],
    !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,-1,0]]

/-- The full four-dimensional Fock realization retains the Jordan–Wigner sign. -/
theorem gncr_actual_jw_car : SourceCarRelations jwCreate := by
  constructor
  · intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [jwCreate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Fin.sum_univ_succ]
  · intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [jwCreate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply,
        Fin.sum_univ_succ, Matrix.one_apply]

private def modeFrame : Matrix (Fin 2) (Fin 2) ℂ := !![1,3*Complex.I/5; 0,4/5]
private def inverseFrame : Matrix (Fin 2) (Fin 2) ℂ := !![1,-3*Complex.I/4; 0,5/4]
private def mode (i : Fin 2) : Fin 2 → ℂ := fun k => modeFrame k i
private def mixedSeed : Fin 2 → ℂ := ![1+Complex.I,1]
private def coordinate (i : Fin 2) : Fin 2 → ℂ := fun j => if j=i then 1 else 0

private theorem frame_inverse : modeFrame*inverseFrame=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modeFrame, inverseFrame, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem mode_unit (i : Fin 2) : carPairing (mode i) (mode i)=1 := by
  fin_cases i <;>
    norm_num [carPairing, mode, modeFrame, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- The overlap is purely imaginary and the Gram is genuinely nonorthogonal. -/
theorem gncr_complex_overlap :
    carPairing (mode 0) (mode 1)=3*Complex.I/5 ∧
    carPairing (mode 1) (mode 0)=-3*Complex.I/5 := by
  norm_num [carPairing, mode, modeFrame, Fin.sum_univ_two,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem neighbor_nonzero : carPairing (mode 0) (mode 1)≠0 := by
  rw [gncr_complex_overlap.1]
  norm_num [Complex.ext_iff]
private theorem reverse_nonzero : carPairing (mode 1) (mode 0)≠0 := by
  rw [gncr_complex_overlap.2]
  norm_num [Complex.ext_iff]

/-- The literal complex overlap feeds the adjacent full-Fock recovery. -/
theorem gncr_actual_neighbor_recovery :
    let N := carQuadratic jwCreate (mode 0) (mode 0)
    let M := carQuadratic jwCreate (mode 1) (mode 1)
    let q := carPairing (mode 0) (mode 1)
    carQuadratic jwCreate (mode 0) (mode 1)=
      (2*q)⁻¹ • (N*(N*M-M*N)-(N*M-M*N)*N+(N*M-M*N)+(2*q*star q) • N) :=
  carQuadratic_neighbor_recovery jwCreate gncr_actual_jw_car
    (mode 0) (mode 1) (mode_unit 0) neighbor_nonzero

theorem gncr_actual_reverse_recovery :
    let N := carQuadratic jwCreate (mode 1) (mode 1)
    let M := carQuadratic jwCreate (mode 0) (mode 0)
    let q := carPairing (mode 1) (mode 0)
    carQuadratic jwCreate (mode 1) (mode 0)=
      (2*q)⁻¹ • (N*(N*M-M*N)-(N*M-M*N)*N+(N*M-M*N)+(2*q*star q) • N) :=
  carQuadratic_neighbor_recovery jwCreate gncr_actual_jw_car
    (mode 1) (mode 0) (mode_unit 1) reverse_nonzero

/-- Replacing the conjugate overlap by the forward overlap gives a false row. -/
theorem gncr_wrong_overlap_conjugate_rejected :
    carQuadratic jwCreate (mode 0) (mode 0)*carQuadratic jwCreate (mode 1) (mode 1)-
      carQuadratic jwCreate (mode 1) (mode 1)*carQuadratic jwCreate (mode 0) (mode 0)≠
    carPairing (mode 0) (mode 1) •
      (carQuadratic jwCreate (mode 0) (mode 1)-carQuadratic jwCreate (mode 1) (mode 0)) := by
  intro h
  have he := congrArg (fun X : Operator 4 => (X 2 2).re) h
  norm_num [carQuadratic, carCreation, carAnnihilation, carPairing, mode, modeFrame,
    jwCreate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] at he

/-- A zero overlap leaves a nonzero off-diagonal quadratic row unrecovered
by the displayed adjacent division formula. -/
theorem gncr_zero_overlap_rejected :
    carPairing (coordinate 0) (coordinate 1)=0 ∧
    carQuadratic jwCreate (coordinate 0) (coordinate 0)*
        carQuadratic jwCreate (coordinate 1) (coordinate 1)-
      carQuadratic jwCreate (coordinate 1) (coordinate 1)*
        carQuadratic jwCreate (coordinate 0) (coordinate 0)=0 ∧
    carQuadratic jwCreate (coordinate 0) (coordinate 1)≠0 := by
  constructor
  · norm_num [carPairing, coordinate, Fin.sum_univ_two]
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [carQuadratic, carCreation, carAnnihilation, coordinate, jwCreate,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  · intro h
    have he := congrArg (fun X : Operator 4 => X 2 1) h
    norm_num [carQuadratic, carCreation, carAnnihilation, coordinate, jwCreate,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ] at he

/-- An intermediate nonorthogonal mode recovers a row with orthogonal endpoints. -/
theorem gncr_midpoint_orthogonal_endpoints :
    carQuadratic jwCreate (coordinate 0) (coordinate 1)=
      carQuadratic jwCreate (coordinate 0) (mode 1)*
        carQuadratic jwCreate (mode 1) (coordinate 1)-
      carQuadratic jwCreate (mode 1) (coordinate 1)*
        carQuadratic jwCreate (coordinate 0) (mode 1) := by
  have h := carQuadratic_midpoint jwCreate gncr_actual_jw_car
    (coordinate 0) (mode 1) (coordinate 1) (mode_unit 1)
  simpa [carPairing, coordinate, Fin.sum_univ_two] using h

/-- Every actual bare quadratic row consumes the two inverse columns. -/
theorem gncr_actual_inverse_frame (a b : Fin 2) :
    jwCreate a*(jwCreate b)ᴴ=
      ∑ i, ∑ j, (inverseFrame i a*star (inverseFrame j b)) •
        carQuadratic jwCreate (mode i) (mode j) :=
  carQuadratic_frame_expansion jwCreate modeFrame inverseFrame frame_inverse a b

theorem gncr_wrong_inverse_conjugate_rejected :
    jwCreate 0*(jwCreate 1)ᴴ≠
      ∑ i, ∑ j, (inverseFrame i 0*inverseFrame j 1) •
        carQuadratic jwCreate (mode i) (mode j) := by
  intro h
  have he := congrArg (fun X : Operator 4 => (X 2 2).im) h
  norm_num [carQuadratic, carCreation, carAnnihilation, mode, modeFrame, inverseFrame,
    jwCreate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] at he

/-- Both coordinates of the seed are occupied, with a genuinely complex anchor. -/
theorem gncr_mixed_seed_anchor :
    mixedSeed 0≠0 ∧ mixedSeed 1≠0 ∧ carPairing (mode 0) mixedSeed=1+Complex.I := by
  norm_num [mixedSeed, carPairing, mode, modeFrame, Fin.sum_univ_two, Complex.ext_iff]

theorem gncr_mixed_seed_pair
    (B : Subalgebra ℂ (Operator 4))
    (hN : carQuadratic jwCreate (mode 0) (mode 0)∈B)
    (hc : carCreation jwCreate mixedSeed∈B) (ha : carAnnihilation jwCreate mixedSeed∈B) :
    carCreation jwCreate (mode 0)∈B ∧ carAnnihilation jwCreate (mode 0)∈B := by
  apply carPair_mem_of_number_seed B jwCreate gncr_actual_jw_car (mode 0) mixedSeed _ hN hc ha
  rw [gncr_mixed_seed_anchor.2.2]
  norm_num [Complex.ext_iff]

/-- The annihilation component requires the conjugate anchor coefficient. -/
theorem gncr_wrong_annihilation_conjugate_rejected :
    carQuadratic jwCreate (mode 0) (mode 0)*carAnnihilation jwCreate mixedSeed-
      carAnnihilation jwCreate mixedSeed*carQuadratic jwCreate (mode 0) (mode 0)≠
      -(carPairing (mode 0) mixedSeed • carAnnihilation jwCreate (mode 0)) := by
  intro h
  have he := congrArg (fun X : Operator 4 => (X 0 2).im) h
  norm_num [carQuadratic, carCreation, carAnnihilation, carPairing, mode, modeFrame,
    mixedSeed, jwCreate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] at he

theorem gncr_actual_cubic_contraction :
    let u := mode 0
    let r := mode 1
    let p := coordinate 1
    let q := coordinate 0
    let V := carCreation jwCreate r*(1-2*(carCreation jwCreate p*carAnnihilation jwCreate q))
    (-1/2:ℂ) •
      (carCreation jwCreate u*(carAnnihilation jwCreate u*V+V*carAnnihilation jwCreate u)-
        (carAnnihilation jwCreate u*V+V*carAnnihilation jwCreate u)*carCreation jwCreate u)=
      (carPairing u p*carPairing q u) • carCreation jwCreate r-
        (carPairing u r*carPairing q u) • carCreation jwCreate p :=
  car_secondSpin_contraction jwCreate gncr_actual_jw_car (mode 0) (mode 1)
    (coordinate 1) (coordinate 0)


private def jwNumber (i : Fin 2) : Operator 4 := jwCreate i*(jwCreate i)ᴴ
private def jwParity (i : Fin 2) : Operator 4 := 1-(2:ℂ) • jwNumber i
private def jwPauli (q : Fin 2 × Fin 3) : Operator 4 :=
  ![![jwCreate 0+(jwCreate 0)ᴴ, Complex.I • (jwCreate 0-(jwCreate 0)ᴴ), jwParity 0],
    ![jwParity 0*(jwCreate 1+(jwCreate 1)ᴴ),
      Complex.I • (jwParity 0*(jwCreate 1-(jwCreate 1)ᴴ)), jwParity 1]] q.1 q.2

/-- The recovered CAR matrices reconstruct all six literal original Pauli axes. -/
theorem gncr_actual_jw_pauli_table (q : Fin 2 × Fin 3) :
    jwPauli q=Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q := by
  rcases q with ⟨i,j⟩
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [jwPauli, jwParity, jwNumber, jwCreate, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val', Matrix.conjTranspose_apply, Fin.sum_univ_succ] <;>
    norm_num [Fin.ext_iff]

private theorem jw_pauli_mem
    (B : Subalgebra ℂ (Operator 4))
    (hC : ∀ i, jwCreate i∈B) (hA : ∀ i, (jwCreate i)ᴴ∈B)
    (q : Fin 2 × Fin 3) : Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q∈B := by
  have hZ (i : Fin 2) : jwParity i∈B :=
    B.sub_mem B.one_mem (B.smul_mem (B.mul_mem (hC i) (hA i)) 2)
  rw [← gncr_actual_jw_pauli_table]
  rcases q with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact B.add_mem (hC 0) (hA 0)
  · exact B.smul_mem (B.sub_mem (hC 0) (hA 0)) Complex.I
  · exact hZ 0
  · exact B.mul_mem (hZ 0) (B.add_mem (hC 1) (hA 1))
  · exact B.smul_mem (B.mul_mem (hZ 0) (B.sub_mem (hC 1) (hA 1))) Complex.I
  · exact hZ 1

private def physicalCreate (i : Fin 2) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (jwCreate i)

private theorem physical_car : SourceCarRelations physicalCreate := by
  constructor
  · intro i j
    have h := congrArg Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (gncr_actual_jw_car.1 i j)
    simpa only [map_add, map_mul, map_zero, physicalCreate] using h
  · intro i j
    have h := congrArg Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (gncr_actual_jw_car.2 i j)
    simpa only [map_add, map_mul, map_smul, map_one, physicalCreate,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star] using h

private theorem physical_axes (q : Fin 2 × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 q∈Algebra.adjoin ℂ
      (Set.range physicalCreate ∪ Set.range (fun i => (physicalCreate i)ᴴ)) := by
  let B := Algebra.adjoin ℂ
    (Set.range physicalCreate ∪ Set.range (fun i => (physicalCreate i)ᴴ))
  let Braw := B.comap Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.toAlgHom
  have hC (i : Fin 2) : jwCreate i∈Braw :=
    Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)
  have hA (i : Fin 2) : (jwCreate i)ᴴ∈Braw := by
    change Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (jwCreate i)ᴴ∈B
    rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star]
    exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
  have h := jw_pauli_mem Braw hC hA q
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table]
  exact h

private theorem mode_path (i : Fin 2) :
    Relation.ReflTransGen (fun a b => carPairing (mode a) (mode b)≠0) i 0 := by
  fin_cases i
  · exact .refl
  · exact .tail .refl reverse_nonzero

/-- The complete original physical DLL parent consumes the actual two-mode
CAR recovery. Only its filtered number and mixed-seed controls remain inputs. -/
theorem gncr_physical_dll_consumer
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ)
    (hN : ∀ i, carQuadratic physicalCreate (mode i) (mode i)∈
      physicalFilteredPauliAlgebra H hH β)
    (hseed : carCreation physicalCreate mixedSeed∈physicalFilteredPauliAlgebra H hH β ∧
      carAnnihilation physicalCreate mixedSeed∈physicalFilteredPauliAlgebra H hH β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X=0 ↔
      ∃ c : ℂ, X=c • CFC.sqrt (hermGibbs H hH β) := by
  exact physicalDllPlainEnergy_eq_zero_iff_of_carFrame (by norm_num : 0<2)
    H hH β physicalCreate physical_car modeFrame inverseFrame frame_inverse
    mode_unit physical_axes hN (fun _ => 0) (fun _ => mixedSeed) (fun _ => hseed)
    (fun _ => by
      change carPairing (mode 0) mixedSeed ≠ 0
      rw [gncr_mixed_seed_anchor.2.2]
      norm_num [Complex.ext_iff]) mode_path X

private def jwPrefix (i : Fin 2) : Operator 4 :=
  if i=0 then 1 else Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (0,2)

private theorem jw_create_from_pauli (i : Fin 2) :
    jwCreate i=jwPrefix i*((1/2:ℂ) •
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (i,0)-Complex.I • Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (i,1))) ∧
    (jwCreate i)ᴴ=jwPrefix i*((1/2:ℂ) •
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (i,0)+Complex.I • Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (i,1))) := by
  constructor <;> ext a b <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [jwCreate, jwPrefix, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.one_apply, -Matrix.cons_mul, -Matrix.cons_val',
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem physical_create_mem_betaZero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (i : Fin 2) :
    physicalCreate i∈physicalFilteredPauliAlgebra H hH 0 ∧
      (physicalCreate i)ᴴ∈physicalFilteredPauliAlgebra H hH 0 := by
  let B := physicalFilteredPauliAlgebra H hH 0
  let Braw := B.comap Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.toAlgHom
  have hP (q : Fin 2 × Fin 3) : Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q∈Braw := by
    change Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals q)∈B
    rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table]
    apply Algebra.subset_adjoin
    exact ⟨q, physicalFilteredProposal_zero H hH _⟩
  have hprefix : jwPrefix i∈Braw := by
    unfold jwPrefix
    split_ifs
    · exact Braw.one_mem
    · exact hP (0,2)
  have hc : jwCreate i∈Braw := by
    rw [(jw_create_from_pauli i).1]
    exact Braw.mul_mem hprefix (Braw.smul_mem
      (Braw.sub_mem (hP (i,0)) (Braw.smul_mem (hP (i,1)) Complex.I)) (1/2))
  have ha : (jwCreate i)ᴴ∈Braw := by
    rw [(jw_create_from_pauli i).2]
    exact Braw.mul_mem hprefix (Braw.smul_mem
      (Braw.add_mem (hP (i,0)) (Braw.smul_mem (hP (i,1)) Complex.I)) (1/2))
  refine ⟨hc, ?_⟩
  change (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (jwCreate i))ᴴ∈B
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star]
  exact ha

/-- At the tracial endpoint the complete original filtered family supplies
every hypothesis of the nonorthogonal CAR consumer. -/
theorem gncr_physical_dll_betaZero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy H hH 0 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X=0 ↔
      ∃ c : ℂ, X=c • CFC.sqrt (hermGibbs H hH 0) := by
  let B := physicalFilteredPauliAlgebra H hH 0
  have hc (u : Fin 2 → ℂ) : carCreation physicalCreate u∈B :=
    B.sum_mem (fun i _ => B.smul_mem (physical_create_mem_betaZero H hH i).1 _)
  have ha (u : Fin 2 → ℂ) : carAnnihilation physicalCreate u∈B := by
    rw [carAnnihilation_sum]
    exact B.sum_mem (fun i _ => B.smul_mem (physical_create_mem_betaZero H hH i).2 _)
  apply gncr_physical_dll_consumer H hH 0 _ ⟨hc mixedSeed, ha mixedSeed⟩ X
  intro i
  exact B.mul_mem (hc (mode i)) (ha (mode i))

/-- The actual mixed seed keeps both complex bare-coordinate identities. -/
theorem gncr_bare_seed_orientations (a : Fin 2) :
    (jwCreate a*(jwCreate a)ᴴ)*carCreation jwCreate mixedSeed-
        carCreation jwCreate mixedSeed*(jwCreate a*(jwCreate a)ᴴ)=mixedSeed a • jwCreate a ∧
    (jwCreate a*(jwCreate a)ᴴ)*carAnnihilation jwCreate mixedSeed-
        carAnnihilation jwCreate mixedSeed*(jwCreate a*(jwCreate a)ᴴ)=
      -(star (mixedSeed a) • (jwCreate a)ᴴ) :=
  ⟨car_bare_number_creation_commutator jwCreate gncr_actual_jw_car a mixedSeed,
    car_bare_number_annihilation_commutator jwCreate gncr_actual_jw_car a mixedSeed⟩

/-- The two actual inverse column masses are one and two. -/
theorem gncr_inverse_column_masses :
    (∑ i, ‖inverseFrame i 0‖)=1 ∧ (∑ i, ‖inverseFrame i 1‖)=2 := by
  norm_num [inverseFrame, Fin.sum_univ_two, norm_mul, norm_div, Complex.norm_I]

theorem gncr_actual_inverse_gradient
    (ρ Y : Operator 4) (R : ℝ)
    (hrows : ∀ i j, kmsNorm ρ
      (carQuadratic jwCreate (mode i) (mode j)*Y-Y*carQuadratic jwCreate (mode i) (mode j))≤R) :
    kmsNorm ρ ((jwCreate 1*(jwCreate 1)ᴴ)*Y-Y*(jwCreate 1*(jwCreate 1)ᴴ))≤4*R := by
  have h := carQuadratic_frame_gradient jwCreate modeFrame inverseFrame frame_inverse ρ Y 1 1 R hrows
  simpa only [gncr_inverse_column_masses.2, show (2:ℝ)*2=4 by norm_num] using h

theorem gncr_paired_seed_budget
    (ρ Y : Operator 4) (KN KF : ℝ) (hKN : 0≤KN) (hKF : 0≤KF)
    (hN : KmsCommutatorBound ρ (carQuadratic jwCreate (mode 0) (mode 0)) KN)
    (hC : KmsCommutatorBound ρ (carCreation jwCreate mixedSeed) KF)
    (hA : KmsCommutatorBound ρ (carAnnihilation jwCreate mixedSeed) KF) :
    ‖1+Complex.I‖*carPairedGradient ρ Y jwCreate (mode 0)≤
      KN*carPairedGradient ρ Y jwCreate mixedSeed+
        Real.sqrt 2*KF*kmsNorm ρ
          (carQuadratic jwCreate (mode 0) (mode 0)*Y-Y*carQuadratic jwCreate (mode 0) (mode 0)) := by
  have h := carPairedGradient_number_seed jwCreate gncr_actual_jw_car
    ρ Y (mode 0) mixedSeed KN KF hKN hKF hN hC hA
  rwa [gncr_mixed_seed_anchor.2.2] at h

theorem gncr_zero_gradient_endpoint (ρ : Operator 4) (u : Fin 2 → ℂ) :
    carPairedGradient ρ 1 jwCreate u=0 := by
  simp [carPairedGradient, kmsNorm, kmsInner]

/-- The old cubic constant is one instance of the parameterized envelope. -/
theorem gncr_balanced_cubic_budget
    (F : ℕ → ℝ) (hbase : F 1≤32)
    (hstep : ∀ ell, 2≤ell →
      F ell≤(191/64:ℝ)*(F (ell/2)+F (ell-ell/2))+1)
    (ell : ℕ) (hell : 1≤ell) : F ell≤32*(ell:ℝ)^3 :=
  car_balanced_cubic_envelope F (191/64) 32 1 (by norm_num) (by norm_num)
    (by norm_num) hbase (by norm_num) hstep ell hell

theorem gncr_balanced_zero_budget (ell : ℕ) (hell : 1≤ell) :
    (0:ℝ)≤0*(ell:ℝ)^3 :=
  car_balanced_cubic_envelope (fun _ => 0) 3 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by intro k _; norm_num) ell hell

end

end QuantumAlgorithmResearchTests

/-! Audit every public theorem from the module and this regression. -/

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carAnnihilation_sum
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairing_swap
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carCreation_anticommute
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carAnnihilation_creation
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carAnnihilation_anticommute
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_quadratic_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carNumber_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carNumber_double_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_neighbor_recovery
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_midpoint
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_creation_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_annihilation_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_secondSpin_contraction
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carCreation_frame_expansion
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carAnnihilation_frame_expansion
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_frame_expansion
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_mem_of_neighbors
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_mem_of_midpoint
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_pair_mem_of_path
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPair_mem_of_number_seed
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPair_mem_of_anchor_transport
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carGenerators_mem_of_frame
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllPlainEnergy_eq_zero_iff_of_carFrame
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorBound_of_sharp_flat
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_jacobi_bound
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_number_seed
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_anchor_transport
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_linearCombination_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carQuadratic_frame_gradient
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairedGradient_frame
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_balanced_cubic_split
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_balanced_cubic_envelope
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carCreation_single
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairing_single_left
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.carPairing_single_right
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_bare_number_creation_commutator
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.car_bare_number_annihilation_commutator

#print axioms QuantumAlgorithmResearchTests.gncr_actual_jw_car
#print axioms QuantumAlgorithmResearchTests.gncr_complex_overlap
#print axioms QuantumAlgorithmResearchTests.gncr_actual_neighbor_recovery
#print axioms QuantumAlgorithmResearchTests.gncr_actual_reverse_recovery
#print axioms QuantumAlgorithmResearchTests.gncr_wrong_overlap_conjugate_rejected
#print axioms QuantumAlgorithmResearchTests.gncr_zero_overlap_rejected
#print axioms QuantumAlgorithmResearchTests.gncr_midpoint_orthogonal_endpoints
#print axioms QuantumAlgorithmResearchTests.gncr_actual_inverse_frame
#print axioms QuantumAlgorithmResearchTests.gncr_wrong_inverse_conjugate_rejected
#print axioms QuantumAlgorithmResearchTests.gncr_mixed_seed_anchor
#print axioms QuantumAlgorithmResearchTests.gncr_mixed_seed_pair
#print axioms QuantumAlgorithmResearchTests.gncr_wrong_annihilation_conjugate_rejected
#print axioms QuantumAlgorithmResearchTests.gncr_actual_cubic_contraction
#print axioms QuantumAlgorithmResearchTests.gncr_actual_jw_pauli_table
#print axioms QuantumAlgorithmResearchTests.gncr_physical_dll_consumer
#print axioms QuantumAlgorithmResearchTests.gncr_physical_dll_betaZero
#print axioms QuantumAlgorithmResearchTests.gncr_bare_seed_orientations
#print axioms QuantumAlgorithmResearchTests.gncr_inverse_column_masses
#print axioms QuantumAlgorithmResearchTests.gncr_actual_inverse_gradient
#print axioms QuantumAlgorithmResearchTests.gncr_paired_seed_budget
#print axioms QuantumAlgorithmResearchTests.gncr_zero_gradient_endpoint
#print axioms QuantumAlgorithmResearchTests.gncr_balanced_cubic_budget
#print axioms QuantumAlgorithmResearchTests.gncr_balanced_zero_budget
