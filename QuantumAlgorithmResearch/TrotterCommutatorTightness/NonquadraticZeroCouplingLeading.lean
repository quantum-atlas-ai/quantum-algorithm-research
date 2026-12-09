import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticInput
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialWindow
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch (normalizedDefect nearInput nearA nearB near_sum
  coefficientWord_matrix_map)
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff coefficientWord
  coefficientWord_append coefficientExp_add)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def slotSeries {N : ℕ} (j : Fin N) :
    PowerSeries LocalMatrix →+* PowerSeries (RegisterMatrix N) :=
  PowerSeries.map (slotHom j)

private theorem slotSeries_coeff {N : ℕ} (j : Fin N)
    (f : PowerSeries LocalMatrix) (n : ℕ) :
    PowerSeries.coeff n (slotSeries j f) = slot j (PowerSeries.coeff n f) := by
  exact PowerSeries.coeff_map _ _ _

private theorem slotSeries_exp {N : ℕ} (j : Fin N) (A : LocalMatrix) :
    slotSeries j (coefficientExp A 1) = coefficientExp (slot j A) 1 := by
  apply PowerSeries.ext
  intro n
  simp only [slotSeries_coeff, coefficientExp_coeff, slot_smul]
  rw [show slot j (A^n) = (slot j A)^n from map_pow (slotHom j) A n]

private theorem slotSeries_commute {N : ℕ} (j k : Fin N) (hjk : j ≠ k)
    (f g : PowerSeries LocalMatrix) : Commute (slotSeries j f) (slotSeries k g) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul, slotSeries_coeff]
  refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij hij kl hkl he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro ij hij
    refine ⟨(ij.2,ij.1), ?_, rfl⟩
    simp only [Finset.mem_antidiagonal] at hij ⊢
    omega
  · intro ij _
    exact (slot_commute j k hjk _ _).eq

private theorem list_prod_insert_factor {R ι : Type} [Monoid R] [DecidableEq ι]
    (js : List ι) (j : ι) (E : R) (F : ι → R)
    (hn : js.Nodup) (hj : j ∈ js)
    (hc : ∀ i ∈ js, i ≠ j → Commute E (F i)) :
    (js.map (fun i => if i=j then E*F i else F i)).prod = E*(js.map F).prod := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hij : i=j
    · subst i
      have ht : js.map (fun i => if i=j then E*F i else F i) = js.map F := by
        apply List.map_congr_left
        intro i hi
        exact if_neg (by intro he; subst i; exact hn'.1 hi)
      rw [List.map_cons, List.prod_cons, if_pos rfl, ht, mul_assoc]
      rfl
    · have hj' : j ∈ js := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have ht := ih hn'.2 hj' (fun i hi h => hc i (List.mem_cons_of_mem _ hi) h)
      simp only [List.map_cons, if_neg hij, List.prod_cons, ht]
      rw [← mul_assoc, ← (hc i (List.mem_cons_self) hij).eq, mul_assoc]

/-- Formal coefficient factorization uses the same tagged list and filtering
as the actual word. Only distinct register slots are commuted. -/
theorem coefficientWord_liftTags_slots {N : ℕ} (ts : List (Tagged N)) :
    coefficientWord (liftTags ts) =
      ((List.finRange N).map (fun j =>
        PowerSeries.map (slotHom j) (coefficientWord (pick j ts)))).prod := by
  change coefficientWord (liftTags ts) =
    ((List.finRange N).map (fun j => slotSeries j (coefficientWord (pick j ts)))).prod
  induction ts with
  | nil => simp [liftTags, pick, coefficientWord]
  | cons z ts ih =>
    rcases z with ⟨j,A⟩
    change coefficientExp (slot j A) 1*coefficientWord (liftTags ts) = _
    rw [← slotSeries_exp, ih]
    have hf (i : Fin N) :
        slotSeries i (coefficientWord (pick i ((j,A)::ts))) =
          if i=j then slotSeries j (coefficientExp A 1)*
            slotSeries i (coefficientWord (pick i ts))
          else slotSeries i (coefficientWord (pick i ts)) := by
      by_cases hij : i=j
      · subst i
        simp [pick, coefficientWord]
      · simp only [pick, if_neg (Ne.symm hij), if_neg hij]
    simp_rw [hf]
    symm
    apply list_prod_insert_factor _ j _ _ (List.nodup_finRange N) (by simp)
    intro i _ hij
    exact slotSeries_commute j i (Ne.symm hij) _ _

private theorem coefficientExp_commuting_add {R : Type} [Ring R] [Algebra ℝ R]
    (A B : R) (hc : Commute A B) :
    coefficientExp A 1*coefficientExp B 1 = coefficientExp (A+B) 1 := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul, coefficientExp_coeff, one_pow, one_div]
  rw [hc.add_pow', Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_mul_smul_comm, smul_smul]
  congr 1
  rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

private theorem coefficientExp_zero {R : Type} [Ring R] [Algebra ℝ R] :
    coefficientExp (0 : R) 1 = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coefficientExp_coeff]

private theorem slotSeries_ideal_product {N : ℕ} (js : List (Fin N))
    (H : LocalMatrix) (hn : js.Nodup) :
    (js.map (fun j => slotSeries j (coefficientExp H 1))).prod =
      coefficientExp ((js.map (fun j => slot j H)).sum) 1 := by
  induction js with
  | nil => simpa using coefficientExp_zero.symm
  | cons j js ih =>
    have hn' := List.nodup_cons.mp hn
    have hc : Commute (slot j H) ((js.map (fun i => slot i H)).sum) := by
      apply Commute.list_sum_right
      intro B hB
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hB
      exact slot_commute j i (by intro he; subst i; exact hn'.1 hi) H H
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih hn'.2, slotSeries_exp, coefficientExp_commuting_add _ _ hc]

private theorem coeff_mul_low_zero_left {R : Type} [Ring R]
    (f g : PowerSeries R) (d : ℕ) (hf : ∀ n < d, PowerSeries.coeff n f = 0) :
    PowerSeries.coeff d (f*g) = PowerSeries.coeff d f*PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_single (d,0)
  · intro ij hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    have hnd : ij.1 ≠ d := by
      intro he
      apply hne
      exact Prod.ext he (by omega)
    rw [hf ij.1 (by omega), zero_mul]
  · simp

private theorem coeff_mul_low_zero_right {R : Type} [Ring R]
    (f g : PowerSeries R) (d : ℕ) (hg : ∀ n < d, PowerSeries.coeff n g = 0) :
    PowerSeries.coeff d (f*g) = PowerSeries.coeff 0 f*PowerSeries.coeff d g := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_single (0,d)
  · intro ij hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    have hnd : ij.2 ≠ d := by
      intro he
      apply hne
      exact Prod.ext (by omega) he
    rw [hg ij.2 (by omega), mul_zero]
  · simp

private theorem coeff_mul_leading_difference {R : Type} [Ring R]
    (f g F G : PowerSeries R) (d : ℕ)
    (hf : ∀ n < d, PowerSeries.coeff n f = PowerSeries.coeff n F)
    (hg : ∀ n < d, PowerSeries.coeff n g = PowerSeries.coeff n G)
    (hF : PowerSeries.coeff 0 F = 1) (hg0 : PowerSeries.coeff 0 g = 1) :
    PowerSeries.coeff d (f*g)-PowerSeries.coeff d (F*G) =
      (PowerSeries.coeff d f-PowerSeries.coeff d F)+
        (PowerSeries.coeff d g-PowerSeries.coeff d G) := by
  have he : f*g-F*G = (f-F)*g+F*(g-G) := by noncomm_ring
  rw [← map_sub, he, map_add,
    coeff_mul_low_zero_left _ _ d (by intro n hn; simp [hf n hn]),
    coeff_mul_low_zero_right _ _ d (by intro n hn; simp [hg n hn]), hF, hg0]
  simp only [map_sub, mul_one, one_mul]

private theorem coeff_product_low_equal {R ι : Type} [Ring R]
    (js : List ι) (f g : ι → PowerSeries R) (d : ℕ)
    (h : ∀ i ∈ js, ∀ n < d, PowerSeries.coeff n (f i) = PowerSeries.coeff n (g i)) :
    ∀ n < d, PowerSeries.coeff n (js.map f).prod = PowerSeries.coeff n (js.map g).prod := by
  induction js with
  | nil => intro n _; rfl
  | cons i js ih =>
    intro n hn
    simp only [List.map_cons, List.prod_cons, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    rw [h i (List.mem_cons_self) ij.1 (by omega),
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) ij.2 (by omega)]

private theorem coeff_product_zero_one {R ι : Type} [Ring R]
    (js : List ι) (f : ι → PowerSeries R)
    (hf0 : ∀ i ∈ js, PowerSeries.coeff 0 (f i) = 1) :
    PowerSeries.coeff 0 (js.map f).prod = 1 := by
  induction js with
  | nil => simp
  | cons i js ih =>
    simp only [List.map_cons, List.prod_cons, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul]
    have ha := hf0 i (List.mem_cons_self)
    have hb := ih (fun j hj => hf0 j (List.mem_cons_of_mem _ hj))
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at ha hb
    rw [ha, hb, one_mul]

private theorem coeff_product_leading_difference {R ι : Type} [Ring R]
    (js : List ι) (f g : ι → PowerSeries R) (d : ℕ)
    (h : ∀ i ∈ js, ∀ n < d, PowerSeries.coeff n (f i) = PowerSeries.coeff n (g i))
    (hf0 : ∀ i ∈ js, PowerSeries.coeff 0 (f i) = 1)
    (hg0 : ∀ i ∈ js, PowerSeries.coeff 0 (g i) = 1) :
    PowerSeries.coeff d (js.map f).prod-PowerSeries.coeff d (js.map g).prod =
      (js.map (fun i => PowerSeries.coeff d (f i)-PowerSeries.coeff d (g i))).sum := by
  induction js with
  | nil => simp
  | cons i js ih =>
    have ht : PowerSeries.coeff 0 (js.map f).prod = 1 :=
      coeff_product_zero_one js f (fun j hj => hf0 j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [coeff_mul_leading_difference _ _ _ _ d (h i (by simp))
      (coeff_product_low_equal js f g d (fun j hj => h j (by simp [hj])))
      (hg0 i (by simp)) ht]
    rw [ih (fun j hj => h j (by simp [hj])) (fun j hj => hf0 j (by simp [hj]))
      (fun j hj => hg0 j (by simp [hj]))]

private theorem coefficientWord_coeff {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (n : ℕ) :
    PowerSeries.coeff n (coefficientWord xs) = suzukiSeries xs n := by
  simpa using coefficientWord_matrix_map (AlgHom.id ℝ (Matrix I I ℂ)) xs n

theorem zero_coupling_leading_slot_sum (N k : ℕ) (ε : ℝ) :
    suzukiSeries (recursiveSuzukiGenerators (input N ε 0) k) (2*k+3) -
      (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε 0)^(2*k+3) =
      ∑ j : Fin N, slot j (normalizedDefect k ε) := by
  let W := coefficientWord (recursiveSuzukiGenerators [nearA ε, nearB ε] k)
  let E := coefficientExp (nearA ε+nearB ε) 1
  let f := fun j : Fin N => slotSeries j W
  let g := fun j : Fin N => slotSeries j E
  have hmatch (n : ℕ) (hn : n < 2*k+3) : PowerSeries.coeff n W = PowerSeries.coeff n E := by
    dsimp only [W,E]
    rw [coefficientWord_coeff, coefficientExp_coeff]
    have h := recursive_suzuki_all_even_order_coefficients (Fin 2)
      [nearA ε,nearB ε] k n (by omega)
    simpa only [List.sum_cons, List.sum_nil, add_zero, one_pow, one_div] using h
  have hw : coefficientWord (recursiveSuzukiGenerators (nearInput N ε) k) =
      ((List.finRange N).map f).prod := by
    rw [nearInput, interleaved, ← liftTags_taggedSuzuki, coefficientWord_liftTags_slots]
    simp only [pick_taggedSuzuki, pick_interleaved]
    rfl
  have hs : ((List.finRange N).map (fun j => slot j (nearA ε+nearB ε))).sum =
      hamiltonian N ε 0 := by
    simp [List.finRange, List.map_ofFn, List.sum_ofFn, near_sum, hamiltonian, bond]
  have he : ((List.finRange N).map g).prod = coefficientExp (hamiltonian N ε 0) 1 := by
    dsimp only [g,E]
    rw [slotSeries_ideal_product _ _ (List.nodup_finRange N), hs]
  have hf0 (j : Fin N) : PowerSeries.coeff 0 (f j) = 1 := by
    change PowerSeries.coeff 0 (slotSeries j W) = 1
    rw [slotSeries_coeff, hmatch 0 (by omega)]
    simp [E, coefficientExp_coeff, slot_one]
  have hg0 (j : Fin N) : PowerSeries.coeff 0 (g j) = 1 := by
    simp [g,E,slotSeries_coeff,coefficientExp_coeff,slot_one]
  have hdiff (j : Fin N) :
      PowerSeries.coeff (2*k+3) (f j)-PowerSeries.coeff (2*k+3) (g j) =
        slot j (normalizedDefect k ε) := by
    dsimp only [f,g]
    rw [slotSeries_coeff, slotSeries_coeff]
    change (slotHom j) _-(slotHom j) _ = (slotHom j) _
    rw [← map_sub]
    congr 1
    simp only [W,E,coefficientWord_coeff,coefficientExp_coeff,one_pow,one_div,normalizedDefect]
  calc
    _ = PowerSeries.coeff (2*k+3) ((List.finRange N).map f).prod-
        PowerSeries.coeff (2*k+3) ((List.finRange N).map g).prod := by
      rw [zero_coupling_suzukiSeries, ← coefficientWord_coeff, hw, he]
      simp only [coefficientExp_coeff, one_pow, one_div]
    _ = ((List.finRange N).map (fun j =>
        PowerSeries.coeff (2*k+3) (f j)-PowerSeries.coeff (2*k+3) (g j))).sum := by
      apply coeff_product_leading_difference
      · intro j _ n hn
        dsimp only [f,g]
        rw [slotSeries_coeff, slotSeries_coeff, hmatch n hn]
      · intro j _; exact hf0 j
      · intro j _; exact hg0 j
    _ = _ := by
      simp_rw [hdiff]
      simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]

#print axioms coefficientWord_liftTags_slots
#print axioms zero_coupling_leading_slot_sum
end TrotterNonquadraticResearch
