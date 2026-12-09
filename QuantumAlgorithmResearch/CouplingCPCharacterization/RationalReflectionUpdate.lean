import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalHouseholderSafety
import Mathlib.Data.Rat.Floor
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! # Actual signed-floor rank-one reflection updates

`reflectUpdate` computes its denominator and inner-product row from one old
materialized table, then returns the rounded output as another table. It
rejects zero directions. `sourceUpdate` reads the original labelled current
column and the actual stored target, executes the first reflection, then
executes the optional second reflection on that first output. Same-source
contracts derive success and both denominator margins; neither safety nor
output accuracy is supplied as a certificate. Only individual rounding
errors are proved here, not the accumulated completion error or bit cost.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators

def roundNumerator (q : ℚ) (h : ℕ) : ℤ := q.num * (2^h : ℕ) / q.den

def roundDyadic (q : ℚ) (h : ℕ) : ℚ := roundNumerator q h / (2^h : ℕ)

theorem roundNumerator_floor (q : ℚ) (h : ℕ) :
    roundNumerator q h = ⌊q * ((2^h : ℕ) : ℚ)⌋ := by
  rw [roundNumerator,← Rat.floor_intCast_div_natCast]
  congr 1
  push_cast
  calc
    (q.num : ℚ) * 2^h / q.den = ((q.num : ℚ) / q.den) * 2^h := by ring
    _ = q * 2^h := by rw [Rat.num_div_den]

theorem roundDyadic_bounds (q : ℚ) (h : ℕ) :
    q-1/((2^h : ℕ) : ℚ) < roundDyadic q h ∧ roundDyadic q h ≤ q := by
  have hp : (0 : ℚ) < ((2^h : ℕ) : ℚ) := by positivity
  rw [roundDyadic,roundNumerator_floor]
  constructor
  · apply (lt_div_iff₀ hp).mpr
    have hl := Int.lt_floor_add_one (q*((2^h : ℕ) : ℚ))
    field_simp
    nlinarith
  · apply (div_le_iff₀ hp).mpr
    exact Int.floor_le _

theorem roundDyadic_error (q : ℚ) (h : ℕ) :
    |roundDyadic q h - q| < 1/((2^h : ℕ) : ℚ) := by
  obtain ⟨hl,hu⟩ := roundDyadic_bounds q h
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith


structure ReflectionUpdate (D : ℕ) where
  normSq : ℚ
  row : Vector ℚ D
  table : Vector (Vector ℚ D) D

def reflectUpdate {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) : Option (ReflectionUpdate D) :=
  let norm := ∑ i, (v.get i)^2
  if norm = 0 then none else
    let row := Vector.ofFn (fun j => ∑ i, v.get i * Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j)
    let table := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData (fun i j =>
      roundDyadic (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j - 2*v.get i*row.get j/norm) h)
    some ⟨norm,row,table⟩

def unroundedUpdate {D : ℕ} (M : Matrix (Fin D) (Fin D) ℚ) (v : Fin D → ℚ) :
    Matrix (Fin D) (Fin D) ℚ :=
  fun i j => M i j - 2*v i*(∑ a, v a*M a j)/(∑ a, v a^2)

/-- Exact left Householder multiplication, before the entrywise rounding. -/
theorem unroundedUpdate_mul {D : ℕ} (M : Matrix (Fin D) (Fin D) ℚ) (v : Fin D → ℚ) :
    unroundedUpdate M v = (1 - (2/(∑ a, v a^2)) • Matrix.vecMulVec v v) * M := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  ext i j
  simp only [unroundedUpdate,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.vecMulVec_apply]
  rw [show (∑ a, v i*v a*M a j) = v i*(∑ a, v a*M a j) by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring]
  ring

theorem reflectUpdate_reject_iff {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) : reflectUpdate M v h = none ↔ (∑ i, (v.get i)^2) = 0 := by
  simp only [reflectUpdate]
  split_ifs with hz <;> simp [hz]

theorem reflectUpdate_exists {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (hv : (∑ i, (v.get i)^2) ≠ 0) : ∃ out, reflectUpdate M v h = some out := by
  simp only [reflectUpdate,if_neg hv]
  exact ⟨_,rfl⟩

theorem reflectUpdate_data {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) :
    out.normSq = (∑ i, (v.get i)^2) ∧ out.normSq ≠ 0 ∧
    (∀ j, out.row.get j = ∑ i, v.get i*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j) ∧
    (∀ i j, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j =
      roundDyadic (unroundedUpdate (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a) i j) h) := by
  simp only [reflectUpdate] at hout
  split_ifs at hout with hz
  simp only [Option.some.injEq] at hout
  subst out
  refine ⟨rfl,hz,?_,?_⟩
  · intro j
    simp [Vector.get]
  · intro i j
    simp [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix_materializeData,unroundedUpdate,Vector.get]

theorem reflectUpdate_error {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) (i j : Fin D) :
    let z := unroundedUpdate (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a) i j
    z - 1/((2^h : ℕ) : ℚ) < Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j ∧
    Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j ≤ z ∧
    |Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j-z| < 1/((2^h : ℕ) : ℚ) := by
  dsimp only
  rw [(reflectUpdate_data M v h out hout).2.2.2 i j]
  exact ⟨(roundDyadic_bounds _ h).1,(roundDyadic_bounds _ h).2,roundDyadic_error _ h⟩


structure DirectionUpdate (D : ℕ) where
  first : ReflectionUpdate D
  second : Option (ReflectionUpdate D)

def DirectionUpdate.resultTable {D : ℕ} (out : DirectionUpdate D) : Vector (Vector ℚ D) D :=
  match out.second with
  | none => out.first.table
  | some z => z.table

def applyDirection {D : ℕ} (M : Vector (Vector ℚ D) D) (d : DirectionStep D)
    (h : ℕ) : Option (DirectionUpdate D) := do
  let first ← reflectUpdate M d.first h
  match d.second with
  | none => some ⟨first,none⟩
  | some v =>
    let second ← reflectUpdate first.table v h
    some ⟨first,some second⟩

theorem applyDirection_exists {D : ℕ} (M : Vector (Vector ℚ D) D) (d : DirectionStep D)
    (h : ℕ) (hf : (∑ i, (d.first.get i)^2) ≠ 0)
    (hs : ∀ v, d.second = some v → (∑ i, (v.get i)^2) ≠ 0) :
    ∃ out, applyDirection M d h = some out := by
  obtain ⟨first,hfirst⟩ := reflectUpdate_exists M d.first h hf
  cases hv : d.second with
  | none => exact ⟨⟨first,none⟩,by simp [applyDirection,hfirst,hv]⟩
  | some v =>
    obtain ⟨second,hsecond⟩ := reflectUpdate_exists first.table v h (hs v hv)
    exact ⟨⟨first,some second⟩,by simp [applyDirection,hfirst,hv,hsecond]⟩

theorem applyDirection_data {D : ℕ} (M : Vector (Vector ℚ D) D) (d : DirectionStep D)
    (h : ℕ) (out : DirectionUpdate D) (hout : applyDirection M d h = some out) :
    reflectUpdate M d.first h = some out.first ∧
    ((d.second = none ∧ out.second = none) ∨
      ∃ v z, d.second = some v ∧ out.second = some z ∧ reflectUpdate out.first.table v h = some z) := by
  cases hf : reflectUpdate M d.first h with
  | none => simp [applyDirection,hf] at hout
  | some f =>
    cases hv : d.second with
    | none =>
      simp [applyDirection,hf,hv] at hout
      subst out
      exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    | some v =>
      cases hs : reflectUpdate f.table v h with
      | none => simp [applyDirection,hf,hv,hs] at hout
      | some z =>
        simp [applyDirection,hf,hv,hs] at hout
        subst out
        exact ⟨rfl,Or.inr ⟨v,z,rfl,rfl,hs⟩⟩

/-- Read the current matrix column at the original input label. Valid source
metadata proves the index is in range; no column certificate is an input. -/
def currentColumn {D : ℕ} (M : Vector (Vector ℚ D) D) (a : ℕ) : Fin D → ℚ :=
  fun j => (M.get j).toList.getD a 0

theorem currentColumn_eq {D : ℕ} (M : Vector (Vector ℚ D) D) (a : Fin D) :
    currentColumn M a.val = fun j => Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M j a := by
  funext j
  simp [currentColumn,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix,Vector.get,List.getD_eq_getElem?_getD]

/-- The total reader's default cannot hide a truncated source column. -/
theorem currentColumn_source_eq (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a : Fin n) (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    ∃ aD : Fin (2^T.registerBits), aD.val = a.val ∧
      currentColumn M a.val = fun j => Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M j aD := by
  have hdim : n ≤ 2^T.registerBits := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
  let aD : Fin (2^T.registerBits) := ⟨a.val,lt_of_lt_of_le a.isLt hdim⟩
  exact ⟨aD,rfl,currentColumn_eq M aD⟩

def sourceUpdate {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    Option (DirectionUpdate (2^T.registerBits)) :=
  (sourceDirection T a x (currentColumn M a.val)).bind (fun d => applyDirection M d T.classicalBits)

theorem sourceUpdate_endpoint {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    ∃ d out, sourceDirection T a x (currentColumn M a.val) = some d ∧
      sourceUpdate T a x M = some out ∧
      reflectUpdate M d.first T.classicalBits = some out.first ∧
      (1/2 : ℚ) ≤ out.first.normSq ∧
      ((d.second = none ∧ out.second = none) ∨
        ∃ v z, d.second = some v ∧ out.second = some z ∧
          reflectUpdate out.first.table v T.classicalBits = some z ∧ (1/2 : ℚ) ≤ z.normSq) := by
  obtain ⟨d,hd,hf,_,_,hs⟩ := sourceDirection_endpoint S C P hC hP k T hT a x ha (currentColumn M a.val)
  have hfn : (∑ i, (d.first.get i)^2) ≠ 0 := by linarith
  have hsn : ∀ v, d.second = some v → (∑ i, (v.get i)^2) ≠ 0 := by
    intro v hv
    have hvn := (hs v hv).1
    linarith
  obtain ⟨out,hout⟩ := applyDirection_exists M d T.classicalBits hfn hsn
  obtain ⟨hfirst,hsecond⟩ := applyDirection_data M d T.classicalBits out hout
  refine ⟨d,out,hd,by simp [sourceUpdate,hd,hout],hfirst,?_,?_⟩
  · rw [(reflectUpdate_data M d.first T.classicalBits out.first hfirst).1]
    exact hf
  · rcases hsecond with hzero | ⟨v,z,hv,hz,hup⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨v,z,hv,hz,hup,?_⟩
      rw [(reflectUpdate_data out.first.table v T.classicalBits z hup).1]
      exact (hs v hv).1

theorem sourceUpdate_skipped (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : ¬0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) : sourceUpdate T a x M = none := by
  simp [sourceUpdate,sourceDirection_skipped n C P k T hT a x ha]

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
