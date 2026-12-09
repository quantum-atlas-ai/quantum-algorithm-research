import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalReflectionUpdate
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict consumers of signed floor, the actual old-table update, and the
original-source/current-column/two-reflection execution chain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPReflectionUpdate
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators

example (q : ℚ) (h : ℕ) :
    roundNumerator q h = ⌊q * ((2^h : ℕ) : ℚ)⌋ :=
  roundNumerator_floor q h

example (q : ℚ) (h : ℕ) :
    q-1/((2^h : ℕ) : ℚ) < roundDyadic q h ∧ roundDyadic q h ≤ q :=
  roundDyadic_bounds q h

example {D : ℕ} (M : Matrix (Fin D) (Fin D) ℚ) (v : Fin D → ℚ) :
    unroundedUpdate M v = (1 - (2/(∑ a, v a^2)) • Matrix.vecMulVec v v) * M :=
  unroundedUpdate_mul M v

example {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) : reflectUpdate M v h = none ↔ (∑ i, (v.get i)^2) = 0 :=
  reflectUpdate_reject_iff M v h

example {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) :
    out.normSq = (∑ i, (v.get i)^2) ∧ out.normSq ≠ 0 ∧
    (∀ j, out.row.get j = ∑ i, v.get i*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j) ∧
    (∀ i j, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j =
      roundDyadic (unroundedUpdate (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a) i j) h) :=
  reflectUpdate_data M v h out hout

example {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) (i j : Fin D) :
    let z := unroundedUpdate (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a) i j
    z - 1/((2^h : ℕ) : ℚ) < Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j ∧
    Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j ≤ z ∧
    |Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j-z| < 1/((2^h : ℕ) : ℚ) :=
  reflectUpdate_error M v h out hout i j

example {D : ℕ} (M : Vector (Vector ℚ D) D) (a : Fin D) :
    currentColumn M a.val = fun j => Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M j a :=
  currentColumn_eq M a

example {n : ℕ} (S : General.CouplingSource (Fin n))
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
          reflectUpdate out.first.table v T.classicalBits = some z ∧ (1/2 : ℚ) ≤ z.normSq) :=
  sourceUpdate_endpoint S C P hC hP k T hT a x ha M

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : ¬0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) : sourceUpdate T a x M = none :=
  sourceUpdate_skipped n C P k T hT a x ha M

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P : Fin n → Fin n → ℚ) (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a : Fin n) (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    ∃ aD : Fin (2^T.registerBits), aD.val = a.val ∧
      currentColumn M a.val = fun j => Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M j aD :=
  currentColumn_source_eq n C P k T hT a M

-- Signed floor is asymmetric, including at h=0; it is not truncation.
example : roundDyadic (-1/3) 2 = -1/2 ∧ roundDyadic (1/3) 2 = 1/4 ∧
    roundDyadic (-1/3) 0 = -1 ∧ roundDyadic (-1/2) 2 = -1/2 := by decide +kernel

def mixed : Vector (Vector ℚ 2) 2 := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData ![![(1/3),(-2/5)],![(7/11),(-13/17)]]
def v : Vector ℚ 2 := Vector.ofFn ![1,2]
-- Non-symmetric old table distinguishes left from right multiplication and
-- simultaneous from in-place updates. Full row and denominator are consumed.
example : (match reflectUpdate mixed v 3 with
    | none => false
    | some z => decide (z.normSq = 5) && decide (z.row.toList = [53/33,-164/85]) &&
      decide (z.table.toList.map Vector.toList = [[-3/8,1/4],[-3/4,3/4]])) = true := by decide +kernel
example : reflectUpdate mixed (Vector.ofFn (fun _ => 0)) 3 = none := by decide +kernel
example : (reflectUpdate (D := 0) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) (Vector.ofFn (fun j => Fin.elim0 j)) 3).isNone = true := by decide +kernel

-- Dot-zero chooses two reflections, applied in order; c=0 does not become w.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match sourceUpdate t 0 0 (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData (fun _ _ => 0)) with
      | none => false
      | some z => decide (z.first.normSq = 1) &&
        decide (z.first.table.toList.map Vector.toList = [[0]]) &&
        z.second.isSome && decide (z.resultTable.toList.map Vector.toList = [[0]])) = true := by decide +kernel
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match sourceUpdate t 0 0 (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) with
      | none => false
      | some z => decide (z.first.normSq = 4) &&
        decide (z.first.table.toList.map Vector.toList = [[-1]]) &&
        z.second.isSome && decide (z.resultTable.toList.map Vector.toList = [[1]])) = true := by decide +kernel
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match sourceUpdate t 0 0 (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData (fun _ _ => -1)) with
      | none => false
      | some z => decide (z.first.normSq = 4) &&
        z.second.isNone && decide (z.resultTable.toList.map Vector.toList = [[1]])) = true := by decide +kernel

end Tests.CouplingCPReflectionUpdate
