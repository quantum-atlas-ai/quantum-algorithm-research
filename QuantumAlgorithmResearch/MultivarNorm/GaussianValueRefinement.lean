module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailList

/-! # Value refinement from saved source runs to the numerical program

These equalities do not transfer machine costs or assert a compiler optimization.
The source records below occur only in proofs, not in the numerical driver.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
open Qatlib.Concepts.SdpDuality.StrongDuality

/-- Source Gaussian addition refines numerical addition. -/
theorem add_source (x y : GaussianRational) :
    (GaussianStructural.add x y).value = add x y := by
  simp only [GaussianStructural.add,BinomialStructural.ratAdd_value,add]

/-- Source conjugation refines numerical conjugation. -/
theorem conj_source (x : GaussianRational) :
    (GaussianStructural.conj x).value = conj x := by
  simp only [GaussianStructural.conj,BinomialStructural.ratSub_value,conj]

/-- Source Gaussian multiplication refines numerical multiplication. -/
theorem mul_source (x y : GaussianRational) :
    (GaussianStructural.mul x y).value = mul x y := by
  simp only [GaussianStructural.mul,BinomialStructural.ratMul_value,
    BinomialStructural.ratSub_value,BinomialStructural.ratAdd_value,mul]

/-- Dot products preserve every position of an arbitrary ordered index list. -/
theorem dot_source {ι : Type} (x y : ι → GaussianRational) (is : List ι) :
    (GaussianStructural.dot x y is).value = dot x y is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [GaussianStructural.dot,dot,add_source,mul_source,ih]

/-- Source and numerical sums agree without a distinctness assumption. -/
theorem sum_source {ι : Type} (x : ι → GaussianRational) (is : List ι) :
    (GaussianStructural.sum x is).value = sum x is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [GaussianStructural.sum,sum,add_source,ih]

/-- The source tabulator returns the vector of its actual child values. -/
theorem tabulate_source {α : Type} {n : ℕ}
    (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) :
    (GaussianStructural.tabulate f).value = Vector.ofFn (fun i => (f i).value) := by
  apply Vector.ext
  intro i hi
  simp [GaussianStructural.tabulate]

/-- Cached conjugates agree entry by entry. -/
theorem conjugates_source {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (v : Vector GaussianRational r) :
    (CompactTailShared.conjugates v).value = conjugates is hi v := by
  simp only [CompactTailShared.conjugates,conjugates,tabulate_eq,tabulate_source,conj_source]

/-- Cached adjoint tables agree on the canonical indices. -/
theorem adjoints_source {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A : Vector (GaussianRationalTable r) k) :
    (CompactTailShared.adjoints A).value = adjoints is hi js hj A := by
  simp only [CompactTailShared.adjoints,adjoints,table,GaussianStructural.table,
    tabulate_eq,tabulate_source,conj_source]

/-- The initial outer table has the same numerical entries. -/
theorem outer_source {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (v cv : Vector GaussianRational r) :
    (CompactTailShared.outer v cv).value = outer is hi v cv := by
  simp only [CompactTailShared.outer,outer,table,GaussianStructural.table,tabulate_eq,tabulate_source,mul_source]

/-- One complete left/product/letter step preserves its output table. -/
theorem step_source {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    (CompactTailShared.stepWithIndices A adj is js Y).value = step is hi js hj A adj Y := by
  simp only [CompactTailShared.stepWithIndices,step,table,GaussianStructural.table,
    tabulate_eq,tabulate_source,dot_source,sum_source]

/-- Returning matrix addition preserves its output table. -/
theorem tailAdd_source {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (X Y : GaussianRationalTable r) :
    (CompactTailShared.tailAdd X Y).value = tailAdd is hi X Y := by
  simp only [CompactTailShared.tailAdd,tailAdd,table,GaussianStructural.table,
    tabulate_eq,tabulate_source,add_source]

/-- Proof adapter only; the numerical driver never constructs a source Run. -/
def Packet.toShared {α : Type} {n : ℕ} (p : Packet α n) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket α n :=
  ⟨p.head,p.rest,p.rest_length⟩

/-- The proof adapter commutes with prepending a saved head. -/
@[simp] theorem Packet.toShared_prepend {α : Type} {n : ℕ} (p : Packet α n) (x : α) :
    (p.prepend x).toShared = p.toShared.prepend x := rfl

/-- The proof adapter preserves the packet head. -/
@[simp] theorem Packet.toShared_head {α : Type} {n : ℕ} (p : Packet α n) :
    p.toShared.head = p.head := rfl

/-- The entire numerical recursion agrees with the saved source packet. -/
theorem run_source {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r) :
    (run is hi js hj A adj n Y).toShared =
      (CompactTailShared.runList A adj is js n Y).arithmetic.value := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    let next := step is hi js hj A adj Y
    let sourceNext := CompactTailShared.stepWithIndices A adj is js Y
    let child := run is hi js hj A adj n next
    let sourceChild := CompactTailShared.runList A adj is js n sourceNext.value
    have hn : sourceNext.value = next := step_source is hi js hj A adj Y
    have hc : child.toShared = sourceChild.arithmetic.value := by
      dsimp only [child,sourceChild]
      rw [hn]
      exact ih next
    have hh : child.head = sourceChild.arithmetic.value.head :=
      congrArg (fun p : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket (GaussianRationalTable r) n => p.head) hc
    change child.toShared.prepend (tailAdd is hi Y child.head) =
      sourceChild.arithmetic.value.prepend
        (CompactTailShared.tailAdd Y sourceChild.arithmetic.value.head).value
    rw [hc,hh,tailAdd_source is hi]

/-- Sequential collection preserves the complete ordered output vector. -/
theorem finish_source {α : Type} {n : ℕ} (p : Packet α n) :
    finish p = (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish p.toShared).value := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec _).1]
  apply Vector.toList_inj.mp
  simp [finish,collect_toList,Packet.toShared,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket.toVector,
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket.toList]

/-- The budget-free driver refines the complete source output. -/
theorem driver_source {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    driver v A D = (CompactTailShared.listDriver v A D).arithmetic.value := by
  simp only [driver,CompactTailShared.listDriver,
    conjugates_source (List.finRange r) rfl,
    adjoints_source (List.finRange r) rfl (List.finRange k) rfl,
    outer_source (List.finRange r) rfl,finish_source,
    run_source (List.finRange r) rfl (List.finRange k) rfl]

/-- Unconditional numerical correctness, without positivity or a height supplier. -/
theorem driver_value {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    driver v A D = compactTailTables v A D := by
  rw [driver_source,CompactTailShared.listDriver_arithmetic_eq,
    CompactTailShared.indexedDriver_eq,CompactTailShared.driver_value]

end QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
