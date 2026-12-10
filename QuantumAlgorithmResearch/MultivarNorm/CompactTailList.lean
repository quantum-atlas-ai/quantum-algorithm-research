module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedIndices

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # The tail driver with a shared List spine and one counted conversion

The old Vector driver occurs only in compatibility theorems. The executable
path saves one recursive child, prepends one List node and calls finish once.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailShared


structure SpineRun (α : Type) (n : ℕ) where
  arithmetic : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket α n)
  packets : ℕ
  cons : ℕ

def SpineRun.toVectorRun {α : Type} {n : ℕ} (q : SpineRun α n) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Vector α (n+1)) :=
  ⟨q.arithmetic.value.toVector,q.arithmetic.work,q.arithmetic.cells⟩

def runList {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (states : List (Fin r)) (letters : List (Fin k)) :
    (n : ℕ) → GaussianRationalTable r → SpineRun (GaussianRationalTable r) n
  | 0, _ => ⟨⟨⟨gaussianRationalTable 0,[],rfl⟩,0,0⟩,1,0⟩
  | n+1, Y =>
    let next := stepWithIndices A adj states letters Y
    let child := runList A adj states letters n next.value
    let head := tailAdd Y child.arithmetic.value.head
    ⟨⟨child.arithmetic.value.prepend head.value,
      next.work+child.arithmetic.work+head.work,
      next.cells+child.arithmetic.cells+head.cells⟩,
      child.packets+1,child.cons+1⟩

theorem runList_toVectorRun {k r : ℕ}
    (A adj : Vector (GaussianRationalTable r) k)
    (states : List (Fin r)) (letters : List (Fin k))
    (n : ℕ) (Y : GaussianRationalTable r) :
    (runList A adj states letters n Y).toVectorRun =
      runWithIndices A adj states letters n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    have hv := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.value
      (ih (stepWithIndices A adj states letters Y).value)
    have hw := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.work
      (ih (stepWithIndices A adj states letters Y).value)
    have hc := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.cells
      (ih (stepWithIndices A adj states letters Y).value)
    dsimp only [SpineRun.toVectorRun] at hv hw hc
    have hh := congrArg (fun v : Vector (GaussianRationalTable r) (n+1) => v[0]) hv
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket.toVector_head] at hh
    simp only [runList,SpineRun.toVectorRun,runWithIndices,
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket.toVector_prepend,hv,hw,hc,hh]

theorem runList_counts {k r : ℕ}
    (A adj : Vector (GaussianRationalTable r) k)
    (states : List (Fin r)) (letters : List (Fin k))
    (n : ℕ) (Y : GaussianRationalTable r) :
    (runList A adj states letters n Y).packets = n+1 ∧
    (runList A adj states letters n Y).cons = n := by
  induction n generalizing Y with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases ih (stepWithIndices A adj states letters Y).value with ⟨hp,hl⟩
    simp [runList,hp,hl]

/-- Selected output-assembly observations, not complete allocation or work. -/
structure AssemblyCounts where
  packets : ℕ
  cons : ℕ
  checks : ℕ
  pushes : ℕ
  reserves : ℕ
  slots : ℕ
  deriving DecidableEq, Repr

def AssemblyCounts.events (c : AssemblyCounts) : ℕ :=
  c.packets+c.cons+c.checks+c.pushes+c.reserves

def AssemblyCounts.charge (c : AssemblyCounts)
    (packet cons check push reserve : ℕ) : ℕ :=
  c.packets*packet+c.cons*cons+c.checks*check+c.pushes*push+c.reserves*reserve

structure AssembledRun (α : Type) where
  arithmetic : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α
  assembly : AssemblyCounts

def listDriver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    AssembledRun (Vector (GaussianRationalTable r) (D+1)) :=
  let states := List.finRange r
  let letters := List.finRange k
  let cv := conjugates v
  let adj := adjoints A
  let initial := outer v cv.value
  let tails := runList A adj.value states letters D initial.value
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.arithmetic.value
  ⟨⟨out.value,cv.work+adj.work+initial.work+tails.arithmetic.work,
    cv.cells+adj.cells+initial.cells+tails.arithmetic.cells⟩,
    ⟨tails.packets,tails.cons+1,out.calls,out.pushes,1,D+1⟩⟩

/-- Complete arithmetic record preservation is unconditional. -/
theorem listDriver_arithmetic_eq {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).arithmetic = indexedDriver v A D := by
  have h := runList_toVectorRun A (adjoints A).value
    (List.finRange r) (List.finRange k) D (outer v (conjugates v).value).value
  have hv := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.value h
  have hw := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.work h
  have hc := congrArg Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run.cells h
  dsimp only [SpineRun.toVectorRun] at hv hw hc
  simp only [listDriver,indexedDriver,(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec _).1,hv,hw,hc]

theorem listDriver_counts {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ := by
  have h := runList_counts A (adjoints A).value
    (List.finRange r) (List.finRange k) D (outer v (conjugates v).value).value
  simp only [listDriver,h.1,h.2,(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec _).2.1,(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec _).2.2]

theorem listDriver_events {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).assembly.events = 4*D+6 := by
  rw [listDriver_counts]
  simp only [AssemblyCounts.events]
  omega

theorem listDriver_charge {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (packet cons check push reserve : ℕ) :
    (listDriver v A D).assembly.charge packet cons check push reserve =
      (D+1)*(packet+cons+push)+(D+2)*check+reserve := by
  rw [listDriver_counts]
  simp only [AssemblyCounts.charge]
  ring

theorem listDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (listDriver v A D).arithmetic.value = compactTailTables v A D ∧
    (listDriver v A D).arithmetic.cells ≤ (listDriver v A D).arithmetic.work ∧
    (listDriver v A D).arithmetic.work ≤
      workCap k r D (compactTailRunTraceExponent k r D*B.size+1) ∧
    (listDriver v A D).assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ := by
  have h := indexedDriver_spec k r D v A B hB hv hA
  rw [listDriver_arithmetic_eq]
  exact ⟨h.1,h.2.1,h.2.2,listDriver_counts v A D⟩

end QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
