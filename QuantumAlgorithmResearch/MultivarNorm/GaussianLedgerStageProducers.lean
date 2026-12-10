module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonFamily
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Checked producers for whole saved-fold stages
Each result couples the actual producer to its old observation and fee bound.
The proofs do not introduce a second executable producer.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStageProducers
set_option backward.isDefEq.respectTransparency false

open GaussianLedgerAssembly (Producer leaf toProducer)

def family {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (f : Fin k → Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational)
    (h : GaussianLedgerCommonCap.Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj
      (fun j => GaussianTraversal.tableUsing is hi (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f j i l))))) :
    {out : Producer (Vector (GaussianRationalTable r) k) //
      out.observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj
        (fun j => GaussianTraversal.tableUsing is hi (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f j i l))) ∧
      out.cells ≤ out.work ∧ out.work ≤ 80*k*(r*(r+1)+1)*(C.size+1)^2} :=
  let out := GaussianLedgerCommonCap.family C is hi js hj (fun j i l => leaf (f j i l)) h
  have ho := GaussianLedgerCommonCap.family_observed C is hi js hj
    (fun j i l => leaf (f j i l)) h
  have hb := GaussianLedgerCommonCap.family_bound C 0 is hi js hj
    (fun j i l => leaf (f j i l)) h (fun _ _ _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
  ⟨toProducer out,ho,hb.1,by simpa only [out,toProducer,FixedLedgerCodecDriver.Result.work,
    FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.work,Nat.mul_zero,Nat.zero_add] using hb.2⟩

def table {r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational)
    (h : GaussianLedgerCommonCap.Caps C (GaussianTraversal.tableUsing is hi
      (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f i l)))) :
    {out : Producer (GaussianRationalTable r) //
      out.observed = GaussianTraversal.tableUsing is hi
        (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift (f i l)) ∧
      out.cells ≤ out.work ∧ out.work ≤ 80*r*(r+1)*(C.size+1)^2} :=
  let out := GaussianLedgerCommonCap.table C is hi (fun i l => leaf (f i l)) h
  have ho := GaussianLedgerCommonCap.table_observed C is hi (fun i l => leaf (f i l)) h
  have hb := GaussianLedgerCommonCap.table_bound C 0 is hi (fun i l => leaf (f i l)) h
    (fun _ _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
  ⟨toProducer out,ho,hb.1,by simpa only [out,toProducer,FixedLedgerCodecDriver.Result.work,
    FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.work,Nat.mul_zero,Nat.zero_add] using hb.2⟩

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStageProducers
