module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonCap
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Common-cap families of actual paid square tables -/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonCap

open GaussianLedgerAssembly (Producer Result)

def family {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (f : Fin k → Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj (fun j =>
      GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed)))) :
    Result C.size (Vector (GaussianRationalTable r) k) :=
  let matrices := fun j => GaussianLedgerAssembly.toProducer
    (table C is hi (f j) (component_caps C js hj
      (fun j => GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed)) h j))
  tabulate C js hj matrices (by
    simpa only [matrices,GaussianLedgerAssembly.toProducer,table_observed] using h)

theorem family_observed {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (f : Fin k → Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj (fun j =>
      GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed)))) :
    (family C is hi js hj f h).observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj
      (fun j => GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed)) := by
  simp only [family,tabulate_observed,GaussianLedgerAssembly.toProducer,table_observed]

theorem family_bound {k r : ℕ} (C P : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (f : Fin k → Fin r → Fin r → Producer GaussianRational)
    (h : Caps C (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj (fun j =>
      GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed))))
    (hp : ∀ j i l, (f j i l).cells ≤ (f j i l).work ∧ (f j i l).work ≤ P) :
    (family C is hi js hj f h).cells ≤ (family C is hi js hj f h).work ∧
    (family C is hi js hj f h).work ≤ k*r^2*P+80*k*(r*(r+1)+1)*(C.size+1)^2 := by
  let hc := fun j => component_caps C js hj
    (fun j => GaussianTraversal.tableUsing is hi (fun i l => (f j i l).observed)) h j
  have hm := fun j => table_bound C P is hi (f j) (hc j) (hp j)
  have ho := tabulate_bound C (r^2*P+80*r*(r+1)*(C.size+1)^2) js hj
    (fun j => GaussianLedgerAssembly.toProducer (table C is hi (f j) (hc j)))
    (by simpa only [GaussianLedgerAssembly.toProducer,table_observed] using h) hm
  refine ⟨ho.1,ho.2.trans_eq ?_⟩
  ring

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerCommonCap
