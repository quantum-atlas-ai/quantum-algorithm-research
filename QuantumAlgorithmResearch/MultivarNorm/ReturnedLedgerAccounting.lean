module

public import QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # One selected source bound indexed by the actual table-fold count

Initialization keeps its real local widths. Monotonicity bounds them by the
root scalar cap; no word is changed. The logical ledger-add observation is
exactly twice foldNodes, since every saved entry has work and cells folds.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerAccounting


/-- Saved entries summed over all initialization, step and returning tables. -/
def foldNodes (k r D : ℕ) : ℕ :=
  (2*D+1)*k+(1+(2*D+1)*(k+1)*(r+1))*r

def initialNodes (k r : ℕ) : ℕ := r+k+(k+1)*r*(r+1)

private theorem initial_caps (k r D B : ℕ) :
    let L := GaussianLedgerInitialization.scalarCap B
    let C := ReturnedLedgerDriver.inputCap k r D B
    r*L ≤ C ∧ r^2*L ≤ C ∧ k*(r^2*L) ≤ C := by
  let w := compactTailRunTraceExponent k r D*B.size+1
  have he : 1 ≤ compactTailRunTraceExponent k r D := by
    have hp : 0 < compactTailRunTraceExponent k r D := by
      unfold compactTailRunTraceExponent compactTailStepTraceExponent
      positivity
    omega
  have hb : B.size ≤ w := by dsimp only [w]; nlinarith
  have hg : GaussianLedgerInitialization.scalarCap B ≤ GaussianStructural.workCap w :=
    Nat.mul_le_mul_left 100000000000 (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 4)
  have ht : (r+k*r^2+r^2)*GaussianLedgerInitialization.scalarCap B ≤
      ReturnedLedgerDriver.inputCap k r D B := by
    calc
      _ ≤ (r+k*r^2+r^2)*GaussianStructural.workCap w := Nat.mul_le_mul_left _ hg
      _ ≤ (r+k*r^2+r^2)*GaussianStructural.workCap w+
          D*(CompactTailShared.stepWorkCap k r w+r^2*GaussianStructural.workCap w) :=
        Nat.le_add_right _ _
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (show r ≤ r+k*r^2+r^2 by omega)).trans ht
  · exact (Nat.mul_le_mul_right _ (show r^2 ≤ r+k*r^2+r^2 by omega)).trans ht
  · calc
      k*(r^2*GaussianLedgerInitialization.scalarCap B) =
          (k*r^2)*GaussianLedgerInitialization.scalarCap B := by ring
      _ ≤ (r+k*r^2+r^2)*GaussianLedgerInitialization.scalarCap B :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := ht

/-- A comparison of real widths, not an implementation that resizes words. -/
theorem initialization_bound (k r D B : ℕ) :
    GaussianLedgerInitialization.workCap k r B ≤
      80*initialNodes k r*((ReturnedLedgerDriver.inputCap k r D B).size+1)^2 := by
  have h := initial_caps k r D B
  have v := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size h.1) 1) 2
  have t := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size h.2.1) 1) 2
  have a := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size h.2.2) 1) 2
  let q := ((ReturnedLedgerDriver.inputCap k r D B).size+1)^2
  have hv : GaussianLedgerInitialization.vectorFee r B ≤ 80*r*q :=
    Nat.mul_le_mul_left (80*r) v
  have ht : GaussianLedgerInitialization.tableFee r B ≤ 80*r*(r+1)*q :=
    Nat.mul_le_mul_left (80*r*(r+1)) t
  have ha : 80*k*((k*(r^2*GaussianLedgerInitialization.scalarCap B)).size+1)^2 ≤ 80*k*q :=
    Nat.mul_le_mul_left (80*k) a
  calc
    _ ≤ 80*r*q+(k*(80*r*(r+1)*q)+80*k*q)+80*r*(r+1)*q :=
      Nat.add_le_add (Nat.add_le_add hv (Nat.add_le_add (Nat.mul_le_mul_left k ht) ha)) ht
    _ = _ := by unfold initialNodes; ring

theorem factor_identity (k r D : ℕ) :
    80*initialNodes k r+
      (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r)*D =
      80*foldNodes k r D := by
  unfold initialNodes foldNodes GaussianLedgerStepTables.tableFactor GaussianLedgerHead.tableFactor
  ring

theorem indexed_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := ReturnedLedgerDriver.inputCap k r D B
    let out := ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    out.observed.value.observed.counts .ledgerAdd = 2*foldNodes k r D ∧
    out.cells ≤ out.work ∧ out.work ≤ (80*foldNodes k r D+280*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (80*foldNodes k r D+120*D+80)*(C.size+1)^2 := by
  have h := ReturnedLedgerDriver.indexedListDriver_spec k r D v A B hB hv hA
  rcases h with ⟨_,_,_,_,_,_,_,hc,hw,he⟩
  have hi := initialization_bound k r D B
  dsimp only
  refine ⟨?_,hc,?_,?_⟩
  · rw [ReturnedLedgerDriver.indexedListDriver_value_eq,
      CompactTailFixedLedger.indexedListDriver_value_eq,
      CompactTailObserved.indexedListDriver_observed_eq,CompactTailObserved.listDriver_counts]
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost,foldNodes]
    ring
  · calc
      _ ≤ GaussianLedgerInitialization.workCap k r B+
          ((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*D+200)*
          ((ReturnedLedgerDriver.inputCap k r D B).size+1)^2 := hw
      _ ≤ 80*initialNodes k r*((ReturnedLedgerDriver.inputCap k r D B).size+1)^2+
          ((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*D+200)*
          ((ReturnedLedgerDriver.inputCap k r D B).size+1)^2 := Nat.add_le_add_right hi _
      _ = _ := by rw [← factor_identity k r D]; ring
  · calc
      _ ≤ GaussianLedgerInitialization.workCap k r B+
          ((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*D+80)*
          ((ReturnedLedgerDriver.inputCap k r D B).size+1)^2 := he
      _ ≤ 80*initialNodes k r*((ReturnedLedgerDriver.inputCap k r D B).size+1)^2+
          ((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*D+80)*
          ((ReturnedLedgerDriver.inputCap k r D B).size+1)^2 := Nat.add_le_add_right hi _
      _ = _ := by rw [← factor_identity k r D]; ring

end QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerAccounting
