import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBank
import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandPrecision
set_option backward.isDefEq.respectTransparency false
/-! Ordinary primitive accuracy for the actual arbitrary-height source bank.
The same generated `(k+1)`-bit counts supply positivity and normalized leaf
coefficients. Padded seeds remain in the executed bank; only their proved
zero terms are removed from the mathematical total. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourcePrecision

set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass RegisteredScanSourceBank
open scoped BigOperators Classical

variable {m B R J k p n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (hκ : κ ≤ 2^R) (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
variable (hp : ∀ r, 0 < ((GrandDAGCounts.fields n κ prob ratio).probability r).2)
variable (hd : ∀ x a, 0 < ((GrandDAGCounts.fields n κ prob ratio).ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r, |(GrandDAGCounts.fields n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a, |(GrandDAGCounts.fields n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
include hflag hraw hκ hp hd hC0 hep her hC hpe hre hsmall

/-- Original primitive promises force a positive total in the same computed
scan bank; positivity of its output is not an input certificate. -/
theorem total_positive_of_primitive (a : Fin n) :
    0 < leafTotal (k+1) p
      (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)) := by
  let D := GrandDAGCounts.fields n κ prob ratio
  have hc := grand_normalized_counts G π P D hp hd (2^k) (by positivity) (C*ep+er+ep*er)
    (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre) hsmall a
  have hz : 0 < ∑ i : Fin κ × Fin (2^J),
      (GrandNumericalFields.slotCount G P D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ) := hc.1
  by_contra hn
  have hzero : leafTotal (k+1) p
      (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=0 :=
    Nat.eq_zero_of_not_pos hn
  have hsum : (∑ i : Fin κ × Fin (2^J), GrandNumericalFields.slotCount G P D (2^k) a i)=0 :=
    (total_bank_count G P pre prob ratio hflag hraw k hB hcap hκ a).symm.trans hzero
  have hreal : (∑ i : Fin κ × Fin (2^J),
      (GrandNumericalFields.slotCount G P D (2^k) a i : ℝ))=0 := by
    exact_mod_cast hsum
  rw [← Finset.sum_div,hreal,zero_div] at hz
  exact (lt_irrefl 0) hz

/-- The normalized actual leaf counts approximate the original source slot
weights with the primitive ratio magnitude and both precisions retained.
Original zero-probability seeds are included in this sum. -/
theorem source_coefficient_error (a : Fin n) :
    let x := sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
    (∑ i : Fin κ × Fin (2^J),
      (Real.sqrt ((leafMass (k+1) p x (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/
          leafTotal (k+1) p x)-Real.sqrt (originalSlotWeight G π P a i))^2) ≤
      2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) := by
  dsimp only
  let D := GrandDAGCounts.fields n κ prob ratio
  have hc := grand_normalized_counts G π P D hp hd (2^k) (by positivity) (C*ep+er+ep*er)
    (slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre) hsmall a
  have ht := total_positive_of_primitive G π P pre prob ratio hflag hraw hκ k hB hcap hp hd
    C ep er hC0 hep her hC hpe hre hsmall a
  have hscale : ((2^k : ℕ) : ℝ)≠0 := by positivity
  have hT : (leafTotal (k+1) p
      (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)) : ℝ)≠0 := by
    exact_mod_cast (Nat.ne_zero_of_lt ht)
  have hratio (i : Fin κ × Fin (2^J)) :
      (leafMass (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))
        (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/
        leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=
      ((GrandNumericalFields.slotCount G P D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ))/
        (∑ j : Fin κ × Fin (2^J),
          (GrandNumericalFields.slotCount G P D (2^k) a j : ℝ)/((2^k : ℕ) : ℝ)) := by
    rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a]
    simp only [GrandDAGCounts.sourceCount,Fin.val_castLE,dif_pos i.1.isLt]
    rw [← Finset.sum_div,← Nat.cast_sum]
    change _=(_/((2^k : ℕ) : ℝ))/
      ((∑ j, GrandNumericalFields.slotCount G P (GrandDAGCounts.fields n κ prob ratio) (2^k) a j : ℕ)/
        ((2^k : ℕ) : ℝ))
    rw [← total_bank_count G P pre prob ratio hflag hraw k hB hcap hκ a]
    field_simp
    rfl
  simp_rw [hratio]
  exact hc.2.2.2

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourcePrecision
