import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPreparedError
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The actual source count array as an arbitrary positive-height scan bank.
The emitted graph outputs exactly all encoded `(k+1)`-bit leaves. Its node
count is unchanged. Appending zero prefix bits below is a mathematical input
coordinate convention, not an emitted reset: a physical count loader must
write only the leaf area, and its paid adjoint must not erase the labels that
the subsequent tree stores in the prefix area. The one-slot height-zero
case is outside the capacity equation used here. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceBank
set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass
open scoped BigOperators Classical

variable {m B R J k p n κ : ℕ} {S : CouplingSource (Fin n)}

theorem capacity_eq (hcap : R+J=p+1) : 2^R*2^J=slots p := by
  change 2^R*2^J=2^(p+1)
  rw [← pow_add,hcap]

theorem height_positive (hcap : R+J=p+1) : 0<R+J := by omega

/-- Canonical seed-major/rank-major slot order, with no truncation at κ. -/
def leafIndex (hcap : R+J=p+1) : GrandDAGCounts.Position R J ≃ Fin (slots p) :=
  finProdFinEquiv.trans (finCongr (capacity_eq hcap))

theorem leafIndex_value (hcap : R+J=p+1) (q : GrandDAGCounts.Position R J) :
    (leafIndex hcap q).val=q.2.val+2^J*q.1.val := rfl

theorem output_width (hcap : R+J=p+1) :
    GrandDAGCounts.OutputWidth R J k=slots p*(k+1) := by
  unfold GrandDAGCounts.OutputWidth
  rw [← Nat.mul_assoc,capacity_eq hcap]

def leafArray (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) :
    GrandDAGBlock m (Fin (slots p*(k+1))) :=
  (GrandDAGCounts.array κ pre prob ratio k hB).select (Fin.cast (output_width hcap).symm)

theorem leafArray_nodes (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) :
    (leafArray κ pre prob ratio k hB hcap).nodes=(GrandDAGCounts.array κ pre prob ratio k hB).nodes := rfl

def flatIndex (c p : ℕ) (r : Fin (slots p)) (j : Fin c) : Fin (slots p*c) :=
  ⟨r.val*c+j.val,by
    have hr : r.val+1 ≤ slots p := by have hr := r.isLt; omega
    have hm := Nat.mul_le_mul_right c hr
    rw [Nat.add_mul,Nat.one_mul] at hm
    have hj := j.isLt
    omega⟩

theorem index_array (hcap : R+J=p+1) (q : GrandDAGCounts.Position R J) (j : Fin (k+1)) :
    Fin.cast (output_width hcap).symm (flatIndex (k+1) p (leafIndex hcap q) j)=GrandDAGCounts.index q j := by
  apply Fin.ext
  change (q.2.val+2^J*q.1.val)*(k+1)+j.val=
    (j.val+(k+1)*q.2.val)+(2^J*(k+1))*q.1.val
  ring

/-- Zero prefixes are part of the supplied input coordinates. This map is
not a physical initialization operation on arbitrary old prefix contents. -/
def bankOfArray (c p : ℕ) (x : Reg (slots p*c)) : Reg (bankWidth c p) :=
  Fin.addCases x (fun _ => false)

theorem bankOfArray_leaf (c p : ℕ) (x : Reg (slots p*c))
    (r : Fin (slots p)) (j : Fin c) :
    bankOfArray c p x (leafSlot c p r j)=x (flatIndex c p r j) := by
  have he : leafSlot c p r j=(flatIndex c p r j).castAdd p := Fin.ext rfl
  rw [he]
  exact Fin.addCases_left _

theorem bankOfArray_prefix (c p : ℕ) (x : Reg (slots p*c)) (i : Fin p) :
    bankOfArray c p x (prefixSlot c p i)=false := by
  have he : prefixSlot c p i=Fin.natAdd (slots p*c) i := Fin.ext rfl
  rw [he]
  exact Fin.addCases_right _

theorem leafMass_bankOfArray (c p : ℕ) (x : Reg (slots p*c)) (r : Fin (slots p)) :
    leafMass c p (bankOfArray c p x) r=
      booleanWordLSBValue c (fun j => x (flatIndex c p r j)) := by
  unfold leafMass
  congr 1
  funext j
  exact bankOfArray_leaf c p x r j

def sourceBank (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (x : Reg m) : Reg (bankWidth (k+1) p) :=
  bankOfArray (k+1) p ((leafArray κ pre prob ratio k hB hcap).value x)

theorem value_leaf_bit (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (x : Reg m)
    (q : GrandDAGCounts.Position R J) (j : Fin (k+1)) :
    sourceBank κ pre prob ratio k hB hcap x (leafSlot (k+1) p (leafIndex hcap q) j)=
      (GrandDAGCounts.array κ pre prob ratio k hB).value x (GrandDAGCounts.index q j) := by
  rw [sourceBank,bankOfArray_leaf]
  change (GrandDAGCounts.array κ pre prob ratio k hB).value x
    (Fin.cast (output_width hcap).symm (flatIndex (k+1) p (leafIndex hcap q) j))=_
  rw [index_array]

theorem sourceBank_prefix (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (x : Reg m) (i : Fin p) :
    sourceBank κ pre prob ratio k hB hcap x (prefixSlot (k+1) p i)=false :=
  bankOfArray_prefix _ _ _ _

section Source
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
include hflag hraw

/-- Every bit, including the count's full-scale high bit, comes from the same
actual count graph and the original decoded classical source primitives. -/
theorem value_bank_bits (a : Fin n) (q : GrandDAGCounts.Position R J) :
    (fun j => sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
      (leafSlot (k+1) p (leafIndex hcap q) j))=
      booleanWordEncode (k+1) (GrandDAGCounts.sourceCount κ prob ratio k G P a q) := by
  funext j
  rw [value_leaf_bit]
  exact congrFun (GrandDAGCounts.value_array_bits κ pre prob ratio k hB G P hflag hraw a q) j

theorem value_bank_count (a : Fin n) (q : GrandDAGCounts.Position R J) :
    leafMass (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)) (leafIndex hcap q)=
      GrandDAGCounts.sourceCount κ prob ratio k G P a q := by
  have hv := GrandDAGCounts.value_array_count G P pre prob ratio hflag hraw k hB a q
  change booleanWordLSBValue (k+1) _=GrandDAGCounts.sourceCount κ prob ratio k G P a q at hv
  unfold leafMass
  rw [← hv]
  congr 1
  funext j
  exact value_leaf_bit κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val) q j

omit hflag hraw in
private theorem sum_padded (N κ s : ℕ) (hκ : κ ≤ N) (f : Fin κ × Fin s → ℕ) :
    (∑ q : Fin N × Fin s, if hr : q.1.val<κ then f (⟨q.1.val,hr⟩,q.2) else 0)=
      ∑ q : Fin κ × Fin s, f q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_add]
  have hpad (r : Fin d) : ¬κ+r.val<κ := by omega
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp [hpad]

/-- Seed padding is removed only from the mathematical sum, using capacity.
Every padded slot was retained by the actual count graph and scan bank. -/
theorem total_bank_count (hκ : κ ≤ 2^R) (a : Fin n) :
    leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=
      ∑ i : Fin κ × Fin (2^J),
        GrandNumericalFields.slotCount G P (GrandDAGCounts.fields n κ prob ratio) (2^k) a i := by
  rw [leafTotal,← (leafIndex hcap).sum_comp]
  simp_rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a]
  exact sum_padded _ _ _ hκ _

end Source

/-- Lookup-independent seed-padding sum. This transports only the mathematical
sum; every padded encoded slot remains in the actual emitted source array. -/
theorem sum_padded_lookup (N κ s : ℕ) (hκ : κ ≤ N) (f : Fin κ × Fin s → ℕ) :
    (∑ q : Fin N × Fin s, if hr : q.1.val < κ then f (⟨q.1.val,hr⟩,q.2) else 0)=
      ∑ q : Fin κ × Fin s, f q := sum_padded N κ s hκ f

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceBank
