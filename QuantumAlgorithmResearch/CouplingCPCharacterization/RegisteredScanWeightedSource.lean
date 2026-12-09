import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourcePreparation
import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandSlots
import QuantumAlgorithmResearch.CouplingCPCharacterization.LookupGrandWeights
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The existing source count/scan word consumes weighted-complete partial
preimage lists. Soundness and uniqueness cover every seed; only positive
seeds require exhaustive coverage. Original zero seeds are neither removed
from the AST nor assumed numerically zero. This does not supply efficient
primitive programs or the original channel's cleanup/observation endpoint. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanWeightedSource
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanSourceBank
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

variable {m B R J k p n κ : ℕ} {S : CouplingSource (Fin n)}

def encodedCount (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (a : Fin n) (q : GrandDAGCounts.Position R J) : ℕ :=
  if hr : q.1.val < κ then
    LookupGrandWeights.slotCount lookup (GrandDAGCounts.fields n κ prob ratio) (2^k) a (⟨q.1.val,hr⟩,q.2)
  else 0

section Values
variable (G : GrandRepresentation S κ) (P : WeightedGrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
include hflag hraw

/-- Literal values of the same generated leaf array; completeness is not
used to identify the finite arithmetic or its zero-seed behavior. -/
theorem value_bank_count (a : Fin n) (q : GrandDAGCounts.Position R J) :
    leafMass (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))
      (leafIndex hcap q)=encodedCount P.lookup prob ratio k a q := by
  have hv : booleanWordLSBValue (k+1)
      (fun i => (GrandDAGCounts.array κ pre prob ratio k hB).value (GrandDAGScan.bits m a.val)
        (GrandDAGCounts.index q i))=encodedCount P.lookup prob ratio k a q := by
    simp only [GrandDAGCounts.value_array]
    exact GrandDAGCounts.value_slot_lookup P.lookup pre prob ratio hflag hraw k hB a q.1 q.2
  unfold leafMass
  rw [← hv]
  congr 1
  funext i
  exact value_leaf_bit κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val) q i

theorem total_bank_count (hκ : κ ≤ 2^R) (a : Fin n) :
    leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=
      ∑ i : Fin κ × Fin (2^J),
        LookupGrandWeights.slotCount P.lookup (GrandDAGCounts.fields n κ prob ratio) (2^k) a i := by
  rw [leafTotal,← (leafIndex hcap).sum_comp]
  simp_rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a]
  exact sum_padded_lookup _ _ _ hκ _
end Values

section Primitive
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2^J))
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

theorem total_positive_of_primitive (a : Fin n) :
    0 < leafTotal (k+1) p (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)) := by
  let D := GrandDAGCounts.fields n κ prob ratio
  have hc := LookupGrandWeights.normalized_counts_endpoint G π P D hp hd (2^k) (by positivity)
    (C*ep+er+ep*er)
    (LookupGrandWeights.slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre)
    hsmall a
  have hz : 0 < ∑ i : Fin κ × Fin (2^J),
      (LookupGrandWeights.slotCount P.lookup D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ) := hc.1
  by_contra hn
  have hzero : leafTotal (k+1) p
      (sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=0 :=
    Nat.eq_zero_of_not_pos hn
  have hsum : (∑ i : Fin κ × Fin (2^J), LookupGrandWeights.slotCount P.lookup D (2^k) a i)=0 :=
    (total_bank_count G P pre prob ratio hflag hraw k hB hcap hκ a).symm.trans hzero
  have hreal : (∑ i : Fin κ × Fin (2^J),
      (LookupGrandWeights.slotCount P.lookup D (2^k) a i : ℝ))=0 := by exact_mod_cast hsum
  rw [← Finset.sum_div,hreal,zero_div] at hz
  exact (lt_irrefl 0) hz

theorem source_coefficient_error (a : Fin n) :
    let x := sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
    (∑ i : Fin κ × Fin (2^J),
      (Real.sqrt ((leafMass (k+1) p x (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/
          leafTotal (k+1) p x)-Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i))^2) ≤
      2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) := by
  dsimp only
  let D := GrandDAGCounts.fields n κ prob ratio
  have hc := LookupGrandWeights.normalized_counts_endpoint G π P D hp hd (2^k) (by positivity)
    (C*ep+er+ep*er)
    (LookupGrandWeights.slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her hC hpe hre)
    hsmall a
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
      ((LookupGrandWeights.slotCount P.lookup D (2^k) a i : ℝ)/((2^k : ℕ) : ℝ))/
        (∑ j : Fin κ × Fin (2^J),
          (LookupGrandWeights.slotCount P.lookup D (2^k) a j : ℝ)/((2^k : ℕ) : ℝ)) := by
    rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a]
    simp only [encodedCount,Fin.val_castLE,dif_pos i.1.isLt]
    rw [← Finset.sum_div,← Nat.cast_sum]
    change _=(_/((2^k : ℕ) : ℝ))/
      ((∑ j, LookupGrandWeights.slotCount P.lookup (GrandDAGCounts.fields n κ prob ratio) (2^k) a j : ℕ)/
        ((2^k : ℕ) : ℝ))
    rw [← total_bank_count G P pre prob ratio hflag hraw k hB hcap hκ a]
    field_simp
    rfl
  simp_rw [hratio]
  exact hc.2.2.2

/-- The ideal output of the unchanged paid word retains every encoded slot,
including sound partial zero-seed entries with positive approximate counts. -/
theorem normalized_source_column (b : ℕ) (hb : 0 < b) (a : Fin n) :
    let g := leafArray κ pre prob ratio k hB hcap
    let s := GrandDAGScan.bits m a.val
    let x := sourceBank κ pre prob ratio k hB hcap s
    0 < leafTotal (k+1) p x ∧
      RegisteredScanCountWord.idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
        ∑ q : GrandDAGCounts.Position R J,
          (Real.sqrt ((encodedCount P.lookup prob ratio k a q : ℝ)/leafTotal (k+1) p x) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false)
              (fun i => slotBit p (leafIndex hcap q) i.val) (fun _ => false) (fun _ => false)
              (slotBit p (leafIndex hcap q) p)) := by
  dsimp only
  have ht := total_positive_of_primitive G π P pre prob ratio hflag hraw hκ k hB hcap hp hd
    C ep er hC0 hep her hC hpe hre hsmall a
  refine ⟨ht,?_⟩
  rw [RegisteredScanCountOutput.idealOutput_ket,RegisteredScanSourcePreparation.bank0_leafArray,
    if_neg (Nat.ne_of_gt ht)]
  rw [← (leafIndex hcap).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a q]
end Primitive

/-- The original input encoding and arbitrary finite reference use the same
actual count/scan/adjoint word. This endpoint needs no completeness premise. -/
theorem encoded_reference_error {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (κ : ℕ) (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B))) (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (n b : ℕ) (hN : n ≤ 2^m) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let g := leafArray κ pre prob ratio k hB hcap
    ‖((finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb) (RegisteredScanCountWord.word g b hb)*
        (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns m n)-
      RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n) ⊗ₖ (1 : Matrix Ref Ref ℂ))‖ ≤
        12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) :=
  RegisteredScanSourcePreparation.encoded_reference_error κ pre prob ratio k hB hcap n b hN hb hb2

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanWeightedSource
