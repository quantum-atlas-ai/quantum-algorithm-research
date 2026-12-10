import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountOutput
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourcePrecision
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Original-source consumers of the actual arbitrary-height count/scan word.
Primitive accuracy derives positive count mass, and the same ideal output
column has the explicitly normalized original encoded-slot counts. The old
source register and every seed/rank label are retained; this is not yet the
original weighted-channel cleanup, observation or iteration theorem. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourcePreparation
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanSourceBank RegisteredScanCountFrame
open RegisteredScanCountWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

variable {m B R J k p n κ : ℕ} {S : CouplingSource (Fin n)}

/-- The loader's literal zero-prefix coordinates are exactly the bank whose
leaves were proved to be the actual original-source counts. -/
theorem bank0_leafArray (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (s : Reg m) :
    bank0 (leafArray κ pre prob ratio k hB hcap) s=sourceBank κ pre prob ratio k hB hcap s :=
  RegisteredScanCountOutput.bank_zero_eq_bankOfArray (k+1) p _

section Primitive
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

/-- Every encoded seed/rank slot remains in the same normalized ideal
preparation sum. Original zero-probability seeds are not deleted on the basis
of their original probability; any padded seed has its proved count zero.
Positive total is derived from the ordinary source and primitive promises. -/
theorem normalized_source_column (b : ℕ) (hb : 0 < b) (a : Fin n) :
    let g := leafArray κ pre prob ratio k hB hcap
    let s := GrandDAGScan.bits m a.val
    let x := sourceBank κ pre prob ratio k hB hcap s
    0 < leafTotal (k+1) p x ∧
      idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
        ∑ q : GrandDAGCounts.Position R J,
          (Real.sqrt ((GrandDAGCounts.sourceCount κ prob ratio k G P a q : ℝ)/
            leafTotal (k+1) p x) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false)
              (fun i => slotBit p (leafIndex hcap q) i.val) (fun _ => false) (fun _ => false)
              (slotBit p (leafIndex hcap q) p)) := by
  dsimp only
  have ht := RegisteredScanSourcePrecision.total_positive_of_primitive G π P pre prob ratio
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall a
  refine ⟨ht,?_⟩
  rw [RegisteredScanCountOutput.idealOutput_ket,bank0_leafArray,if_neg (Nat.ne_of_gt ht)]
  rw [← (leafIndex hcap).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  rw [value_bank_count G P pre prob ratio hflag hraw k hB hcap a q]

end Primitive

/-- The same generated leaf graph and paid count/scan/adjoint program have
the original finite input encoding, including arbitrary reference coherence.
No primitive-accuracy promises are needed for this finite-count target bound. -/
theorem encoded_reference_error {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1) (n b : ℕ)
    (hN : n ≤ 2^m) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let g := leafArray κ pre prob ratio k hB hcap
    ‖((finiteCodeWordMatrix (width g b hb) (word g b hb)*
        (inputColumns g b hb*CountTree.stateColumns m n)-
      idealOutput g b hb*CountTree.stateColumns m n) ⊗ₖ (1 : Matrix Ref Ref ℂ))‖ ≤
        12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  dsimp only
  exact RegisteredScanCountWord.encoded_reference_error
    (leafArray κ pre prob ratio k hB hcap) n b hN hb hb2

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourcePreparation
