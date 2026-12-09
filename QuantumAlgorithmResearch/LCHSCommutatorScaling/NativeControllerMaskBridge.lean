import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMask
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual bit-list mask is exactly the existing paid source initialization
on every operator. This transports the already proved local gate semantics;
it does not insert a free basis-state preparation or discard reset histories. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Mask
open Matrix Turing

open scoped Classical BigOperators

theorem ops_ofFn (n : ℕ) (x : Reg n) (j : ℕ) :
    ops j (List.ofFn x)=
      (List.ofFn (fun i : Fin n => if x i then [NativeWord.Opcode.x (j+i.val)] else [])).flatten := by
  induction n generalizing j with
  | zero => simp [ops]
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,ops,Fin.val_zero,Nat.add_zero]
    rw [ih]
    congr 1
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    have he : j+1+i.val=j+i.succ.val := by simp only [Fin.val_succ]; omega
    rw [he]

theorem ops_basis (n : ℕ) (i₀ : Reg n) :
    ops 2 (NativeWord.basisBits i₀)=NativeWord.sourceFlips i₀ := by
  rw [NativeWord.basisBits,ops_ofFn]
  simp only [NativeWord.sourceFlips,List.flatMap_def,List.map_ofFn,Function.comp_def]

/-- reflectionProgramMatrix is itself chronological: its head is applied first.
Thus no extra reversal or commuting-gate assumption is needed here. -/
theorem cpFold_reflection (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (gs : List (ReflectionGate ((2+n)+((2+n)-1)))) :
    NativeInitialized.cpFold n B (gs.map (fun g => .gate (reflectionGateMatrix g)))=
      conjBranch (relabelGate (localPhysicalFinCode n) (reflectionProgramMatrix gs)) := by
  induction gs with
  | nil =>
    rw [List.map_nil,NativeInitialized.cpFold,reflectionProgramMatrix,
      Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
    ext X i j
    simp
  | cons g gs ih =>
    rw [List.map_cons,NativeInitialized.cpFold,ih,NativeInitialized.stepMap]
    change (conjBranch (relabelGate (localPhysicalFinCode n) (reflectionProgramMatrix gs))).comp
      (conjBranch (relabelGate (localPhysicalFinCode n) (reflectionGateMatrix g)))=_
    rw [conjBranch_comp,←Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,reflectionProgramMatrix]

theorem basis_cpFold (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (i₀ : Reg n) :
    NativeInitialized.cpFold n B
      ((ops 2 (NativeWord.basisBits i₀)).map (NativeWord.denoteOpcode n))=
      conjBranch (NativeInitialized.sourceMask n i₀) := by
  rw [ops_basis]
  change NativeInitialized.cpFold n B (NativeWord.denote n (NativeWord.sourceFlips i₀))=_
  rw [NativeWord.sourceFlips_denote,cpFold_reflection]
  rfl

theorem basis_quantum (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (i₀ : Reg n) (X : Operator (HybridController.Dimension n)) :
    quantum n 2 X (NativeWord.basisBits i₀)=
      conjBranch (NativeInitialized.sourceMask n i₀) X := by
  rw [quantum_eq_cpFold n B,basis_cpFold]

theorem ops_length (j : ℕ) (bits : Bits) : (ops j bits).length=ones bits := by
  induction bits generalizing j with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp [ops,ones,ih,Nat.add_comm]

theorem basis_gates_le (n : ℕ) (i₀ : Reg n) : ones (NativeWord.basisBits i₀) ≤ n := by
  rw [←ops_length 2,ops_basis]
  exact NativeWord.sourceFlips_length_le i₀

theorem total_budget_cubic (n : ℕ) : totalBudget n ≤ 4096*(n+1)^3 := by
  dsimp only [totalBudget,setupBudget,budget]
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]

theorem finalStore_sampling_fresh (S : Store) (address : ℕ) (hs : SamplingFresh S) :
    SamplingFresh (finalStore S address) := by
  constructor
  · simpa [finalStore] using hs.sample
  · simpa [finalStore] using hs.active
  · simpa [finalStore] using hs.rounds
  · simpa [finalStore] using hs.roundsReverse
  · simpa [finalStore] using hs.trim
  · simpa [finalStore] using hs.copyRestore

/-- Full original-basis consumer. All protected tapes are retained by the
actual run; the only dirty argument at the sampling boundary is address 2+n.
This is the same sourceMask used by the G109 initialized instrument. -/
theorem basis_complete (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (i₀ : Reg n) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0)=[]) (ho : S (.original 4)=(NativeWord.basisBits i₀).reverse)
    (hc : S .copyRestore=[]) (hm : S .maskScan=[]) (ht : S .counterTemporary=[]) :
    ∃ (ticks : ℕ) (receipt : Receipt n),
      receipt.last=samplerConfig (.copy .coinCount none) (putIO v none)
        (finalStore S (2+n)) (conjBranch (NativeInitialized.sourceMask n i₀) X) ∧
      receipt.charge.public=⟨0,0,0,ones (NativeWord.basisBits i₀),0⟩ ∧
      HybridController.requestRecords receipt.events=NativeWord.sourceFlips i₀ ∧
      ticks ≤ 4096*(n+1)^3 ∧ receipt.charge.classical ≤ 4096*(n+1)^3 ∧
      HybridController.run lowered B ticks (samplerConfig .maskInitialize v S X)=[receipt] ∧
      ∀ fuel : ℕ,4096*(n+1)^3 ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X)=
        (HybridController.run lowered B (fuel-ticks) receipt.last).map
          (HybridController.Frontier.appendReceipt receipt) := by
  obtain ⟨ticks,receipt,hLast,hPublic,hRequests,hTicks,hClassical,hRun,hContinue⟩ :=
    complete B v S (NativeWord.basisBits i₀) X ha ho hc hm ht
  have hlen : (NativeWord.basisBits i₀).length=n := List.length_ofFn
  refine ⟨ticks,receipt,?_,hPublic,?_,?_,?_,hRun,?_⟩
  · simpa only [hlen,basis_cpFold] using hLast
  · exact hRequests.trans (ops_basis n i₀)
  · rw [hlen] at hTicks
    exact hTicks.trans (total_budget_cubic n)
  · rw [hlen] at hClassical
    exact hClassical.trans (total_budget_cubic n)
  · intro fuel hFuel
    apply hContinue
    rw [hlen]
    exact (total_budget_cubic n).trans hFuel

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Mask
