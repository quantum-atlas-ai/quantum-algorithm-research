import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupFinite
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Strict consumers of the constructed same-source cleanup, including holes,
nonincreasing ranks, zero-width seed register (kappa=1) and a physical gap with dirty background.
These do not identify the emitted Boolean or rotation word. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPGrandCleanup
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

private noncomputable def identitySource : CouplingSource (Fin 2) where
  kernel := fun a x => if a = x then 1 else 0
  coupling := fun a b x y => if a = x ∧ b = y then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; simp [eq_comm]
  marginal_left := by intro a x y; by_cases h : a = x <;> simp [h, eq_comm]
  marginal_right := by intro b x y; by_cases h : b = y <;> simp [h, eq_comm]
  absorbing := by
    intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num
  symmetric := by intros; simp [and_comm]

private noncomputable def identityLaw : StationaryLaw identitySource where
  prob := fun x => if x.val = 0 then 9/10 else 1/10
  positive := by intro x; fin_cases x <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; fin_cases a <;> norm_num [identitySource, Fin.sum_univ_succ]

private noncomputable def identityGrand : GrandRepresentation identitySource 1 where
  probability := fun _ => 1
  nonneg := by intro r; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := fun _ x => x
  coupling_eq := by
    intro a b x y
    simp [identitySource, eq_comm]

private def rankAt (a : Fin 2) : Fin 4 := if a.val=0 then 3 else 1
private noncomputable def holeSlots : GrandSlots identityGrand 4 where
  lookup := fun a _ j => if j=rankAt a then some a else none
  sound := by
    intro a r j x h
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;>
      simp_all [rankAt, identityGrand]
  complete := by
    intro r x
    change ∃! j : Fin 4, (if j=rankAt x then some x else none) = some x
    refine ⟨rankAt x, by simp, ?_⟩
    intro j hj
    by_cases h : j=rankAt x
    · exact h
    · simp [h] at hj

example : holeSlots.lookup 0 0 0 = none ∧ holeSlots.lookup 0 0 3 = some 0 ∧
    holeSlots.lookup 1 0 1 = some 1 ∧
    holeSlots.rankScan identityGrand 2 0 0 = BitVec.ofNat 2 3 ∧
    holeSlots.rankScan identityGrand 2 0 1 = BitVec.ofNat 2 1 := by decide

/-- Both branches receive phase +1 and share the sole zero-width seed code.
Keeping old a would distinguish them; the after-basis has old/rank exactly zero. -/
example (a : Fin 2) :
    grandCleanupMatrix identityGrand holeSlots 1 2 0 *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis (κ:=1) 1 2 0 a (0,rankAt a)) =
      Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis (κ:=1) 1 2 0 a 0) := by
  exact grandCleanupMatrix_encoded identityGrand holeSlots 1 2 0
    (by decide) (by decide) (by decide) a 0 (rankAt a) a (by simp [holeSlots])

example (a : Fin 2) : grandAfterBasis (κ:=1) 1 2 0 a 0 = ((0,0),(0,grandEncode 1 a)) := rfl

/-- LSB layout is read directly, including a nonzero gap and outside bit. -/
example : grandPhysicalBasis 1 2 0 5 7 (fun _ => true)
    ((BitVec.ofNat 1 0,BitVec.ofNat 2 3),(0,BitVec.ofNat 1 1)) =
      (fun i => decide (i.val ≠ 0)) := by
  funext i
  fin_cases i <;> decide

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    let U := grandCleanupMatrix G P b J R
    let B := grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R
    let C := grandAfterEmbedding (n:=n) (κ:=κ) b J R
    U*B*originalGrandFrame G π P = C*grandKrausStack G π ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation (weightedMap S π) κ
        (C.conjTranspose*(U*B*originalGrandFrame G π P)) :=
  ⟨grand_cleanup_original_matrix G π P b J R hN hκ hs,
    grand_decoded_original_stinespring G π P b J R hN hκ hs⟩

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (P : GrandSlots G s) (D : GrandNumericalFields n κ)
    (scale b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        finiteGrandFrame G P D scale =
      grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandFiniteKrausStack G P D scale :=
  grand_cleanup_finite_matrix G P D scale b J R hN hκ hs

/-- The normalized finite channel is derived, rather than assumed as an input. -/
example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (H : ℕ) (hH : 0 < H) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(H : ℝ)) < 1)
    (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    let K := grandFiniteKraus G P D H
    Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete K ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TracePreserving (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation
        (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) κ (grandFiniteKrausStack G P D H) :=
  grand_finite_channel_endpoint G π P D hp hd H hH alpha halpha ha hsmall b J R hN hκ hs

example {n κ s : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (b J R O L : ℕ) (background : Qatlib.Foundations.PureStateMath.Reg L)
    (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (H : ℕ) (hH : 0 < H)
    (hsmall : ((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(H : ℝ)) < 1)
    (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let W := (grandCleanupInputImage G P b J R O L background*finiteGrandFrame G P D H) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ)
    let V := (grandCleanupOutputImage (n:=n) (κ:=κ) b J R O L background*grandKrausStack G π) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(H : ℝ)))*Matrix.traceNorm X :=
  grand_cleanup_physical_raw_reference G π P b J R O L background hO hL hN hκ hs
    D hp hd C ep er hC0 hep her hC hpe hre H hH hsmall q X

end Tests.CouplingCPGrandCleanup
