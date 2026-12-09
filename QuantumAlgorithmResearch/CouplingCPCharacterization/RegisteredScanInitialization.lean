import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceConvergence
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! The logical zero column of the actual source input frame is the standard
all-zero physical basis state. No arbitrary logical density is prepared for
free. This module adds no gates to the actual repeated source program. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialization
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan RegisteredScanMass RegisteredScanCleanupLayout
open scoped BigOperators Classical ComplexOrder
attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word
  RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanReturned.repeatedProgram GrandDAGScan.block GrandDAGWord.code

theorem state_count_positive {n : ℕ} {S : CouplingSource (Fin n)} (π : StationaryLaw S) : 0 < n := by
  by_contra hn
  have hz : n=0 := by omega
  subst n
  simpa using π.normalized

private theorem state_zero {m J R Kp Ks L : ℕ}
    (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L) :
    GrandDAGWord.state e (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false)=(fun _ => false) := by
  have hv : GrandDAGWord.values (Kp:=Kp) (Ks:=Ks) (fun _ : Fin m => false)
      (fun _ : Fin J => false) (fun _ : Fin R => false) (fun _ : Fin m => false)=
      (fun _ => false) := by
    funext i
    rcases i with ((a|j)|(r|x))|(w|z) <;> rfl
  rw [GrandDAGWord.state,hv,Function.extend_const]

variable {m c p R J : ℕ}
theorem extendedPack_zero (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) :
    extendedPack g b hb pre.nodes (block image pre).nodes
      (fun _ => false) (fun _ => false) false=(fun _ => false) := by
  have hs := extendedPack_state g b hb hcap pre.nodes (block image pre).nodes
    (fun _ => false) ((0 : Fin (2^R)),(0 : Fin (2^J)))
  have hJ : GrandDAGScan.bits J 0=(fun _ => false) := by
    funext i
    simp [GrandDAGScan.bits]
  have hR : GrandDAGScan.bits R 0=(fun _ => false) := by
    funext i
    simp [GrandDAGScan.bits]
  have he : extendedPack g b hb pre.nodes (block image pre).nodes
      (fun _ => false) (fun _ => false) false=
      GrandDAGWord.state (wires g b hb hcap pre.nodes (block image pre).nodes)
        (fun _ => false) (fun _ => false) (GrandDAGScan.bits J 0) (GrandDAGScan.bits R 0)
        (fun _ => false) := by
    simpa [slotBit,RegisteredScanSourceBank.leafIndex_value] using hs
  simpa only [hJ,hR,state_zero] using he

theorem inputFrame_zero (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) (n : ℕ) (hn : 0 < n) :
    RegisteredScanObserved.inputFrame g image pre b hb n *ᵥ Qatlib.Foundations.PureStateMath.Ket (⟨0,hn⟩ : Fin n)=Qatlib.Foundations.PureStateMath.Ket 0 := by
  rw [RegisteredScanObserved.inputFrame_basis]
  have hz : bits m (⟨0,hn⟩ : Fin n).val=(fun _ => false) := by
    funext i
    simp [bits]
  rw [hz,extendedPack_zero g image pre b hb hcap]
  change Qatlib.Foundations.PureStateMath.Ket (bitVecEquiv _ (ZeroStr _))=Qatlib.Foundations.PureStateMath.Ket 0
  rw [bitVecEquiv_zeroStr]

theorem embedded_zero_density (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) (n : ℕ) (hn : 0 < n) :
    let I : Matrix (Fin (2^(Width g b hb pre.nodes (block image pre).nodes))) (Fin n) ℂ :=
      RegisteredScanObserved.inputFrame g image pre b hb n
    I*Matrix.single (⟨0,hn⟩ : Fin n) (⟨0,hn⟩ : Fin n) (1 : ℂ)*I.conjTranspose=
      Matrix.single 0 0 (1 : ℂ) := by
  dsimp only
  have hc (z : Fin (2^(Width g b hb pre.nodes (block image pre).nodes))) :
      RegisteredScanObserved.inputFrame g image pre b hb n z ⟨0,hn⟩=
        if z=0 then 1 else 0 := by
    have hh := congrFun (inputFrame_zero g image pre b hb hcap n hn) z
    simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh
  have hl (x : Fin (2^(Width g b hb pre.nodes (block image pre).nodes))) (a : Fin n) :
      (RegisteredScanObserved.inputFrame g image pre b hb n*
        Matrix.single (⟨0,hn⟩ : Fin n) (⟨0,hn⟩ : Fin n) (1 : ℂ)) x a=
        if a=(⟨0,hn⟩ : Fin n) then RegisteredScanObserved.inputFrame g image pre b hb n x ⟨0,hn⟩ else 0 := by
    by_cases ha : a=(⟨0,hn⟩ : Fin n)
    · subst a
      rw [if_pos rfl]
      simpa only [mul_one] using Matrix.mul_single_apply_same (1 : ℂ)
        (⟨0,hn⟩ : Fin n) (⟨0,hn⟩ : Fin n) x (RegisteredScanObserved.inputFrame g image pre b hb n)
    · rw [if_neg ha]
      exact Matrix.mul_single_apply_of_ne (1 : ℂ) (⟨0,hn⟩ : Fin n) (⟨0,hn⟩ : Fin n)
        x a ha (RegisteredScanObserved.inputFrame g image pre b hb n)
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [hl]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.conjTranspose_apply,hc]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [Matrix.single,hx,hy,eq_comm]

private theorem single_density {n : ℕ} (a : Fin n) : IsDensityOperator (Matrix.single a a (1 : ℂ)) := by
  have he : Matrix.single a a (1 : ℂ)=Matrix.vecMulVec (Qatlib.Foundations.PureStateMath.Ket a) (fun i => star (Qatlib.Foundations.PureStateMath.Ket a i)) := by
    ext x y
    by_cases hx : x=a
    · subst x
      by_cases hy : y=a
      · subst y; simp [Matrix.single,Matrix.vecMulVec_apply,Qatlib.Foundations.PureStateMath.Ket]
      · simp [Matrix.single,Matrix.vecMulVec_apply,Qatlib.Foundations.PureStateMath.Ket,hy,Ne.symm hy]
    · by_cases hy : y=a
      · subst y; simp [Matrix.single,Matrix.vecMulVec_apply,Qatlib.Foundations.PureStateMath.Ket,hx,Ne.symm hx]
      · simp [Matrix.single,Matrix.vecMulVec_apply,Qatlib.Foundations.PureStateMath.Ket,hx,hy,Ne.symm hx,Ne.symm hy]
  refine ⟨?_,Matrix.trace_single_eq_same _ _⟩
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star (Qatlib.Foundations.PureStateMath.Ket a)

variable {B n κ : ℕ} {S : CouplingSource (Fin n)}

/-- Standard all-zero physical input, the same actual repeated program,
original qsample target, and the complete quantum path bill. -/
theorem original_zero_precision
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2^J))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (hp : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (hj : 1 ≤ j)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48*(j : ℝ)*((p+1 : ℕ) : ℝ)/ε ≤ ((2^b : ℕ) : ℝ))
    (hepb : ep ≤ (ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))/(C+1))
    (herb : er ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (hround : 1/((2^k : ℕ) : ℝ) ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u) (hmix : c*u ≤ ε^2/4) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (Matrix.single 0 0 1)
    let prog := RegisteredScanReturned.repeatedProgram g image pre b hb hcap j
    IsDensityOperator Y ∧ Matrix.traceNorm (Y-I*sourceTarget π*I.conjTranspose)/2 ≤ ε ∧
      observedWellFormed prog ∧
      ∀ ψ t, t ∈ observedTraces 1 prog ψ →
        t.queries=0 ∧ t.gates ≤ j*(2*(30*g.nodes+slots p*(k+1))+
          (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
          (30*(pre.nodes+(block image pre).nodes)+2*m+J)+R+3*m) ∧ t.measurements ≤ j*R := by
  have hn := state_count_positive π
  have he := RegisteredScanSourceConvergence.original_density_precision G π P image pre hMatch
    prob ratio k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround
    (Matrix.single (⟨0,hn⟩ : Fin n) ⟨0,hn⟩ 1) (single_density _) c u hc hmass hsurv hmix
  dsimp only at he ⊢
  rw [embedded_zero_density _ image pre b hb hcap n hn] at he
  exact he

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialization
