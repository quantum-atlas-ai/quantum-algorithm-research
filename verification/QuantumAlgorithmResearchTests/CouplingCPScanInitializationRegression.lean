import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanInitialization
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! The actual source program starts at the standard physical zero state.
Only logical zero is used: no input certificate supplies an arbitrary density
or identifies an arbitrary payload with the all-zero register. -/
namespace Tests.CouplingCPScanInitialization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open scoped BigOperators Classical ComplexOrder
attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word
  RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanReturned.repeatedProgram GrandDAGScan.block GrandDAGWord.code

example {n : ℕ} {S : CouplingSource (Fin n)} (π : StationaryLaw S) : 0 < n :=
  RegisteredScanInitialization.state_count_positive π

example {m c p R J : ℕ} (g : GrandDAGBlock m (Fin (RegisteredScanMass.slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) (n : ℕ) (hn : 0 < n) :
    RegisteredScanObserved.inputFrame g image pre b hb n *ᵥ Qatlib.Foundations.PureStateMath.Ket (⟨0,hn⟩ : Fin n)=Qatlib.Foundations.PureStateMath.Ket 0 :=
  RegisteredScanInitialization.inputFrame_zero g image pre b hb hcap n hn

example {m c p R J : ℕ} (g : GrandDAGBlock m (Fin (RegisteredScanMass.slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) (n : ℕ) (hn : 0 < n) :
    let I : Matrix
        (Fin (2^(RegisteredScanCleanupLayout.Width g b hb pre.nodes (block image pre).nodes))) (Fin n) ℂ :=
      RegisteredScanObserved.inputFrame g image pre b hb n
    I*Matrix.single (⟨0,hn⟩ : Fin n) (⟨0,hn⟩ : Fin n) (1 : ℂ)*I.conjTranspose=
      Matrix.single 0 0 (1 : ℂ) :=
  RegisteredScanInitialization.embedded_zero_density g image pre b hb hcap n hn

-- Fully quantified SAME-program output, epsilon bound, well-formedness and
-- all-path quantum bill, on a literal physical zero density.
example {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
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
        t.queries=0 ∧ t.gates ≤ j*(2*(30*g.nodes+RegisteredScanMass.slots p*(k+1))+
          (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
          (30*(pre.nodes+(block image pre).nodes)+2*m+J)+R+3*m) ∧ t.measurements ≤ j*R :=
  RegisteredScanInitialization.original_zero_precision G π P image pre hMatch prob ratio k hB hcap
    hp hd C ep er hC0 hep her hC hpe hre b hb hb2 j hj ε hε hε1 hrot hepb herb hround
    c u hc hmass hsurv hmix

end Tests.CouplingCPScanInitialization
