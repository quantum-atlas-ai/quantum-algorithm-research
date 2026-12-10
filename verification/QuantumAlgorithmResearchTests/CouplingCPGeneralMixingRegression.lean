import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPairSurvival
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSourceMixing
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralGrandKraus
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceConvergence
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! A genuinely nonreversible three-state source. The original kernel uses
output,input indices; the stationary-ratio lift uses the reverse direction.
The matrix-unit tests below distinguish this from a transposed convention. -/
namespace Tests.CouplingCPGeneralMixing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator Kronecker

private theorem h10 : (1 : Fin 3)≠0 := by decide
private theorem h20 : (2 : Fin 3)≠0 := by decide
private theorem h21 : (2 : Fin 3)≠1 := by decide
private def cycle (x : Fin 3) : Fin 3 := if x=0 then 1 else if x=1 then 2 else 0
private noncomputable def S : CouplingSource (Fin 3) where
  kernel := fun a x => (if a=0 then 1/2 else 0)+(if a=cycle x then 1/2 else 0)
  coupling := fun a b x y => (if a=0 ∧ b=0 then 1/2 else 0)+
    (if a=cycle x ∧ b=cycle y then 1/2 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by
    intro x
    fin_cases x <;> norm_num [cycle,Fin.sum_univ_three,h10,h20,h21]
  marginal_left := by
    intro a x y
    fin_cases a <;> fin_cases x <;> fin_cases y <;>
      norm_num [cycle,Fin.sum_univ_three,h10,h20,h21]
  marginal_right := by
    intro b x y
    fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [cycle,Fin.sum_univ_three,h10,h20,h21]
  absorbing := by
    intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num [cycle,h10,h20,h21]
  symmetric := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [cycle,h10,h20,h21]
private noncomputable def law : StationaryLaw S where
  prob := fun x => if x=0 then 4/7 else if x=1 then 2/7 else 1/7
  positive := by intro x; fin_cases x <;> norm_num [h10,h20,h21]
  normalized := by norm_num [Fin.sum_univ_three,h10,h20,h21]
  stationary := by
    intro a
    fin_cases a <;> norm_num [S,cycle,Fin.sum_univ_three,h10,h20,h21]
private noncomputable def G : GrandRepresentation S 2 where
  probability := fun _ => 1/2
  nonneg := by intro r; norm_num
  normalized := by norm_num [Fin.sum_univ_two]
  image := fun r x => if r=0 then 0 else cycle x
  coupling_eq := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [S,cycle,Fin.sum_univ_two,h10,h20,h21]

-- Original directed stationary flows: this source is not reversible.
example : law.prob 1*S.kernel 2 1=(1/7 : ℝ) ∧ law.prob 2*S.kernel 1 2=0 := by
  norm_num [law,S,cycle,h10,h20,h21]
example : law.prob 1*S.kernel 2 1≠law.prob 2*S.kernel 1 2 := by
  norm_num [law,S,cycle,h10,h20,h21]

private theorem diagonal_unit (a x y : Fin 3) :
    weightedMap S law (Matrix.single a a 1) x y=
      (sourceAmplitude law x*sourceAmplitude law y/(law.prob a : ℂ))*(S.coupling a a x y : ℂ) := by
  simp [weightedMap,weightedLift,Matrix.single_apply,mul_ite,ite_and,← pow_two]
private theorem c11 (x y : Fin 3) :
    S.coupling 1 1 x y=if x=0 ∧ y=0 then 1/2 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [S,cycle,h10,h20,h21]
private theorem c22 (x y : Fin 3) :
    S.coupling 2 2 x y=if x=1 ∧ y=1 then 1/2 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [S,cycle,h10,h20,h21]
private theorem c00 (x y : Fin 3) :
    S.coupling 0 0 x y=1/2+(if x=2 ∧ y=2 then 1/2 else 0) := by
  fin_cases x <;> fin_cases y <;> norm_num [S,cycle,h10,h20,h21]

-- The lifted matrix units move against the cycle, with the stationary ratios.
example : weightedMap S law (Matrix.single 1 1 1)=Matrix.single 0 0 1 := by
  ext x y
  rw [diagonal_unit,c11]
  by_cases hxy : x=0 ∧ y=0
  · rcases hxy with ⟨rfl,rfl⟩
    norm_num [← pow_two,law,h10]
  · simp [hxy,eq_comm]
example : weightedMap S law (Matrix.single 2 2 1)=Matrix.single 1 1 1 := by
  ext x y
  rw [diagonal_unit,c22]
  by_cases hxy : x=1 ∧ y=1
  · rcases hxy with ⟨rfl,rfl⟩
    norm_num [← pow_two,law,h10,h20,h21]
  · simp [hxy,eq_comm]
example : weightedMap S law (Matrix.single 0 0 1)=
    (7/8 : ℂ) • sourceTarget law+(1/8 : ℂ) • Matrix.single 2 2 1 := by
  ext x y
  rw [diagonal_unit,c00]
  have hl0 : (law.prob 0 : ℂ)=4/7 := by norm_num [law]
  rw [hl0]
  simp only [Matrix.add_apply,Matrix.smul_apply,sourceTarget,sourceAmplitude_star,smul_eq_mul]
  by_cases hxy : x=2 ∧ y=2
  · rcases hxy with ⟨rfl,rfl⟩
    norm_num [← pow_two,law,h20,h21]
  · have hz : (Matrix.single 2 2 (1 : ℂ)) x y=0 := by
      simp [hxy,eq_comm]
    simp only [ite_eq_right hxy,add_zero,hz,mul_zero]
    norm_num
    ring

-- CPTP comes from the actual grand representation, not a quantum certificate.
example : CompletelyPositive (weightedMap S law) := (grand_channel_endpoint G law).2.2.1

private theorem survival_exact (t : ℕ) (x y : Fin 3) :
    SourcePair.survival S t x y=if x=y then 0 else (1/2 : ℝ)^t := by
  induction t generalizing x y with
  | zero => simp only [SourcePair.survival,pow_zero]
  | succ t ih =>
    rw [SourcePair.survival]
    simp_rw [ih]
    fin_cases x <;> fin_cases y <;>
      norm_num [S,cycle,Fin.sum_univ_three,h10,h20,h21,pow_succ]
    all_goals ring

-- An exact all-time identity of the actual original lift, not a new transition map.
example (t : ℕ) :
    ((weightedLift S law)^[t]) (SourcePair.diagonal law)=
      sourceTarget law+(((1/2 : ℝ)^t : ℂ) • (SourcePair.diagonal law-sourceTarget law)) := by
  ext x y
  rw [SourcePair.diagonal_entry,survival_exact]
  by_cases hxy : x=y
  · subst y
    simp [SourcePair.diagonal,sourceTarget,← pow_two]
  · simp only [hxy,ite_false,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
      SourcePair.diagonal,Matrix.diagonal_apply,sourceTarget,sourceAmplitude_star,smul_eq_mul]
    push_cast
    ring

private theorem average_survival (t : ℕ) :
    (∑ x, ∑ y, law.prob x*law.prob y*SourcePair.survival S t x y)=
      (4/7 : ℝ)*(1/2 : ℝ)^t := by
  simp_rw [survival_exact]
  norm_num [law,Fin.sum_univ_three,h10,h20,h21]
  ring

example (t : ℕ) :
    1-(Matrix.trace (sourceTarget law*((weightedLift S law)^[t]) (SourcePair.diagonal law))).re=
      (4/7 : ℝ)*(1/2 : ℝ)^t := by
  rw [SourcePair.target_overlap,average_survival]
  rw [Complex.ofReal_re]
  ring

-- For this source every arbitrary density is dominated by 7 times the true
-- stationary diagonal. That diagonal is a proof anchor, not a prepared input.
example (t : ℕ) (ρ : Operator 3) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ=1) :
    Matrix.traceNorm (((weightedLift S law)^[t]) ρ-sourceTarget law)/2 ≤
      Real.sqrt (4*(1/2 : ℝ)^t) := by
  have hm (x : Fin 3) : 1 ≤ 7*law.prob x := by
    fin_cases x <;> norm_num [law,h10,h20,h21]
  have hh := SourceMixing.density_trace_distance law (grand_channel_endpoint G law).2.2.1
    t ρ hρ htr 7 (by norm_num) hm
  have he : (7 : ℝ)*((4/7 : ℝ)*(1/2 : ℝ)^t)=4*(1/2 : ℝ)^t := by ring
  simpa only [average_survival,he] using hh

-- Fully quantified consumers preserve the original pair direction and CP premise.
example {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S' : CouplingSource Ω}
    (π : StationaryLaw S') (t : ℕ) (x y : Ω) :
    ((weightedLift S' π)^[t]) (SourcePair.diagonal π) x y=
      sourceAmplitude π x*sourceAmplitude π y*((1-SourcePair.survival S' t x y : ℝ) : ℂ) :=
  SourcePair.diagonal_entry π t x y

example {n : ℕ} {S' : CouplingSource (Fin n)} (π : StationaryLaw S')
    (hcp : CompletelyPositive (weightedMap S' π)) (t : ℕ) (ρ : Operator n)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ=1) (c : ℝ) (hc : 0 ≤ c)
    (hmass : ∀ x, 1 ≤ c*π.prob x) (u : ℝ)
    (hsurv : ∀ x y, SourcePair.survival S' t x y ≤ u) :
    Matrix.traceNorm (((weightedLift S' π)^[t]) ρ-sourceTarget π)/2 ≤ Real.sqrt (c*u) :=
  SourceMixing.density_trace_distance_uniform π hcp t ρ hρ htr c hc hmass u hsurv

attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word
  RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanReturned.repeatedProgram GrandDAGScan.block GrandDAGWord.code

-- A complete actual-program epsilon consumer. Its inputs are primitive access
-- accuracy and the SAME source's classical survival, not quantum mixing.
example {m B R J p n κ : ℕ} {Src : CouplingSource (Fin n)}
    (G' : GrandRepresentation Src κ) (π : StationaryLaw Src)
    (P' : WeightedGrandSlots G' (2^J))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : GrandDAGScan.MatchesLookup G' P'.lookup image pre)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (hp : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G'.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (hj : 1 ≤ j)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48*(j : ℝ)*((p+1 : ℕ) : ℝ)/ε ≤ ((2^b : ℕ) : ℝ))
    (hepb : ep ≤ (ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))/(C+1))
    (herb : er ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (hround : 1/((2^k : ℕ) : ℝ) ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x)
    (hsurv : ∀ x y, SourcePair.survival Src j x y ≤ u)
    (hmix : c*u ≤ ε^2/4) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I*ρ*I.conjTranspose)
    let prog := RegisteredScanReturned.repeatedProgram g image pre b hb hcap j
    IsDensityOperator Y ∧ Matrix.traceNorm (Y-I*sourceTarget π*I.conjTranspose)/2 ≤ ε ∧
      observedWellFormed prog ∧
      ∀ ψ t, t ∈ observedTraces 1 prog ψ →
        t.queries=0 ∧ t.gates ≤ j*(2*(30*g.nodes+RegisteredScanMass.slots p*(k+1))+
          (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
          (30*(pre.nodes+(GrandDAGScan.block image pre).nodes)+2*m+J)+R+3*m) ∧
        t.measurements ≤ j*R := by
  exact RegisteredScanSourceConvergence.original_density_precision G' π P' image pre hMatch
    prob ratio k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix

end Tests.CouplingCPGeneralMixing
