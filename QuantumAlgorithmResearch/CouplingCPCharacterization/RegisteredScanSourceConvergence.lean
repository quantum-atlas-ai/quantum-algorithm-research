import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatPrecision
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSourceMixing
import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! The same actual source program on system density matrices. A trivial
reference is used only to consume the already proved full-reference error;
its removal is a norm-preserving proof reindexing, not an executed decoder. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceConvergence
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

private def oneEquiv (n : ℕ) : Fin n ≃ Fin n × Fin 1 where
  toFun := fun a => (a,0)
  invFun := Prod.fst
  left_inv := fun _ => rfl
  right_inv := by intro a; rcases a with ⟨a,r⟩; exact Prod.ext rfl (Subsingleton.elim _ _)

private theorem traceNorm_reference_one {n : ℕ} (X : Operator n) :
    Matrix.traceNorm (X ⊗ₖ (1 : Operator 1))=Matrix.traceNorm X := by
  have he : X ⊗ₖ (1 : Operator 1)=Matrix.reindex (oneEquiv n) (oneEquiv n) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    simp [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.reindex_apply,oneEquiv,
      Subsingleton.elim r s]
  rw [he]
  exact diamond_traceNorm_reindex (oneEquiv n) X

private theorem tensorLeft_reference_one {n d : ℕ}
    (T : Operator n →ₗ[ℂ] Operator d) (X : Operator n) :
    tensorLeft T (X ⊗ₖ (1 : Operator 1))=(T X) ⊗ₖ (1 : Operator 1) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [tensorLeft,Matrix.kroneckerMap_apply,Matrix.one_apply,Subsingleton.elim r s]

private theorem iterate_reference_one {n : ℕ}
    (T : Operator n →ₗ[ℂ] Operator n) (t : ℕ) (X : Operator n) :
    ((fun Y => tensorLeft T Y)^[t]) (X ⊗ₖ (1 : Operator 1))=
      (((T : Operator n → Operator n)^[t]) X) ⊗ₖ (1 : Operator 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,tensorLeft_reference_one]

private theorem conjugate_reference_one {n d : ℕ} (I : Matrix (Fin d) (Fin n) ℂ)
    (X : Operator n) :
    (I ⊗ₖ (1 : Operator 1))*(X ⊗ₖ (1 : Operator 1))*
      (I ⊗ₖ (1 : Operator 1)).conjTranspose=(I*X*I.conjTranspose) ⊗ₖ (1 : Operator 1) := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]

private theorem sub_reference_one {n : ℕ} (X Y : Operator n) :
    X ⊗ₖ (1 : Operator 1)-Y ⊗ₖ (1 : Operator 1)=(X-Y) ⊗ₖ (1 : Operator 1) := by
  ext i j
  simp [Matrix.kroneckerMap_apply,sub_mul]

/-- A source/reference error immediately controls the same executed system
channel, with the same constant and no physical operation added. -/
private theorem system_error_of_reference {n d : ℕ}
    (T : Operator d →ₗ[ℂ] Operator d) (F : Operator n →ₗ[ℂ] Operator n)
    (I : Matrix (Fin d) (Fin n) ℂ) (t : ℕ) (δ : ℝ) (X : Operator n)
    (he : Matrix.traceNorm
      (tensorLeft T ((I ⊗ₖ (1 : Operator 1))*(X ⊗ₖ (1 : Operator 1))*
        (I ⊗ₖ (1 : Operator 1)).conjTranspose)-
        (I ⊗ₖ (1 : Operator 1))*
          ((fun Y => tensorLeft F Y)^[t]) (X ⊗ₖ (1 : Operator 1))*
            (I ⊗ₖ (1 : Operator 1)).conjTranspose)/2 ≤ δ*Matrix.traceNorm (X ⊗ₖ (1 : Operator 1))) :
    Matrix.traceNorm (T (I*X*I.conjTranspose)-
      I*((F : Operator n → Operator n)^[t]) X*I.conjTranspose)/2 ≤ δ*Matrix.traceNorm X := by
  rw [conjugate_reference_one,tensorLeft_reference_one,iterate_reference_one,
    conjugate_reference_one,sub_reference_one,traceNorm_reference_one,traceNorm_reference_one] at he
  exact he



private theorem encoded_traceNorm {n d : ℕ} (I : Matrix (Fin d) (Fin n) ℂ)
    (hI : I.conjTranspose*I=1) (X : Operator n) :
    Matrix.traceNorm (I*X*I.conjTranspose)=Matrix.traceNorm X := by
  rw [Matrix.traceNorm_isometry_right (u:=I) (by
    unfold Matrix.Isometry
    convert hI using 1 <;> ext i j <;> simp [Matrix.one_apply])]
  exact Matrix.traceNorm_isometry_left (u:=I) (by
    unfold Matrix.Isometry
    convert hI using 1 <;> ext i j <;> simp [Matrix.one_apply])

private theorem encoded_density {n d : ℕ} (I : Matrix (Fin d) (Fin n) ℂ)
    (hI : I.conjTranspose*I=1) (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    IsDensityOperator (I*ρ*I.conjTranspose) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same I,?_⟩
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hI,Matrix.one_mul,hρ.2]

variable {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2^J))
variable (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
variable (hMatch : MatchesLookup G P.lookup image pre)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
local notation "g" => RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word
  RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
  RegisteredScanReturned.repeatedProgram GrandDAGScan.block GrandDAGWord.code

section Primitive
variable (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probability r).2)
variable (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
include hMatch hp hd hC0 hep her hC hpe hre

/-- Same actual physical system channel, with no reference coordinate left
in the conclusion. This transports the full-reference implementation theorem. -/
theorem original_system_error
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (X : Operator n) :
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    Matrix.traceNorm
      ((RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I*X*I.conjTranspose)-
        I*((weightedLift S π)^[j]) X*I.conjTranspose)/2 ≤
      (j : ℝ)*(12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*Matrix.traceNorm X := by
  have he := RegisteredScanReturned.original_raw_reference G P image pre prob ratio k hB hcap π hMatch
    hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j 1 (X ⊗ₖ (1 : Operator 1))
  exact system_error_of_reference
    (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (weightedMap S π)
    (RegisteredScanObserved.inputFrame g image pre b hb n) j _ X he

/-- The actual repeated density approaches the original qsample using the
same source's classical survival and explicit reciprocal minimum-mass bound.
No quantum mixing estimate or ideal-state preparation is an input. -/
theorem original_density_error
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u) :
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I*ρ*I.conjTranspose)
    IsDensityOperator Y ∧ Matrix.traceNorm (Y-I*sourceTarget π*I.conjTranspose)/2 ≤
      (j : ℝ)*(12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))+Real.sqrt (c*u) := by
  dsimp only
  let I := RegisteredScanObserved.inputFrame g image pre b hb n
  let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I*ρ*I.conjTranspose)
  let A := ((weightedLift S π)^[j]) ρ
  have hI := RegisteredScanObserved.inputFrame_gram g image pre b hb n hMatch.state_capacity
  refine ⟨(RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).preservesDensity
    (encoded_density I hI ρ hρ),?_⟩
  have hnorm : Matrix.traceNorm ρ=1 := by
    have h := congrArg Complex.re hρ.1.traceNorm_eq_trace
    simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re,hρ.2,Complex.one_re] using h
  have he := original_system_error G π P image pre hMatch prob ratio k hB hcap hp hd C ep er
    hC0 hep her hC hpe hre hsmall b hb hb2 j ρ
  rw [hnorm,mul_one] at he
  have hm := SourceMixing.density_trace_distance_uniform π (grand_channel_endpoint G π).2.2.1
    j ρ hρ.1 hρ.2 c hc hmass u hsurv
  have hi : Matrix.traceNorm (I*A*I.conjTranspose-I*sourceTarget π*I.conjTranspose)/2 ≤ Real.sqrt (c*u) := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub,encoded_traceNorm I hI]
    exact hm
  have hs : Y-I*sourceTarget π*I.conjTranspose=
      (Y-I*A*I.conjTranspose)+(I*A*I.conjTranspose-I*sourceTarget π*I.conjTranspose) := by abel
  change Matrix.traceNorm (Y-I*sourceTarget π*I.conjTranspose)/2 ≤ _
  rw [hs]
  have ht := Matrix.traceNorm_add_le (Y-I*A*I.conjTranspose)
    (I*A*I.conjTranspose-I*sourceTarget π*I.conjTranspose)
  change Matrix.traceNorm (Y-I*A*I.conjTranspose)/2 ≤ _ at he
  linarith

/-- A literal epsilon endpoint for the same actual repeated program, with
quantum path costs. The classical survival and reciprocal-mass inputs are
explicit source properties, not an assumed quantum mixing conclusion. -/
theorem original_density_precision
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (hj : 1 ≤ j)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48*(j : ℝ)*((p+1 : ℕ) : ℝ)/ε ≤ ((2^b : ℕ) : ℝ))
    (hepb : ep ≤ (ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))/(C+1))
    (herb : er ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (hround : 1/((2^k : ℕ) : ℝ) ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c*π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
    (hmix : c*u ≤ ε^2/4) :
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I*ρ*I.conjTranspose)
    let prog := RegisteredScanReturned.repeatedProgram g image pre b hb hcap j
    IsDensityOperator Y ∧ Matrix.traceNorm (Y-I*sourceTarget π*I.conjTranspose)/2 ≤ ε ∧
      observedWellFormed prog ∧
      ∀ ψ t, t ∈ observedTraces 1 prog ψ →
        t.queries=0 ∧ t.gates ≤ j*(2*(30*(g).nodes+RegisteredScanMass.slots p*(k+1))+
          (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
          (30*(pre.nodes+(block image pre).nodes)+2*m+J)+R+3*m) ∧ t.measurements ≤ j*R := by
  have hκpos : 0 < κ := by
    by_contra hn
    have hz : κ=0 := by omega
    subst κ
    simpa using G.normalized
  have hL : 0 < κ*2^J := Nat.mul_pos hκpos (by positivity)
  have hη := RegisteredScanRepeatPrecision.primitive_eta_budget (κ*2^J) j k ε C ep er
    hL hj hε hε1 hC0 hep her hepb herb hround
  have hbudget := RegisteredScanRepeatPrecision.repeat_budget (κ*2^J) (p+1) j b
    (C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) ε hL hj hε hε1 hrot hη
  have he := original_density_error G π P image pre hMatch prob ratio k hB hcap hp hd C ep er
    hC0 hep her hC hpe hre hbudget.2 b hb hb2 j ρ hρ c u hc hmass hsurv
  have hm : Real.sqrt (c*u) ≤ ε/2 := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [hmix]⟩
  dsimp only at he ⊢
  refine ⟨he.1,?_,RegisteredScanReturned.repeatedProgram_wellFormed g image pre b hb hcap j,
    RegisteredScanReturned.repeatedProgram_gate_bound g image pre b hb hcap j⟩
  exact he.2.trans ((add_le_add hbudget.1 hm).trans_eq (by ring))

end Primitive
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceConvergence
