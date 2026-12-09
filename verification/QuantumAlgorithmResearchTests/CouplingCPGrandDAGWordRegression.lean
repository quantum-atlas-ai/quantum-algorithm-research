import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordTransport
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Same-word full copy/scan, supported physical frames and original raw
off-diagonal recovery. The shared identity fixture has rank holes 3/1 and two
zero seeds. Fixed background is essential to its channel interpretation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandDAGWord
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
private abbrev im := Tests.CouplingCPGrandDAGScan.wordFixtureImage
private abbrev pr := Tests.CouplingCPGrandDAGScan.wordFixturePre
private noncomputable abbrev G := Tests.CouplingCPGrandDAGScan.wordFixtureGrand
private noncomputable abbrev P := Tests.CouplingCPGrandDAGScan.wordFixtureSlots

private def place : Wires 1 2 2 pr.nodes (block (b:=1) (R:=2) (J:=2) im pr).nodes ↪ Fin 62 :=
  (canonical 1 2 2 pr.nodes (block (b:=1) (R:=2) (J:=2) im pr).nodes).toEmbedding

/-- Physical a/j/r/x order differs from the logical copy a/r/j input order. -/
example : place ((copyWire 1 2 2 3 53) 0) = 0 ∧
    place ((copyWire 1 2 2 3 53) 1) = 3 ∧
    place ((copyWire 1 2 2 3 53) 3) = 1 ∧
    place ((copyWire 1 2 2 3 53) 8) = 5 ∧
    place ((clearWire 1 2 2 3 53) 0) = 5 ∧
    place ((clearWire 1 2 2 3 53) 56) = 0 := by decide

example (bg : Reg 62) (a : Fin 2) (r : Fin 3) :
    ApplyGate (finiteCodeWordMatrix 62 (code (b:=1) (R:=2) (J:=2) im pr place))
      (Qatlib.Foundations.PureStateMath.Ket (state place bg (bits 1 a.val) (bits 2 (Tests.CouplingCPGrandDAGScan.wordFixtureRank a).val)
        (bits 2 r.val) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state place bg (fun _ => false) (fun _ => false) (bits 2 r.val) (bits 1 a.val)) :=
  basis_source (b:=1) (R:=2) (J:=2) im pr G P Tests.CouplingCPGrandDAGScan.wordFixtureMatches place bg
    a r (Tests.CouplingCPGrandDAGScan.wordFixtureRank a) a (by change (if _ then some a else none)=some a; simp [Tests.CouplingCPGrandDAGScan.wordFixtureRank])

/-- Invalid a=0,j=0 really copies raw 1. It is not the zero-default
comparison extension, even though invalid coefficients subsequently vanish. -/
example (bg : Reg 62) :
    ApplyGate (finiteCodeWordMatrix 62 (copyCode (b:=1) (R:=2) (J:=2) im pr place))
      (Qatlib.Foundations.PureStateMath.Ket (state place bg (bits 1 0) (bits 2 0) (bits 2 2) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state place bg (bits 1 0) (bits 2 0) (bits 2 2) (bits 1 1)) := by
  have hr : (fun i : Fin 1 => false ^^ pr.value
      (copyInput (bits 1 0) (bits 2 0) (bits 2 2)) i.succ) = bits 1 1 := by
    funext i
    fin_cases i
    decide
  simpa only [hr] using copy_basis_raw (b:=1) (R:=2) (J:=2) im pr place bg
    (bits 1 0) (bits 2 0) (bits 2 2) (fun _ => false)

example : finiteWordLegal 62 (code (b:=1) (R:=2) (J:=2) im pr place) = true ∧
    QueryCount (finiteCodeCircuit 62 (code (b:=1) (R:=2) (J:=2) im pr place)) = 0 ∧
    GateCount (finiteCodeCircuit 62 (code (b:=1) (R:=2) (J:=2) im pr place)) =
      (code (b:=1) (R:=2) (J:=2) im pr place).length ∧
    (code (b:=1) (R:=2) (J:=2) im pr place).length ≤ 1684 := by
  have hnodes : pr.nodes + (block (b:=1) (R:=2) (J:=2) im pr).nodes = 56 := by decide
  simpa only [hnodes, Nat.reduceAdd, Nat.reduceMul] using resources (b:=1) (R:=2) (J:=2) im pr place

private noncomputable def law : StationaryLaw Tests.CouplingCPGrandDAGScan.wordFixtureSource where
  prob := fun _ => 1/2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by
    intro a
    change (∑ x : Fin 2, (if a=x then 1 else 0)*(1/2 : ℝ))=1/2
    simp

private theorem identity_map (A : Matrix (Fin 2) (Fin 2) ℂ) :
    weightedMap Tests.CouplingCPGrandDAGScan.wordFixtureSource law A=A := by
  ext x y
  change weightedLift Tests.CouplingCPGrandDAGScan.wordFixtureSource law A x y = A x y
  unfold weightedLift
  simp_rw [Tests.CouplingCPGrandDAGScan.wordFixtureCoupling]
  fin_cases x <;> fin_cases y <;> simp [sourceAmplitude_ne_zero]

private noncomputable def decoded (bg : Reg 62) : Matrix (Fin 2 × Fin 3) (Fin 2) ℂ :=
  (after (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg).conjTranspose*
    (finiteCodeWordMatrix 62 (code (b:=1) (R:=2) (J:=2) im pr place)*
      before (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg*originalGrandFrame G law P)

private noncomputable def offDiagonal : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.single (0,0) (0,1) 1

/-- A raw E01, not a density, survives the decoded actual word and reference
recovery. Accidentally retaining/discarding old a would fail this entry. -/
example (bg : Reg 62) : Qatlib.Concepts.ChannelTheory.Stinespring.traceOutEnv
    (Qatlib.Concepts.ChannelTheory.Stinespring.refIsometryImage (decoded bg) 1 offDiagonal) (0,0) (0,1) = 1 := by
  have hd := original_decoded (b:=1) (R:=2) (J:=2) im pr G P Tests.CouplingCPGrandDAGScan.wordFixtureMatches law place bg
  unfold decoded
  rw [hd.2 1 offDiagonal]
  change weightedMap Tests.CouplingCPGrandDAGScan.wordFixtureSource law (fun i j => offDiagonal (0,i) (0,j)) 0 1=1
  rw [identity_map]
  simp [offDiagonal]

private noncomputable def leakingOld : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun p a => if p=(a,a) then 1 else 0

/-- Negative representation control: an extra old-input environment tag and
its discard kill the same E01. This is not the actual compiled word. -/
example : Qatlib.Concepts.ChannelTheory.Stinespring.traceOutEnv
    (Qatlib.Concepts.ChannelTheory.Stinespring.refIsometryImage leakingOld 1 offDiagonal) (0,0) (0,1) = 0 := by
  norm_num [Qatlib.Concepts.ChannelTheory.Stinespring.traceOutEnv, Qatlib.Concepts.ChannelTheory.Stinespring.refIsometryImage,
    leakingOld, offDiagonal, Fin.sum_univ_succ, Matrix.single_apply]

private noncomputable def coeff (a : Fin 2) (i : Fin 3 × Fin 4) : ℂ :=
  if a=0 ∧ i.1=2 ∧ i.2=3 then 2*Complex.I else 0

private theorem coeff_support (a : Fin 2) (i : Fin 3 × Fin 4)
    (hi : P.lookup a i.1 i.2=none) : coeff a i=0 := by
  by_cases h : a=0 ∧ i.1=2 ∧ i.2=3
  · obtain ⟨ha,hr,hj⟩ := h
    have he : P.lookup a i.1 i.2=some 0 := by rw [ha,hr,hj]; rfl
    rw [hi] at he
    contradiction
  · exact ite_eq_right h

/-- A nonnormalized complex family with a nonzero coefficient on zero seed 2.
Exact support cleanup requires neither positivity nor a mass certificate. -/
example (bg : Reg 62) :
    finiteCodeWordMatrix 62 (code (b:=1) (R:=2) (J:=2) im pr place)*
        before (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg*FiniteWeights.columnFrame coeff =
      after (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg*grandCoefficientStack G P coeff :=
  supported_frame (b:=1) (R:=2) (J:=2) im pr G P Tests.CouplingCPGrandDAGScan.wordFixtureMatches place bg coeff coeff_support

example : coeff 0 (2,3)=2*Complex.I ∧ coeff 1 (2,1)=0 := by norm_num [coeff]

/-- Zero mass still has the exact actual-word support identity. This says
nothing about TP of an unnormalizable zero coefficient frame. -/
example (bg : Reg 62) :
    finiteCodeWordMatrix 62 (code (b:=1) (R:=2) (J:=2) im pr place)*
      before (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg*
        FiniteWeights.columnFrame (fun (_ : Fin 2) (_ : Fin 3 × Fin 4) => (0 : ℂ)) =
      after (n:=2) (κ:=3) (b:=1) (R:=2) (J:=2) im pr place bg*
        grandCoefficientStack G P (fun _ _ => 0) :=
  supported_frame (b:=1) (R:=2) (J:=2) im pr G P Tests.CouplingCPGrandDAGScan.wordFixtureMatches place bg _ (by intros; rfl)
/-- The primitive-error bound is consumed at its complete raw/reference type,
with the actual word matrix inside the physical input image. -/
example {N K b' J' R' L q : ℕ} {S : CouplingSource (Fin N)}
    (im' : GrandDAGBlock (b'+R') (Fin b')) (pr' : Preimage b' R' J')
    (G' : GrandRepresentation S K) (π : StationaryLaw S) (P' : GrandSlots G' (2^J'))
    (hm : Matches G' P' im' pr')
    (e : Wires b' J' R' pr'.nodes (block im' pr').nodes ↪ Fin L) (bg : Reg L)
    (D : GrandNumericalFields N K) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2) (C ep er : ℝ)
    (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G'.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hs : 0 < scale)
    (hsmall : ((K*2^J' : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1)
    (X : Matrix (Fin N × Fin q) (Fin N × Fin q) ℂ) :
    let M := finiteCodeWordMatrix L (code im' pr' e)*before (n:=N) (κ:=K) im' pr' e bg
    let W := (M*finiteGrandFrame G' P' D scale) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    let V := (after (n:=N) (κ:=K) im' pr' e bg*grandKrausStack G' π) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((K*2^J' : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)))*Matrix.traceNorm X :=
  raw_reference im' pr' G' π P' hm e bg D hp hd C ep er hC0 hep her hC hpe hre scale hs hsmall q X

/-- Finite input need not already carry a normalization certificate. The
actual word derives the clean finite frame even at zero scale. -/
example {N K b' J' R' L : ℕ} {S : CouplingSource (Fin N)}
    (im' : GrandDAGBlock (b'+R') (Fin b')) (pr' : Preimage b' R' J')
    (G' : GrandRepresentation S K) (P' : GrandSlots G' (2^J'))
    (hm : Matches G' P' im' pr')
    (e : Wires b' J' R' pr'.nodes (block im' pr').nodes ↪ Fin L) (bg : Reg L)
    (D : GrandNumericalFields N K) :
    finiteCodeWordMatrix L (code im' pr' e)*before (n:=N) (κ:=K) im' pr' e bg*
      finiteGrandFrame G' P' D 0 = after (n:=N) (κ:=K) im' pr' e bg*grandFiniteKrausStack G' P' D 0 :=
  finite_frame im' pr' G' P' hm D 0 e bg

/-- TP/CP of the decoded finite output is a conclusion of the primitive
count-accuracy contract, separate from exact cleanup at zero mass. -/
example {N K b' J' R' L : ℕ} {S : CouplingSource (Fin N)}
    (im' : GrandDAGBlock (b'+R') (Fin b')) (pr' : Preimage b' R' J')
    (G' : GrandRepresentation S K) (π : StationaryLaw S) (P' : GrandSlots G' (2^J'))
    (hm : Matches G' P' im' pr')
    (e : Wires b' J' R' pr'.nodes (block im' pr').nodes ↪ Fin L) (bg : Reg L)
    (D : GrandNumericalFields N K) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2) (scale : ℕ) (hs : 0 < scale)
    (alpha : ℝ) (ha0 : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G' P' D a i-originalSlotWeight G' π P' a i| ≤ alpha)
    (hsmall : ((K*2^J' : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1) :
    let family := grandFiniteKraus G' P' D scale
    Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete family ∧
      CompletelyPositive (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap family) ∧
      TracePreserving (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap family) ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation
        (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap family) K
        ((after (n:=N) (κ:=K) im' pr' e bg).conjTranspose*
          (finiteCodeWordMatrix L (code im' pr' e)*before (n:=N) (κ:=K) im' pr' e bg*
            finiteGrandFrame G' P' D scale)) :=
  finite_decoded im' pr' G' P' hm π D hp hd scale hs alpha ha0 ha hsmall e bg

/-- The actual original-word dilation includes the empty-reference boundary. -/
example (bg : Reg 62) (X : Matrix (Fin 0 × Fin 2) (Fin 0 × Fin 2) ℂ) :
    Qatlib.Concepts.ChannelTheory.Stinespring.traceOutEnv (Qatlib.Concepts.ChannelTheory.Stinespring.refIsometryImage (decoded bg) 0 X) =
      ChannelAmplification (weightedMap Tests.CouplingCPGrandDAGScan.wordFixtureSource law) 0 X :=
  (original_decoded (b:=1) (R:=2) (J:=2) im pr G P
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches law place bg).2 0 X

private def emptyImage : GrandDAGBlock 1 (Fin 1) := ⟨0, .nil, id⟩
private def emptyPre : Preimage 1 0 0 := ⟨1, (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil).snoc (.constant true), ![1,0]⟩
private def emptyPlace : Wires 1 0 0 emptyPre.nodes (block (b:=1) (R:=0) (J:=0) emptyImage emptyPre).nodes ↪ Fin 12 :=
  (canonical 1 0 0 emptyPre.nodes (block (b:=1) (R:=0) (J:=0) emptyImage emptyPre).nodes).toEmbedding

/-- Empty seed/rank banks still yield the actual one-position scan and
complete paid code; no degenerate embedding or repeated target is assumed. -/
example : finiteWordLegal 12 (code (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace) = true ∧
    QueryCount (finiteCodeCircuit 12 (code (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace)) = 0 ∧
    GateCount (finiteCodeCircuit 12 (code (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace)) =
      (code (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace).length ∧
    (code (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace).length ≤ 302 := by
  have hnodes : emptyPre.nodes + (block (b:=1) (R:=0) (J:=0) emptyImage emptyPre).nodes = 10 := by decide
  simpa only [hnodes, Nat.reduceAdd, Nat.reduceMul] using resources (b:=1) (R:=0) (J:=0) emptyImage emptyPre emptyPlace

end Tests.CouplingCPGrandDAGWord
