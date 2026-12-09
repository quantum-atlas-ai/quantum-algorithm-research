import QuantumAlgorithmResearch.DenseHistory.BinaryClockSignalWord
import QuantumAlgorithmResearch.DenseHistory.BinaryClockSignalCost
import QuantumAlgorithmResearch.DenseHistory.SingleControlledOracleBridge
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanSubstitution
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual single-CU lowering of the binary midpoint word. Old physical order is
clock,e,a,b,c,H. The simulator's nested query acts on H only when e AND b.
One NEW clean AND bit t is outermost in the standard execution space.

The fixed coordinate equivalences describe these same wire locations; no
executed permutation is inserted or counted as free. The supplied single CU
port is (t,H), with clock,e,a,b,c all spectators. If a different fixed hardware
port requires routing, its actual routing word/cost is additional to this
port-layout model. Known gates here are matrix macros, not native synthesis.

The forward clean-body law is proved from the actual fifteen-tag AND bridge,
not a caller success premise. C's strong substitution then handles BOTH query
directions on arbitrary old workspace, including simulator leakage.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BinaryClockSingleCU

open Matrix Qatlib
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

abbrev Old (q : ℕ) (H : Type) := BinaryClockSignalWord.Physical q H
abbrev New (q : ℕ) (H : Type) := Bool × Old q H
abbrev Spectators (q : ℕ) := Reg q × (Bool × Bool)

/-- Keep the old-space equality choice identical to the public binary word,
and make New's outer product instance explicit, as in C's Bool × Old frame. -/
noncomputable local instance oldDecidableEq (q : ℕ) (H : Type) [DecidableEq H] :
    DecidableEq (Old q H) :=
  inferInstanceAs (DecidableEq (Reg q × (Bool × (Bool × (Bool × (Bool × H))))))

noncomputable local instance newDecidableEq (q : ℕ) (H : Type) [DecidableEq H] :
    DecidableEq (New q H) :=
  @instDecidableEqProd Bool (Old q H) inferInstance (oldDecidableEq q H)

private noncomputable abbrev matrixMul {X Y Z : Type*} [Fintype Y]
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) : Matrix X Z ℂ :=
  @HMul.hMul (Matrix X Y ℂ) (Matrix Y Z ℂ) (Matrix X Z ℂ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
local notation "matmul" => matrixMul

/-- Spectators=(clock,a,c); unknown controls=(e,b). -/
def oldRead (q : ℕ) (H : Type) :
    Old q H ≃ Spectators q × SingleControlledOracleBridge.Logical H where
  toFun
    | (clock,(e,(a,(b,(c,i))))) => ((clock,(a,c)),((e,b),i))
  invFun
    | ((clock,(a,c)),((e,b),i)) => (clock,(e,(a,(b,(c,i)))))
  left_inv := by rintro ⟨clock,e,a,b,c,i⟩; rfl
  right_inv := by rintro ⟨⟨clock,a,c⟩,⟨e,b⟩,i⟩; rfl

/-- Computable read/placement equivalence; no oracle values are inspected. -/
def coordinates (q : ℕ) (H : Type) :
    New q H ≃ Spectators q × SingleControlledOracleBridge.Physical H where
  toFun
    | (t,(clock,(e,(a,(b,(c,i)))))) => ((clock,(a,c)),((e,b),(t,i)))
  invFun
    | ((clock,(a,c)),((e,b),(t,i))) => (t,(clock,(e,(a,(b,(c,i))))))
  left_inv := by rintro ⟨t,clock,e,a,b,c,i⟩; rfl
  right_inv := by rintro ⟨⟨clock,a,c⟩,⟨e,b⟩,t,i⟩; rfl

section Body

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def lift (q : ℕ)
    (M : Matrix (SingleControlledOracleBridge.Physical H)
      (SingleControlledOracleBridge.Physical H) ℂ) : Matrix (New q H) (New q H) ℂ :=
  relabelGate (coordinates q H).symm (parallelOracle (J := Spectators q) M)

/-- A single supplied CU on (t,H), with every old control/passive wire retained.
There is no nested unknown control in this interface. -/
noncomputable def oracle (q : ℕ) (U : Matrix H H ℂ) : Matrix (New q H) (New q H) ℂ :=
  lift q (SingleControlledOracleBridge.supplied U)

/-- The constructor is independent of U. It is exactly two known AND macros
and one forward query, placed with all old spectators arbitrary. -/
noncomputable def body (q : ℕ) : List (AdjointStep (New q H)) :=
  phaseLiftWord (lift q) (SingleControlledOracleBridge.word false)

private theorem lift_one (q : ℕ) : lift q (1 : Matrix
    (SingleControlledOracleBridge.Physical H) (SingleControlledOracleBridge.Physical H) ℂ) = 1 := by
  simp only [lift, parallelOracle, parallel_select_one, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

private theorem lift_mul (q : ℕ) (M N : Matrix
    (SingleControlledOracleBridge.Physical H) (SingleControlledOracleBridge.Physical H) ℂ) :
    lift q (M * N) = lift q M * lift q N := by
  unfold lift
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  congr 1
  exact (parallel_select_mul _ _).symm

private theorem relabel_adjoint {X Y : Type} (e : X ≃ Y) (M : Matrix X X ℂ) :
    relabelGate e Mᴴ = (relabelGate e M)ᴴ := by
  ext x y
  rfl

omit [Fintype H] [DecidableEq H] in
private theorem lift_adjoint (q : ℕ) (M : Matrix
    (SingleControlledOracleBridge.Physical H) (SingleControlledOracleBridge.Physical H) ℂ) :
    lift q Mᴴ = (lift q M)ᴴ := by
  unfold lift
  rw [← parallelOracle_adjoint, relabel_adjoint]

theorem lift_unitary (q : ℕ) {M : Matrix (SingleControlledOracleBridge.Physical H)
    (SingleControlledOracleBridge.Physical H) ℂ}
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) : lift q M ∈ Matrix.unitaryGroup _ ℂ :=
  (relabelGate_mem_unitaryGroup (coordinates q H).symm _).2 (parallelOracle_unitary hM)

theorem oracle_unitary (q : ℕ) {U : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    oracle q U ∈ Matrix.unitaryGroup _ ℂ :=
  lift_unitary q (SingleControlledOracleBridge.supplied_unitary hU)

theorem body_wellFormed (q : ℕ) : WellFormedAdjointCircuit (body (H := H) q) :=
  phaseLiftWord_wellFormed (lift q) (fun _ h => lift_unitary q h)
    (SingleControlledOracleBridge.word_wellFormed false)

omit [Fintype H] in
theorem body_counts (q : ℕ) : adjointQueryCount (body (H := H) q) = 1 ∧
    adjointGateCount (body (H := H) q) = 2 := by
  have hc := phaseLiftWord_counts (lift (H := H) q)
    (SingleControlledOracleBridge.word (H := H) false)
  exact ⟨hc.1.trans (SingleControlledOracleBridge.word_counts false).1,
    hc.2.trans (SingleControlledOracleBridge.word_counts false).2⟩

theorem body_evaluate (q : ℕ) (U : Matrix H H ℂ) :
    evaluate (oracle q U) (body q) =
      lift q (evaluate (SingleControlledOracleBridge.supplied U)
        (SingleControlledOracleBridge.word false)) :=
  phaseLiftWord_evaluate (lift q) (lift_one q) (lift_mul q) (lift_adjoint q)
    (SingleControlledOracleBridge.supplied U) (SingleControlledOracleBridge.word false)

noncomputable def canonicalFrame (q : ℕ) :
    Matrix (Spectators q × SingleControlledOracleBridge.Physical H)
      (Spectators q × SingleControlledOracleBridge.Logical H) ℂ :=
  (1 : Matrix (Spectators q) (Spectators q) ℂ) ⊗ₖ SingleControlledOracleBridge.frame

omit [Fintype H] in
private theorem canonicalFrame_entry (q : ℕ) (j k : Spectators q)
    (ab cd : SingleControlledOracleBridge.Labels) (t : Bool) (i l : H) :
    canonicalFrame q (j,(ab,(t,i))) (k,(cd,l)) =
      if t = false ∧ (j,(ab,i)) = (k,(cd,l)) then 1 else 0 := by
  by_cases hj : j = k <;> by_cases hab : ab = cd <;>
    by_cases ht : t = false <;> by_cases hi : i = l <;>
    simp [canonicalFrame, SingleControlledOracleBridge.frame,
      Prod.mk.injEq, hj, hab, ht, hi]

omit [Fintype H] in
/-- The transported D frame is exactly C's standard clean t frame, on the
ENTIRE old physical space, rather than just the simulator's initial sector. -/
theorem frame_transport (q : ℕ) :
    Matrix.reindex (coordinates q H).symm (oldRead q H).symm (canonicalFrame q) =
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame (H := Old q H) := by
  ext ⟨t,⟨clock,e,a,b,c,i⟩⟩ ⟨clock',e',a',b',c',l⟩
  change canonicalFrame q ((clock,(a,c)),((e,b),(t,i)))
      ((clock',(a',c')),((e',b'),l)) = _
  rw [canonicalFrame_entry]
  have heq :
      ((clock,(a,c)),((e,b),i)) = ((clock',(a',c')),((e',b'),l)) ↔
      (clock,(e,(a,(b,(c,i))))) = (clock',(e',(a',(b',(c',l))))) := by
    constructor
    · intro hread
      apply (oldRead q H).injective
      exact hread
    · intro hphysical
      exact congrArg (oldRead q H) hphysical
  simp only [heq, Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame, encodingFiber, Matrix.of_apply]

omit [Fintype H] in
/-- Exact old-oracle identification, with true controls e AND b. It does not
assign free control to unknown U; that control is precisely what body computes. -/
theorem reference_transport (q : ℕ) (U : Matrix H H ℂ) :
    relabelGate (oldRead q H).symm
      (parallelOracle (J := Spectators q) (SingleControlledOracleBridge.reference U)) =
      BinaryClockSignalWord.nestedOracle q U := by
  ext ⟨clock,e,a,b,c,i⟩ ⟨clock',e',a',b',c',l⟩
  cases e <;> cases e' <;> cases b <;> cases b' <;>
    simp [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, oldRead,
      BinaryClockSignalWord.nestedOracle, BinaryClockSignalWord.signalOracle,
      parallelOracle, controlOracle, select, SingleControlledOracleBridge.reference,
      TensorGate, Matrix.one_apply, Prod.mk.injEq,
      ite_and, ite_mul, mul_ite]
  all_goals split_ifs <;> simp_all

private theorem reindex_left {X X' Y Y' : Type} [Fintype X] [Fintype X']
    (e : X ≃ X') (f : Y ≃ Y') (M : Matrix X X ℂ) (R : Matrix X Y ℂ) :
    matmul (relabelGate e M) (Matrix.reindex e f R) = Matrix.reindex e f (matmul M R) := by
  exact Matrix.submatrix_mul_equiv M R e.symm e.symm f.symm

private theorem reindex_right {X X' Y Y' : Type} [Fintype Y] [Fintype Y']
    (e : X ≃ X') (f : Y ≃ Y') (R : Matrix X Y ℂ) (M : Matrix Y Y ℂ) :
    matmul (Matrix.reindex e f R) (relabelGate f M) = Matrix.reindex e f (matmul R M) := by
  exact Matrix.submatrix_mul_equiv R M e.symm f.symm f.symm

private theorem canonical_forward (q : ℕ) (U : Matrix H H ℂ) :
    matmul (parallelOracle (J := Spectators q)
      (evaluate (SingleControlledOracleBridge.supplied U)
        (SingleControlledOracleBridge.word false))) (canonicalFrame q) =
    matmul (canonicalFrame q)
      (parallelOracle (J := Spectators q) (SingleControlledOracleBridge.reference U)) := by
  have hd := SingleControlledOracleBridge.word_intertwining U false
  change matmul (evaluate (SingleControlledOracleBridge.supplied U)
      (SingleControlledOracleBridge.word false)) SingleControlledOracleBridge.frame =
    matmul SingleControlledOracleBridge.frame (SingleControlledOracleBridge.reference U) at hd
  simp only [parallelOracle_eq_kronecker, canonicalFrame, matrixMul]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hd]

/-- Actual body implements the full nested oracle on the standard clean frame;
no old input, simulator, enable or control cleanliness is assumed. -/
theorem body_forward (q : ℕ) (U : Matrix H H ℂ) :
    matmul (evaluate (oracle q U) (body q)) Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame =
      matmul Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame (BinaryClockSignalWord.nestedOracle q U) := by
  let B := evaluate (SingleControlledOracleBridge.supplied U)
    (SingleControlledOracleBridge.word false)
  let O := parallelOracle (J := Spectators q) (SingleControlledOracleBridge.reference U)
  let e := (coordinates q H).symm
  let f := (oldRead q H).symm
  calc
    _ = matmul (relabelGate e (parallelOracle (J := Spectators q) B))
        (Matrix.reindex e f (canonicalFrame q)) := by
      exact congrArg₂ (fun M R => matmul M R)
        (body_evaluate q U) (frame_transport q).symm
    _ = Matrix.reindex e f
        (matmul (parallelOracle (J := Spectators q) B) (canonicalFrame q)) :=
      reindex_left e f _ _
    _ = Matrix.reindex e f (matmul (canonicalFrame q) O) := by
      rw [canonical_forward]
    _ = matmul (Matrix.reindex e f (canonicalFrame q)) (relabelGate f O) :=
      (reindex_right e f _ _).symm
    _ = _ := by rw [frame_transport, reference_transport]

/-! C is now instantiated with an internally proved physical forward law. -/

noncomputable def lower (q : ℕ) (cs : List (AdjointStep (Old q H))) :
    List (AdjointStep (New q H)) := Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.instructions (body q) cs

theorem lower_intertwining (q : ℕ) (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (cs : List (AdjointStep (Old q H))) :
    matmul (evaluate (oracle q U) (lower q cs)) Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame =
      matmul Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame (evaluate (BinaryClockSignalWord.nestedOracle q U) cs) :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.intertwining (oracle q U) (BinaryClockSignalWord.nestedOracle q U)
    (body q) cs (oracle_unitary q hU) (BinaryClockSignalWord.nestedOracle_unitary q U hU)
    (body_wellFormed q) (body_forward q U)

theorem lower_coherent (q : ℕ) (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (cs : List (AdjointStep (Old q H))) (ψ : Qatlib.Foundations.PureStateMath.QState (Old q H)) :
    evaluate (oracle q U) (lower q cs) *ᵥ (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ ψ) =
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ (evaluate (BinaryClockSignalWord.nestedOracle q U) cs *ᵥ ψ) :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.coherent (oracle q U) (BinaryClockSignalWord.nestedOracle q U)
    (body q) cs (oracle_unitary q hU) (BinaryClockSignalWord.nestedOracle_unitary q U hU)
    (body_wellFormed q) (body_forward q U) ψ

theorem lower_resources (q : ℕ) (U : Matrix H H ℂ) (cs : List (AdjointStep (Old q H)))
    (hcs : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (lower q cs) ∧
      adjointQueryCount (lower q cs) = adjointQueryCount cs ∧
      adjointGateCount (lower q cs) = adjointGateCount cs + 2 * adjointQueryCount cs := by
  have hr := Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.resources (oracle q U) (body q) cs (body_wellFormed q) hcs
  simpa only [lower, (body_counts (H := H) q).1, (body_counts (H := H) q).2,
    one_mul] using hr

theorem inverse_resources (q : ℕ) (U : Matrix H H ℂ) (cs : List (AdjointStep (Old q H)))
    (hcs : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (adjointCircuit (lower q cs)) ∧
      adjointQueryCount (adjointCircuit (lower q cs)) = adjointQueryCount cs ∧
      adjointGateCount (adjointCircuit (lower q cs)) =
        adjointGateCount cs + 2 * adjointQueryCount cs := by
  have hr := Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.inverse_resources (oracle q U) (body q) cs
    (body_wellFormed q) hcs
  simpa only [lower, (body_counts (H := H) q).1, (body_counts (H := H) q).2,
    one_mul] using hr

theorem lower_inverse_intertwining (q : ℕ) (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (cs : List (AdjointStep (Old q H)))
    (hcs : WellFormedAdjointCircuit cs) :
    matmul (evaluate (oracle q U) (adjointCircuit (lower q cs))) Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame =
      matmul Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame
        (evaluate (BinaryClockSignalWord.nestedOracle q U) (adjointCircuit cs)) :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.inverse_intertwining (oracle q U) (BinaryClockSignalWord.nestedOracle q U)
    (body q) cs (oracle_unitary q hU) (BinaryClockSignalWord.nestedOracle_unitary q U hU)
    (body_wellFormed q) hcs (body_forward q U)

end Body

section Actual

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The actual original midpoint word, with every query replaced by body or
its literal inverse. F and finite times/precision are the only source inputs. -/
noncomputable def instructions (q : ℕ) (F : Matrix H I ℂ) (τ : ℚ) (k : ℕ) :
    List (AdjointStep (New q H)) :=
  lower q (BinaryClockSignalWord.instructions q F τ k)

noncomputable def initialFrame (q : ℕ) (F : Matrix H I ℂ) :
    Matrix (New q H) (Reg q × I) ℂ :=
  matmul Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame (BinaryClockSignalWord.commonFrame q F)

theorem initialFrame_isometry (q : ℕ) (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (hA : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame q F) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame_isometry
    (BinaryClockSignalWord.commonFrame_isometry q A U F hA h)

/-- Full output error transported isometrically through the SAME new clean
frame. No simulator reset, additional approximation, or oracle success law. -/
theorem instructions_full_output_error (q : ℕ) (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (τ : ℚ) (k : ℕ)
    (hA : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F)
    (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg q × I)) :
    ‖toEuclidean_fromVec
      (evaluate (oracle q U) (instructions q F τ k) *ᵥ (initialFrame q F *ᵥ Ψ) -
        initialFrame q F *ᵥ
          (BinaryClockSignalWord.target q A τ (DyadicClockPulses.axes q) *ᵥ Ψ))‖ ≤
      ((q + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * ‖toEuclidean_fromVec Ψ‖ := by
  let V := BinaryClockSignalWord.target q A τ (DyadicClockPulses.axes q)
  have hi (φ : Qatlib.Foundations.PureStateMath.QState (Reg q × I)) : initialFrame q F *ᵥ φ =
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ (BinaryClockSignalWord.commonFrame q F *ᵥ φ) :=
    (Matrix.mulVec_mulVec φ _ _).symm
  have hr := lower_coherent q U h.unitary (BinaryClockSignalWord.instructions q F τ k)
    (BinaryClockSignalWord.commonFrame q F *ᵥ Ψ)
  have hs :
      evaluate (oracle q U) (instructions q F τ k) *ᵥ (initialFrame q F *ᵥ Ψ) -
        initialFrame q F *ᵥ (V *ᵥ Ψ) =
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ
        (evaluate (BinaryClockSignalWord.nestedOracle q U)
          (BinaryClockSignalWord.instructions q F τ k) *ᵥ
            (BinaryClockSignalWord.commonFrame q F *ᵥ Ψ) -
          BinaryClockSignalWord.commonFrame q F *ᵥ (V *ᵥ Ψ)) := by
    rw [hi Ψ, hi (V *ᵥ Ψ)]
    change evaluate (oracle q U) (lower q (BinaryClockSignalWord.instructions q F τ k)) *ᵥ
        (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ (BinaryClockSignalWord.commonFrame q F *ᵥ Ψ)) - _ = _
    rw [hr, Matrix.mulVec_sub]
  change ‖toEuclidean_fromVec
    (evaluate (oracle q U) (instructions q F τ k) *ᵥ (initialFrame q F *ᵥ Ψ) -
      initialFrame q F *ᵥ (V *ᵥ Ψ))‖ ≤ _
  rw [hs, isometry_mulVec_norm Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame_isometry]
  simpa only [V, BinaryClockSignalWord.instructions, DyadicClockPulses.axes_length] using
    BinaryClockSignalWord.program_full_output_error q A U F τ k
      (DyadicClockPulses.axes q) hA h Ψ

/-- Actual original Q and G include all zero-time terms, guards, simulator
segments and phase macros. Lowering preserves Q and adds exactly 2Q macros. -/
theorem instructions_resources (q : ℕ) (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (τ : ℚ) (k : ℕ)
    (hA : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    WellFormedAdjointCircuit (instructions q F τ k) ∧
      adjointQueryCount (instructions q F τ k) =
        adjointQueryCount (BinaryClockSignalWord.instructions q F τ k) ∧
      adjointGateCount (instructions q F τ k) =
        adjointGateCount (BinaryClockSignalWord.instructions q F τ k) +
          2 * adjointQueryCount (BinaryClockSignalWord.instructions q F τ k) :=
  lower_resources q U _ (BinaryClockSignalWord.instructions_resources q A U F τ k hA h).1

theorem instructions_unitary (q : ℕ) (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (τ : ℚ) (k : ℕ)
    (hA : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    evaluate (oracle q U) (instructions q F τ k) ∈ Matrix.unitaryGroup _ ℂ :=
  (instructions_resources q A U F τ k hA h).1.evaluate_unitary (oracle_unitary q h.unitary)

/-- The finite query bound now applies to the actual single-CU word. Known
matrix synthesis and phase-search work remain separately charged. -/
theorem instructions_query_bound (q : ℕ) (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (τ : ℚ) (k : ℕ)
    (hA : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    (adjointQueryCount (instructions q F τ k) : ℚ) ≤
      27 * (((q + 1 : ℕ) : ℚ) + 2 * |τ|) *
        (128 * ((k + Nat.clog 2 (BinaryClockSignalCost.rMax τ) + 16 : ℕ) : ℚ) + 1) := by
  rw [(instructions_resources q A U F τ k hA h).2.1]
  exact BinaryClockSignalCost.instructions_query_bound q A U F τ k hA h

end Actual

end QuantumAlgorithmResearch.DenseHistory.BinaryClockSingleCU
