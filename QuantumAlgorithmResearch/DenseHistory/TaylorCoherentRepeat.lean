import QuantumAlgorithmResearch.DenseHistory.TaylorCoherentOAA
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.Postselection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Literal repetition of the actual finite coherent-OAA word, on the same wires.
The mathematical recurrence retains the original chronological definition.
A kernel-checked csimp equality replaces its executable implementation by
flattening repeated references to the same one-round word. Lean's verified
replicate/flatten runtime implementations avoid growing-prefix traversal.
Compilation is identified with Frozen repeatAdjointWord, whose existing
matrix semantics and costs are then consumed.

The strong one-round intertwining covers every vector in the old physical
register. Its power consequently restores only the newly appended scratch;
no exact reset of the old Taylor work/frame is assumed between rounds.
The final theorem transports Frozen's coherent repeated-workspace bound
through the actual isometric scratch embedding. It compares against V^r,
without a Hamiltonian-time composition or precision-selection claim.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorCoherentRepeat

open Matrix
open TaylorPrefixMasses TaylorReferenceLCU TaylorFrameReflection
open TaylorCoherentOAA
open scoped Classical Matrix.Norms.L2Operator

/-- Mathematical chronological recurrence; r=0 is genuinely empty. -/
def repeatWord {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    ℕ → List (TaylorQueryInstructions.Instruction N)
  | 0 => []
  | r+1 => repeatWord word r ++ word

/-- The executable producer flattens repeated references to the one-round
word, without traversing a growing prefix. It also handles empty words. -/
def repeatWordLinear {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (r : ℕ) : List (TaylorQueryInstructions.Instruction N) :=
  (List.replicate r word).flatten

theorem repeatWordLinear_succ_append {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N)) (r : ℕ) :
    repeatWordLinear word (r+1)=repeatWordLinear word r ++ word := by
  simp only [repeatWordLinear,List.replicate_succ',List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil]

/-- Kernel-checked equality certifies the runtime replacement of the entire
instruction list, not merely equality of its matrix or resource counts. -/
@[csimp] theorem repeatWord_eq_repeatWordLinear : @repeatWord = @repeatWordLinear := by
  funext N word r
  induction r with
  | zero => rfl
  | succ r ih => rw [repeatWord,repeatWordLinear_succ_append,ih]

theorem repeatWord_length {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (r : ℕ) : (repeatWord word r).length=r*word.length := by
  induction r with
  | zero => simp [repeatWord]
  | succ r ih => simp [repeatWord,List.length_append,ih,Nat.succ_mul]

/-- Chronological append becomes the same actual product-order Frozen repeat. -/
theorem compile_repeatWord {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (r : ℕ) :
    TaylorQueryInstructions.compile (repeatWord word r)=
      repeatAdjointWord (TaylorQueryInstructions.compile word) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [repeatWord,TaylorQueryInstructions.compile_append,ih]
    simp only [repeatAdjointWord,List.replicate_succ,List.flatten_cons]

/-- No source unitarity or clean-input premise is needed for this full matrix identity. -/
theorem evaluate_repeatWord {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (r : ℕ) (Q : Matrix (Reg N) (Reg N) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (repeatWord word r))=
      (evaluate Q (TaylorQueryInstructions.compile word))^r := by
  rw [compile_repeatWord]
  exact (repeat_adjoint_word_semantics_cost Q (TaylorQueryInstructions.compile word) r).1

theorem repeatWord_legal {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (hw : TaylorQueryInstructions.Legal word) (r : ℕ) :
    TaylorQueryInstructions.Legal (repeatWord word r) := by
  induction r with
  | zero => intro g hg; cases hg
  | succ r ih =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ih g) (hw g)

/-- Each raw direction and each known tag is replicated, without cancellations. -/
theorem repeatWord_counts {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (r : ℕ) :
    TaylorQueryInstructions.forwardCount (repeatWord word r)=r*TaylorQueryInstructions.forwardCount word ∧
      TaylorQueryInstructions.backwardCount (repeatWord word r)=r*TaylorQueryInstructions.backwardCount word ∧
      TaylorQueryInstructions.gateCount (repeatWord word r)=r*TaylorQueryInstructions.gateCount word := by
  induction r with
  | zero =>
    simp [repeatWord,TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount,TaylorQueryInstructions.gateCount]
  | succ r ih =>
    simp only [repeatWord,TaylorQueryInstructions.forwardCount_append,
      TaylorQueryInstructions.backwardCount_append,TaylorQueryInstructions.gateCount_append,
      ih.1,ih.2.1,ih.2.2,Nat.succ_mul,and_self]

theorem repeatWord_compiled_counts {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N)) (r : ℕ) :
    adjointQueryCount (TaylorQueryInstructions.compile (repeatWord word r))=
        r*adjointQueryCount (TaylorQueryInstructions.compile word) ∧
      adjointGateCount (TaylorQueryInstructions.compile (repeatWord word r))=
        r*adjointGateCount (TaylorQueryInstructions.compile word) := by
  rw [compile_repeatWord]
  exact ⟨(repeat_adjoint_word_semantics_cost (1 : Matrix (Reg N) (Reg N) ℂ)
      (TaylorQueryInstructions.compile word) r).2.1,
    (repeat_adjoint_word_semantics_cost (1 : Matrix (Reg N) (Reg N) ℂ)
      (TaylorQueryInstructions.compile word) r).2.2.1⟩

/-- The physical layout is unchanged for every repetition count. -/
def instructions (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    List (TaylorQueryInstructions.Instruction (extendedWidth (width weights) K a n)) :=
  repeatWord (TaylorCoherentOAA.instructions weights k K a n τ seed) r

/-- The repeated constructor's wire type is this same one-round width;
repetition adds no physical work wires. -/
theorem workspace_count (weights : List ℕ) (K a n : ℕ) :
    extendedWidth (width weights) K a n=
      oldWidth (width weights) K a n+(auxWidth (width weights) K a-1) :=
  TaylorCoherentOAA.workspace_count _ K a n

theorem instructions_legal (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    TaylorQueryInstructions.Legal (instructions weights k K a n r τ seed) :=
  repeatWord_legal _ (TaylorCoherentOAA.instructions_legal weights k K a n τ seed) r

theorem instructions_evaluate (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Extended (width weights) K a n) (Extended (width weights) K a n) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed))=
      (evaluate Q (TaylorQueryInstructions.compile
        (TaylorCoherentOAA.instructions weights k K a n τ seed)))^r :=
  evaluate_repeatWord _ r Q

theorem direction_counts (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    TaylorQueryInstructions.forwardCount (instructions weights k K a n r τ seed)=2*r*K ∧
      TaylorQueryInstructions.backwardCount (instructions weights k K a n r τ seed)=r*K := by
  have hr := repeatWord_counts (TaylorCoherentOAA.instructions weights k K a n τ seed) r
  have hc := TaylorCoherentOAA.direction_counts weights k K a n τ seed
  constructor
  · simpa only [instructions,hc.1,Nat.mul_assoc,Nat.mul_left_comm] using hr.1
  · simpa only [instructions,hc.2] using hr.2.1

/-- G here is the actual one-round OAA known count, including four physical
reflections and the six-tag minus. The repeat costs exactly r*G. -/
theorem compiled_counts (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed))=3*r*K ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed))=
        r*adjointGateCount (TaylorQueryInstructions.compile
          (TaylorCoherentOAA.instructions weights k K a n τ seed)) := by
  have hr := repeatWord_compiled_counts (TaylorCoherentOAA.instructions weights k K a n τ seed) r
  have hc := (TaylorCoherentOAA.compiled_resources weights k K a n τ seed).1
  exact ⟨by simpa only [instructions,hc,Nat.mul_assoc,Nat.mul_left_comm] using hr.1,hr.2⟩

theorem compiled_gate_bound (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed)) ≤
      r*(3*adjointGateCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions weights k K a n τ))+
        4*(2*(K*a)+TaylorZeroReflection.cost (auxWidth (width weights) K a))+6) := by
  rw [(compiled_counts weights k K a n r τ seed).2]
  exact Nat.mul_le_mul_left r (TaylorCoherentOAA.compiled_resources weights k K a n τ seed).2

/-- General rectangular intertwining propagates to powers. There is no
projection/reset inserted between factors. -/
theorem power_intertwining {ι σ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (A : Matrix ι ι ℂ) (B : Matrix σ σ ℂ) (J : Matrix ι σ ℂ)
    (h : A*J=J*B) (r : ℕ) : A^r*J=J*B^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      A^(r+1)*J=(A*A^r)*J := by rw [pow_succ']
      _=A*(A^r*J) := Matrix.mul_assoc _ _ _
      _=A*(J*B^r) := by rw [ih]
      _=(A*J)*B^r := (Matrix.mul_assoc _ _ _).symm
      _=(J*B)*B^r := by rw [h]
      _=J*B^(r+1) := by rw [pow_succ',Matrix.mul_assoc]

/-- Strong complete repeated intertwining, for the same real OAA word and
the same concrete scratch embedding. Old work need not reset after a round. -/
theorem instructions_intertwining (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ) :
    evaluate (source (width weights) K a n Q)
        (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed)) *
      scratchFrame (width weights) K a n =
      scratchFrame (width weights) K a n *
        (coherentOAAOperator
          (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
          (initialFrame weights K a n seed))^r := by
  rw [instructions_evaluate]
  exact power_intertwining _ _ _
    (TaylorCoherentOAA.instructions_intertwining weights k K a n τ seed Q) r

theorem clean_action (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ)
    (χ : Qatlib.Foundations.PureStateMath.QState (Old (width weights) K a n)) :
    evaluate (source (width weights) K a n Q)
        (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed)) *ᵥ
      (scratchFrame (width weights) K a n *ᵥ χ) =
      scratchFrame (width weights) K a n *ᵥ
        ((coherentOAAOperator
          (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
          (initialFrame weights K a n seed))^r *ᵥ χ) := by
  rw [Matrix.mulVec_mulVec,instructions_intertwining,← Matrix.mulVec_mulVec]

/-- Unitarity of the complete evaluated matrix follows from the old-body
encoding. Physical source availability must still be supplied when queries
are executed; body unitarity alone does not certify such availability.
At K=0 no unitarity of an unused Q source is required. -/
theorem unitary_of_encoding (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ)
    (V : Matrix (Reg n) (Reg n) ℂ) (ε : ℝ)
    (henc : BlockEncoding V
      (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
      (initialFrame weights K a n seed) (initialFrame weights K a n seed) 2 ε) :
    evaluate (source (width weights) K a n Q)
      (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed)) ∈
        Matrix.unitaryGroup (Extended (width weights) K a n) ℂ := by
  rw [instructions_evaluate]
  exact pow_mem (TaylorCoherentOAA.amplify_unitary (width weights) K a n seed
    (TaylorActualLCU.instructions weights k K a n τ)
    (TaylorActualLCU.instructions_legal weights k K a n τ) Q henc.unitary) r

/-- Whole coherent repeated output, with no readout or per-round old-work
cleaning. The generic encoding premise is about the actual finite old Taylor
body. It can be supplied by the existing original-input consumers. -/
theorem clean_workspace_error (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ)
    (V : Matrix (Reg n) (Reg n) ℂ) (ε : ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (henc : BlockEncoding V
      (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
      (initialFrame weights K a n seed) (initialFrame weights K a n seed) 2 ε)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width weights) K a n Q)
          (TaylorQueryInstructions.compile (instructions weights k K a n r τ seed)) *ᵥ
          (scratchFrame (width weights) K a n *ᵥ (initialFrame weights K a n seed *ᵥ ψ)) -
        scratchFrame (width weights) K a n *ᵥ
          (initialFrame weights K a n seed *ᵥ ((V^r)*ᵥψ)))‖ ≤
      (r:ℝ)*Real.sqrt (2*coherentOAAError ε)*‖toEuclidean_fromVec ψ‖ := by
  have h := coherent_oaa_repeated_workspace_error V _ (initialFrame weights K a n seed)
    ε hV henc r ψ
  rw [clean_action,← Matrix.mulVec_sub]
  have hn := Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.stateVector_norm (scratchFrame_isometry (width weights) K a n)
    ((coherentOAAOperator
      (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
      (initialFrame weights K a n seed))^r *ᵥ (initialFrame weights K a n seed *ᵥ ψ) -
        initialFrame weights K a n seed *ᵥ ((V^r)*ᵥψ))
  change ‖toEuclidean_fromVec (_ *ᵥ _)‖=‖toEuclidean_fromVec _‖ at hn
  exact hn.le.trans h

end QuantumAlgorithmResearch.DenseHistory.TaylorCoherentRepeat
