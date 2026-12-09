import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordUpdate
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Canonical states for the actual scored scan. The pending list uses the
original enumeration tokens, and the incumbent cache is the original score.
The iteration lemma identifies the original full scan; it does not construct
an initializer, an iteration count or a physical loop. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState

structure State (k : ℕ) where
  incumbent : PellRationalSelection.Index k
  pending : List (PellRationalSelection.Index k)

def pendingWord {k : ℕ} (xs : List (PellRationalSelection.Index k)) : Bits :=
  xs.flatMap PaidPellIndexEnumeration.encodeIndex

def record (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) : Bits :=
  PaidScoredRecordSelection.record (PaidScoredRecordUpdate.indexedInput k A i)
    (RedundantPellSelection.scores k A i)

def encode (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) : Bits :=
  framed (MatrixCodec.encode A) ++ (natBits k ++ (record k A s.incumbent ++ pendingWord s.pending))

def step (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) : State k :=
  match s.pending with
  | [] => s
  | cur :: tail => ⟨RedundantOrder.scanStep (RedundantPellSelection.scores k A) s.incumbent cur, tail⟩

def initial (k : ℕ) : State k := ⟨PellRationalSelection.initial k, PellRationalSelection.indices k⟩

theorem pending_nil (k : ℕ) : pendingWord ([] : List (PellRationalSelection.Index k)) = [] := rfl

theorem pending_cons {k : ℕ} (cur : PellRationalSelection.Index k) (tail : List (PellRationalSelection.Index k)) :
    pendingWord (cur :: tail) = PaidPellIndexEnumeration.encodeIndex cur ++ pendingWord tail := rfl

theorem step_nil (k : ℕ) (A : MatrixCodec.Matrix) (inc : PellRationalSelection.Index k) :
    step k A ⟨inc, []⟩ = ⟨inc, []⟩ := rfl

theorem step_cons (k : ℕ) (A : MatrixCodec.Matrix) (inc cur : PellRationalSelection.Index k)
    (tail : List (PellRationalSelection.Index k)) :
    step k A ⟨inc, cur :: tail⟩ =
      ⟨RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur, tail⟩ := rfl

theorem pending_length_step (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) :
    (step k A s).pending.length = s.pending.length - 1 := by
  rcases s with ⟨inc, pending⟩
  cases pending <;> simp [step]

theorem iterate_complete (k : ℕ) (A : MatrixCodec.Matrix) (inc : PellRationalSelection.Index k)
    (pending : List (PellRationalSelection.Index k)) :
    (step k A)^[pending.length] ⟨inc, pending⟩ =
      ⟨RedundantOrder.scan (RedundantPellSelection.scores k A) inc pending, []⟩ := by
  induction pending generalizing inc with
  | nil => rfl
  | cons cur tail ih =>
      simpa only [List.length_cons, Function.iterate_succ_apply, step,
        RedundantOrder.scanStep, RedundantOrder.scan] using
        ih (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur)

theorem initial_iteration (k : ℕ) (A : MatrixCodec.Matrix) :
    (step k A)^[2 * (PellGateParameters.denominator k)^3] (initial k) =
      ⟨RedundantPellSelection.selected k A, []⟩ := by
  rw [← PellRationalSelection.indices_length k]
  exact iterate_complete k A (PellRationalSelection.initial k) (PellRationalSelection.indices k)


def inputWidth (A q : ℕ) : ℕ := A + PaidIndexedSignedMatrix.width q

def recordWidth (A q : ℕ) : ℕ :=
  3 * inputWidth A q + 1 + IndexedScoreResources.outputWidth (inputWidth A q) q

def stateWidth (A K pending q : ℕ) : ℕ := 3*A+1+K+recordWidth A q+pending

theorem indexed_input_length (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :
    (PaidScoredRecordUpdate.indexedInput k A i).length ≤
      inputWidth (MatrixCodec.encode A).length (PellGateParameters.denominator k) := by
  rcases i with ⟨triple,b⟩
  have h := (PaidIndexedSignedMatrix.codec_lengths k triple b).1
  change (MatrixCodec.encode A ++ PaidIndexedSignedMatrix.input b k triple.1 triple.2.1 triple.2.2).length ≤ _
  simpa only [inputWidth,List.length_append] using Nat.add_le_add_left h (MatrixCodec.encode A).length

theorem record_length (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :
    (record k A i).length ≤ recordWidth (MatrixCodec.encode A).length (PellGateParameters.denominator k) := by
  rcases i with ⟨triple,b⟩
  have hi := indexed_input_length k A (triple,b)
  have hs := PaidRetainedIndexedScore.score_length A k triple b
  have hf := PaidFramedPairPack.framed_length_bound (PaidScoredRecordUpdate.indexedInput k A (triple,b))
  change (RedundantGridTable.encode (RedundantPellSelection.scores k A (triple,b))).length ≤
    IndexedScoreResources.outputWidth (PaidScoredRecordUpdate.indexedInput k A (triple,b)).length
      (PellGateParameters.denominator k) at hs
  have hm : IndexedScoreResources.outputWidth (PaidScoredRecordUpdate.indexedInput k A (triple,b)).length
      (PellGateParameters.denominator k) ≤
      IndexedScoreResources.outputWidth (inputWidth (MatrixCodec.encode A).length (PellGateParameters.denominator k))
        (PellGateParameters.denominator k) := by
    unfold IndexedScoreResources.outputWidth
    omega
  have hh := hs.trans hm
  unfold record PaidScoredRecordSelection.record
  rw [List.length_append]
  unfold recordWidth
  omega

theorem encode_length (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) :
    (encode k A s).length ≤ stateWidth (MatrixCodec.encode A).length (natBits k).length
      (pendingWord s.pending).length (PellGateParameters.denominator k) := by
  have hr := record_length k A s.incumbent
  have hf := PaidFramedPairPack.framed_length_bound (MatrixCodec.encode A)
  simp only [encode,List.length_append]
  unfold stateWidth
  omega

theorem pending_word_length_step (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) :
    (pendingWord (step k A s).pending).length ≤ (pendingWord s.pending).length := by
  rcases s with ⟨inc, pending⟩
  cases pending with
  | nil => exact Nat.le_refl _
  | cons cur tail =>
      change (pendingWord tail).length ≤ (PaidPellIndexEnumeration.encodeIndex cur ++ pendingWord tail).length
      simp only [List.length_append]
      omega

theorem pending_word_length_iterates (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) (n : ℕ) :
    (pendingWord (((step k A)^[n]) s).pending).length ≤ (pendingWord s.pending).length := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (step k A s)).trans (pending_word_length_step k A s)

/-- The state width is uniformly bounded over the entire trajectory, rather
than repeatedly substituting a growing one-step bound. -/
theorem encode_length_iterates (k : ℕ) (A : MatrixCodec.Matrix) (s : State k) (n : ℕ) :
    (encode k A (((step k A)^[n]) s)).length ≤
      stateWidth (MatrixCodec.encode A).length (natBits k).length (pendingWord s.pending).length
        (PellGateParameters.denominator k) := by
  have h := encode_length k A (((step k A)^[n]) s)
  have hp := pending_word_length_iterates k A s n
  unfold stateWidth at h ⊢
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
