module

public import QuantumAlgorithmResearch.QlsParallelDepth.SparsePointWalk
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Foundations.PureStateMath.Qubit
public import Mathlib.Data.Fintype.Pi
public import QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames
public import QuantumAlgorithmResearch.QlsParallelDepth.SpectralPadding

/-!

A known query-key computation, two calls to the same XOR oracle, and
a known XOR into the answer implement a clean reversible point-table call.
The parallel word queries a tensor product of the same paid oracle.
-/

@[expose] public section

open Matrix
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ChargedOracle

open SparsePointWalk

/-- The query preserves its input and exposes separate key, temporary
reply, and caller-owned answer registers. -/
abbrev Tape (A K : Type) (w s : ℕ) := A × K × BitVec w × BitVec s

/-- Load the publicly computed key by a reversible swap with the initial
key, also defining the operation on dirty key-register inputs. -/
def load {A K : Type} [DecidableEq K] {w s : ℕ} (plan : A → K) (initial : K) :
    Tape A K w s → Tape A K w s
  | (a, k, reply, out) => (a, Equiv.swap initial (plan a) k, reply, out)

/-- One physical query uses the current key and XORs into the reply bits. -/
def query {A K : Type} {w s : ℕ} (table : K → BitVec w) : Tape A K w s → Tape A K w s
  | (a, k, reply, out) => (a, k, pointXor table k reply, out)

/-- The reversible local answer update retains the input, key, and
temporary reply. -/
def copy {A K : Type} {w s : ℕ} (finish : A → BitVec w → BitVec s) : Tape A K w s → Tape A K w s
  | (a, k, reply, out) => (a, k, reply, out ^^^ finish a reply)

private theorem load_involutive {A K : Type} [DecidableEq K] {w s : ℕ}
    (plan : A → K) (initial : K) : Function.Involutive (@load A K _ w s plan initial) := by
  rintro ⟨a, k, reply, out⟩
  simp [load, Equiv.swap_apply_self]

private theorem query_involutive {A K : Type} {w s : ℕ} (table : K → BitVec w) :
    Function.Involutive (@query A K w s table) := by
  rintro ⟨a, k, reply, out⟩
  simp [query, pointXor_involutive]

private theorem copy_involutive {A K : Type} {w s : ℕ} (finish : A → BitVec w → BitVec s) :
    Function.Involutive (@copy A K w s finish) := by
  rintro ⟨a, k, reply, out⟩
  simp [copy, BitVec.xor_assoc]

/-- The parallel semantics applies the indicated involution separately
to each lane. It also leaves arbitrary additional entangled work untouched. -/
def lanes {A W : Type} {p : ℕ} (f : A → A) :
    ((Fin p → A) × W) → ((Fin p → A) × W)
  | (xs, work) => (fun i => f (xs i), work)

private theorem lanes_involutive {A W : Type} {p : ℕ} {f : A → A}
    (hf : Function.Involutive f) : Function.Involutive (@lanes A W p f) := by
  rintro ⟨xs, work⟩
  exact Prod.ext (funext fun i => hf (xs i)) rfl

variable {A K W : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
  [Fintype W] [DecidableEq W] {w s p : ℕ}

/-- One query layer consists of disjoint reads of the original oracle,
one per physical lane. -/
def oracle (table : K → BitVec w) :
    Matrix ((Fin p → Tape A K w s) × W) ((Fin p → Tape A K w s) × W) ℂ :=
  permMatrix (lanes (query table))

omit [Fintype A] [Fintype K] [Fintype W] in
/-- In the product basis each query layer is exactly the product of the
single-lane oracle amplitudes and identity on the remaining workspace. -/
theorem oracle_entry (table : K → BitVec w) (x y : (Fin p → Tape A K w s) × W) :
    oracle table x y =
      (if x.2 = y.2 then (1 : ℂ) else 0) *
        ∏ lane, permMatrix (query table) (x.1 lane) (y.1 lane) := by
  by_cases hw : x.2 = y.2
  · by_cases hd : ∀ lane, x.1 lane = query table (y.1 lane)
    · have he : x = lanes (query table) y := Prod.ext (funext hd) hw
      simp [oracle, permMatrix, he, lanes]
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      have he : x ≠ lanes (query table) y := fun e => hj (congrFun (congrArg Prod.fst e) j)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [permMatrix, hj])]
      simp [oracle, permMatrix, he]
  · have he : x ≠ lanes (query table) y := fun e => hw (congrArg Prod.snd e : x.2 = (lanes (query table) y).2)
    simp [oracle, permMatrix, hw, he]

/-- The charged tape performs read, copy, and uncompute. The two reads
are the same original oracle instruction, including on the dummy key. -/
def word (plan : A → K) (initial : K) (finish : A → BitVec w → BitVec s) :
    Circuit ((Fin p → Tape A K w s) × W) :=
  [Step.gate (permMatrix (lanes (load plan initial))), Step.query,
    Step.gate (permMatrix (lanes (copy finish))), Step.query,
    Step.gate (permMatrix (lanes (load plan initial)))]

/-- The executed word has exactly two query layers. All intervening
gates are known unitaries and independent of the oracle. -/
theorem word_resources (plan : A → K) (initial : K) (finish : A → BitVec w → BitVec s) :
    QueryCount (word (p := p) (W := W) plan initial finish) = 2 ∧
      GateCount (word (p := p) (W := W) plan initial finish) = 3 ∧
      IsUnitaryCircuit (word (p := p) (W := W) plan initial finish) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [word, permMatrix_unitary (lanes_involutive (load_involutive plan initial)),
    permMatrix_unitary (lanes_involutive (copy_involutive finish))]

/-- The clean embedding keeps every caller answer bit arbitrary at the
start and preserves the remainder of the algorithm's workspace. -/
def clean (initial : K) (x : (Fin p → A × BitVec s) × W) :
    (Fin p → Tape A K w s) × W :=
  (fun i => ((x.1 i).1, initial, 0, (x.1 i).2), x.2)

/-- The intended simultaneous point queries XOR the actual point
answers into caller registers. -/
def direct (table : K → BitVec w) (plan : A → K) (finish : A → BitVec w → BitVec s)
    (x : (Fin p → A × BitVec s) × W) : (Fin p → A × BitVec s) × W :=
  (fun i => ((x.1 i).1, (x.1 i).2 ^^^ finish (x.1 i).1 (table (plan (x.1 i).1))), x.2)

/-- The two charged query layers implement the intended XOR on every
basis state, uncomputing the key and temporary answer. -/
theorem clean_basis (table : K → BitVec w) (plan : A → K) (initial : K)
    (finish : A → BitVec w → BitVec s) (x : (Fin p → A × BitVec s) × W) :
    Run (oracle table) (word plan initial finish) (Ket (clean (w := w) initial x)) =
      Ket (clean initial (direct table plan finish x)) := by
  simp only [word, run_gate, run_query, run_nil, oracle,
    applyGate_permMatrix_ket (lanes_involutive (load_involutive plan initial)),
    applyGate_permMatrix_ket (lanes_involutive (query_involutive table)),
    applyGate_permMatrix_ket (lanes_involutive (copy_involutive finish))]
  congr 1
  simp [lanes, load, query, copy, clean, direct, pointXor]

private theorem run_sum {J B : Type} [Fintype J] [Fintype B]
    (o : Matrix J J ℂ) (tape : Circuit J) (x : B → QState J) :
    Run o tape (∑ i, x i) = ∑ i, Run o tape (x i) := by
  induction tape generalizing x with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp only [run_gate, run_query, ApplyGate, Matrix.mulVec_sum, ih]

private theorem run_scale {J : Type} [Fintype J]
    (o : Matrix J J ℂ) (tape : Circuit J) (c : ℂ) (x : QState J) :
    Run o tape (c • x) = c • Run o tape x := by
  induction tape generalizing x with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp only [run_gate, run_query, ApplyGate, Matrix.mulVec_smul, ih]

/-- The reduction is coherent for arbitrary superpositions of legal
inputs, arbitrary answer bits, and arbitrary additional workspace. -/
theorem clean_coherent (table : K → BitVec w) (plan : A → K) (initial : K)
    (finish : A → BitVec w → BitVec s) (ψ : QState ((Fin p → A × BitVec s) × W)) :
    Run (oracle table) (word plan initial finish)
        (∑ x, ψ x • Ket (clean (w := w) initial x)) =
      ∑ x, ψ x • Ket (clean initial (direct table plan finish x)) := by
  rw [run_sum]
  simp only [run_scale, clean_basis]

/-- Basis labels of the original matrix-query algorithm. -/
abbrev Original (p s : ℕ) (A W : Type) := (Fin p → A × BitVec s) × W

/-- Basis labels with the extra query-key and reply registers. -/
abbrev Extended (p w s : ℕ) (A K W : Type) := (Fin p → Tape A K w s) × W

/-- The clean basis embedding used for the entire circuit. -/
def cleanEmbedding (initial : K) : Original p s A W ↪ Extended p w s A K W :=
  ⟨clean initial, by
    intro x y h
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (congrArg (fun z : Extended p w s A K W => z.2) h)
    · exact congrArg (fun z : Extended p w s A K W => (z.1 i).1) h
    · exact congrArg (fun z : Extended p w s A K W => (z.1 i).2.2.2) h⟩

/-- Embed a coherent state by zeroing the additional registers. -/
noncomputable def includeState (initial : K) (ψ : QState (Original p s A W)) :
    QState (Extended p w s A K W) :=
  (SpectralPadding.inclusion (cleanEmbedding initial)).mulVec ψ

omit [Fintype K] in
theorem includeState_sum (initial : K) (ψ : QState (Original p s A W)) :
    includeState (w := w) initial ψ = ∑ x, ψ x • Ket (clean initial x) := by
  ext y
  simp only [includeState, Matrix.mulVec, dotProduct, SpectralPadding.inclusion, Matrix.of_apply,
    Finset.sum_apply, Ket, cleanEmbedding, Function.Embedding.coeFn_mk, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The usual p-lane sparse oracle with private work excluded. -/
def directOracle (table : K → BitVec w) (plan : A → K) (finish : A → BitVec w → BitVec s) :
    Matrix (Original p s A W) (Original p s A W) ℂ :=
  permMatrix (direct table plan finish)

omit [Fintype A] [Fintype K] [Fintype W] [DecidableEq A] [DecidableEq K] [DecidableEq W] in
private theorem direct_involutive (table : K → BitVec w) (plan : A → K)
    (finish : A → BitVec w → BitVec s) :
    Function.Involutive (@direct A K W w s p table plan finish) := by
  intro x
  refine Prod.ext (funext fun i => Prod.ext rfl ?_) rfl
  simp [direct, BitVec.xor_assoc]

/-- The original and charged parallel query layers are unitary. -/
theorem oracles_unitary (table : K → BitVec w) (plan : A → K) (finish : A → BitVec w → BitVec s) :
    directOracle (p := p) (W := W) table plan finish ∈ Matrix.unitaryGroup _ ℂ ∧
      oracle (A := A) (p := p) (s := s) (W := W) table ∈ Matrix.unitaryGroup _ ℂ :=
  ⟨permMatrix_unitary (direct_involutive table plan finish),
    permMatrix_unitary (lanes_involutive (query_involutive table))⟩

/-- The compiler retains local gates as clean-subspace extensions and
replaces each query with the same read-copy-unread subroutine. -/
noncomputable def compile (plan : A → K) (initial : K) (finish : A → BitVec w → BitVec s) :
    Circuit (Original p s A W) → Circuit (Extended p w s A K W)
  | [] => []
  | .gate gate :: tail =>
    .gate (SpectralPadding.extend (SpectralPadding.inclusion (cleanEmbedding initial)) gate) ::
      compile plan initial finish tail
  | .query :: tail => word plan initial finish ++ compile plan initial finish tail

/-- The compiled circuit has exactly twice the original rounds at the
same parallel width, using only oracle-independent interleaving gates. -/
theorem compile_resources (plan : A → K) (initial : K) (finish : A → BitVec w → BitVec s)
    (c : Circuit (Original p s A W)) :
    QueryCount (compile plan initial finish c) = 2 * QueryCount c ∧
      (IsUnitaryCircuit c → IsUnitaryCircuit (compile plan initial finish c)) := by
  obtain ⟨hcount, _, hword⟩ := word_resources (p := p) (W := W) plan initial finish
  induction c with
  | nil => simp [compile]
  | cons op tail ih =>
    cases op with
    | gate U =>
      refine ⟨ih.1, ?_⟩
      rw [isUnitaryCircuit_gate, compile, isUnitaryCircuit_gate]
      exact fun h => ⟨SpectralPadding.extend_unitary _ _
        (SpectralPadding.inclusion_gram (cleanEmbedding initial)) h.1, ih.2 h.2⟩
    | query =>
      refine ⟨?_, ?_⟩
      · simp only [compile, queryCount_append, hcount, ih.1, queryCount_query]
        omega
      · simpa [compile, hword] using ih.2

/-- Compiling the full circuit preserves its coherent output in the
clean embedding, for every input vector and oracle. -/
theorem compile_correct (table : K → BitVec w) (plan : A → K) (initial : K)
    (finish : A → BitVec w → BitVec s) (c : Circuit (Original p s A W))
    (ψ : QState (Original p s A W)) :
    Run (oracle table) (compile plan initial finish c) (includeState (w := w) initial ψ) =
      includeState initial (Run (directOracle table plan finish) c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | gate U =>
      rw [compile, run_gate, run_gate, ← ih]
      congr 1
      unfold ApplyGate includeState
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, SpectralPadding.extend_intertwines _
        _ (SpectralPadding.inclusion_gram (cleanEmbedding initial))]
    | query =>
      rw [compile, run_append, run_query, ← ih]
      congr 1
      rw [includeState_sum, clean_coherent]
      have hlin := run_sum (directOracle (p := p) (W := W) table plan finish)
        [Step.query] (fun x => ψ x • Ket x)
      simp only [run_query, run_nil] at hlin
      have hs := congrArg (ApplyGate (directOracle table plan finish)) (state_ket_expansion ψ)
      rw [hs, hlin, includeState, Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hm : ApplyGate (directOracle table plan finish) (ψ x • Ket x) =
          ψ x • Ket (direct table plan finish x) := by
        change (directOracle table plan finish).mulVec (ψ x • Ket x) = _
        rw [Matrix.mulVec_smul]
        congr 1
        exact applyGate_permMatrix_ket (direct_involutive table plan finish) x
      rw [hm, Matrix.mulVec_smul]
      congr 1
      have hx := includeState_sum (w := w) initial (Ket (direct table plan finish x))
      rw [includeState] at hx
      rw [hx]
      rw [Finset.sum_eq_single (direct table plan finish x)]
      · simp [Ket]
      · intro i _ hi
        simp [Ket, hi]
      · simp

omit [Fintype K] in
/-- Each clean basis amplitude is preserved by the embedding. -/
theorem includeState_clean (initial : K) (ψ : QState (Original p s A W))
    (x : Original p s A W) :
    includeState (w := w) initial ψ (clean initial x) = ψ x := by
  rw [includeState_sum, Finset.sum_apply, Fintype.sum_eq_single x]
  · simp [Ket]
  · intro i hi
    have hn : clean (w := w) initial x ≠ clean initial i :=
      fun e => hi ((cleanEmbedding (p := p) (w := w) initial).injective e).symm
    simp [Qatlib.Foundations.PureStateMath.Ket, hn]

omit [Fintype K] in
/-- The other basis amplitudes of an embedded state vanish. -/
theorem includeState_outside (initial : K) (ψ : QState (Original p s A W))
    (z : Extended p w s A K W) (h : ∀ x, z ≠ clean initial x) :
    includeState initial ψ z = 0 := by
  rw [includeState_sum, Finset.sum_apply]
  simp [Qatlib.Foundations.PureStateMath.Ket, h]

/-- The clean embedding preserves normalization even for entangled
caller states. -/
theorem includeState_normalized (initial : K) (ψ : QState (Original p s A W))
    (hψ : Normalized ψ) : Normalized (includeState (w := w) initial ψ) := by
  unfold Normalized at *
  let e : Original p s A W ↪ Extended p w s A K W := cleanEmbedding initial
  calc
    _ = ∑ z ∈ Finset.univ.map e, ‖includeState initial ψ z‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      have hn (x : Original p s A W) : z ≠ clean (w := w) initial x := by
        intro h
        exact hz (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, h.symm⟩)
      rw [includeState_outside initial ψ z hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∑ x, ‖ψ x‖ ^ 2 := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      change ‖includeState initial ψ (clean (w := w) initial x)‖ ^ 2 = ‖ψ x‖ ^ 2
      rw [includeState_clean]
    _ = 1 := hψ

end QuantumAlgorithmResearch.QlsParallelDepth.ChargedOracle
