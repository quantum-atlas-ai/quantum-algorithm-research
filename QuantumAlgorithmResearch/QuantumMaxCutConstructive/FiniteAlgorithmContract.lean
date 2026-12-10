import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SimpleGraphProjectorGeometry
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WeightedProjectorMatchingBound
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# A complete finite algorithm target for the original graph-input problem

This module defines a target proposition, not a proof of that target. One
finite TM0 producer, chosen before the graph and random seed, must actually
write the bit string decoded into the executed fixed-gate word. Its input is
only the graph encoding and fair bits: no SDP solution, answer plan, matching,
reference state, or gate approximation certificate is supplied to the machine.

The output parser rejects unknown opcodes, out-of-range wires, same-wire CNOT,
nonzero reserved fields, malformed canonical naturals, and trailing bits. Its
encoding round trip and injectivity are proved below. Parsing is not declared
free: `DecoderPolynomialTime` is an additional conclusion that must be proved
as part of `CompleteFiniteAlgorithmClaim`, on the actual bit-machine model.

The final energy comparison is against every physical reference density,
quantified after the producer output. That density cannot affect the machine
or its output. The finite-dimensional maximum-eigenstate bridge below makes
this equivalent to comparison with the literal spectral optimum of the statement.
No solver, coupling, circuit-closeness, or self-reported cost hypothesis is
hidden in a final-theorem input record.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Qatlib Matrix

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract

/-- Explicit unweighted simple graph, including all isolated vertices. -/
structure GraphInput where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symmetric : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

/-- Unary vertex count followed by the full adjacency matrix. The size is
at least the number of output qubits, even for an edgeless graph. -/
def graphBits (G : GraphInput) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  List.replicate G.n true ++ [false] ++
    (List.finRange G.n).flatMap (fun i => (List.finRange G.n).map (G.adj i))

theorem vertex_count_le_graphBits_length (G : GraphInput) :
    G.n ≤ (graphBits G).length := by
  simp only [graphBits, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Every undirected edge appears once, with its smaller endpoint first. -/
abbrev GraphInput.Edge (G : GraphInput) :=
  {p : Fin G.n × Fin G.n // p.1 < p.2 ∧ G.adj p.1 p.2 = true}

/-- The actual statement-normalized Hamiltonian, not an independent score array. -/
noncomputable def graphHamiltonian (G : GraphInput) :
    Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ :=
  globalGraphHamiltonian (fun _ : G.Edge => (1 : ℝ))
    (fun e : G.Edge => e.val.1) (fun e : G.Edge => e.val.2)

theorem edge_endpoints_ne (G : GraphInput) (e : G.Edge) : e.val.1 ≠ e.val.2 :=
  ne_of_lt e.property.1

/-! ## Canonical, rejecting fixed-word serialization -/

def opcodeNumber : OneQubitOpcode → ℕ
  | .ry => 0
  | .ryInv => 1
  | .rz => 2
  | .rzInv => 3
  | .h => 4
  | .x => 5
  | .z => 6

def decodeOpcode : ℕ → Option OneQubitOpcode
  | 0 => some .ry
  | 1 => some .ryInv
  | 2 => some .rz
  | 3 => some .rzInv
  | 4 => some .h
  | 5 => some .x
  | 6 => some .z
  | _ => none

@[simp] theorem decodeOpcode_opcodeNumber (g : OneQubitOpcode) :
    decodeOpcode (opcodeNumber g) = some g := by
  cases g <;> rfl

/-- All records have three natural fields. A one-qubit record has reserved
third field zero; tag seven denotes a CNOT with two distinct wire fields. -/
abbrev RawGate := ℕ × ℕ × ℕ

def rawGateCodec : PrefixCodec RawGate := natCodec.prod (natCodec.prod natCodec)

def rawWordCodec : PrefixCodec (List RawGate) := rawGateCodec.list

def rawGate {n : ℕ} : LocalGate n → RawGate
  | .inl (g, i) => (opcodeNumber g, i.val, 0)
  | .inr p => (7, p.val.1.val, p.val.2.val)

def decodeRawGate (n : ℕ) (record : RawGate) : Option (LocalGate n) :=
  let tag := record.1
  let first := record.2.1
  let second := record.2.2
  if hfirst : first < n then
    match decodeOpcode tag with
    | some g =>
      if second = 0 then some (.inl (g, ⟨first, hfirst⟩)) else none
    | none =>
      if tag = 7 then
        if hsecond : second < n then
          if hne : first ≠ second then
            some (.inr ⟨(⟨first, hfirst⟩, ⟨second, hsecond⟩), by
              intro h
              exact hne (congrArg Fin.val h)⟩)
          else none
        else none
      else none
  else none

@[simp] theorem decodeRawGate_rawGate {n : ℕ} (g : LocalGate n) :
    decodeRawGate n (rawGate g) = some g := by
  cases g with
  | inl p =>
    rcases p with ⟨g, i⟩
    cases g <;> simp [decodeRawGate, rawGate, opcodeNumber, decodeOpcode, i.isLt]
  | inr p =>
    rcases p with ⟨⟨i, j⟩, hne⟩
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp [decodeRawGate, rawGate, decodeOpcode, i.isLt, j.isLt, hval]

def decodeRawWord (n : ℕ) : List RawGate → Option (List (LocalGate n))
  | [] => some []
  | g :: gs => do
    let first ← decodeRawGate n g
    let rest ← decodeRawWord n gs
    pure (first :: rest)

@[simp] theorem decodeRawWord_map_rawGate {n : ℕ} (word : List (LocalGate n)) :
    decodeRawWord n (word.map rawGate) = some word := by
  induction word with
  | nil => rfl
  | cons g gs ih => simp [decodeRawWord, ih]

/-- Reuse the Frozen canonical natural/list codec rather than an unverified
custom byte encoding. Width is supplied by the original graph, not this word. -/
def wordBits {n : ℕ} (word : List (LocalGate n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  rawWordCodec.encode (word.map rawGate)

/-- Total rejecting parser. It consumes the entire output tape, including
the canonical list length and all three fields of every record. -/
def decodeWord (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Option (List (LocalGate n)) := do
  let (records, tail) ← rawWordCodec.parse input
  if tail = [] then decodeRawWord n records else none

theorem decodeWord_wordBits {n : ℕ} (word : List (LocalGate n)) :
    decodeWord n (wordBits word) = some word := by
  have hp : rawWordCodec.parse (wordBits word) = some (word.map rawGate, []) := by
    simpa only [wordBits, List.append_nil] using
      rawWordCodec.complete (word.map rawGate) []
  simp [decodeWord, hp]

theorem wordBits_injective (n : ℕ) : Function.Injective (@wordBits n) := by
  intro first second h
  have hh := congrArg (decodeWord n) h
  rw [decodeWord_wordBits, decodeWord_wordBits] at hh
  exact Option.some.inj hh

theorem decodeWord_rejects_trailing {n : ℕ} (word : List (LocalGate n))
    (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (hne : tail ≠ []) :
    decodeWord n (wordBits word ++ tail) = none := by
  have hp : rawWordCodec.parse (wordBits word ++ tail) =
      some (word.map rawGate, tail) := rawWordCodec.complete _ _
  simp [decodeWord, hp, hne]

/-- The default is only a total semantic convention. The final claim requires
successful decoding on every seed, so rejection cannot silently become output. -/
def decodedWord (n : ℕ) (output : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : List (LocalGate n) :=
  (decodeWord n output).getD []

/-! ## Paid decoding and one uniform producer -/

/-- The decoder receives a paid unary width and the actual producer tape. -/
def decoderInput (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  List.replicate n true ++ [false] ++ input

/-- An explicit accept/reject bit is emitted; accepted words are canonicalized. -/
def decoderOutput (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  match decodeWord n input with
  | none => [false]
  | some word => true :: wordBits word

/-- A required result about the concrete parser, not a supplied complexity
certificate. The same finite machine must implement it for every input,
including malformed words. No theorem asserting this proposition is supplied
here. Its eventual proof pays the output scan and all natural-number parsing. -/
def DecoderPolynomialTime : Prop :=
  ∃ (q c d : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
    0 < c ∧ ∀ (n : ℕ) (input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits),
      let budget := c * (n + input.length + 1) ^ d
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (decoderInput n input) (decoderOutput n input) budget budget

/-- Actual energy of the fixed-gate word obtained from the same written bits. -/
noncomputable def outputEnergy (G : GraphInput) (output : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : ℝ :=
  (Matrix.trace (graphHamiltonian G * executeDensity (decodedWord G.n output))).re

/-- Complete target, still unproved. The producer's machine and polynomial
coefficients are uniform over all graphs and all fair seeds. All classical
preprocessing must happen in its real run; a seed cannot contain an answer.

The decoder is separately paid by `DecoderPolynomialTime`. Since `n ≤ L` and
the produced tape has length at most `T`, its additional bound is at most a
fixed polynomial in `L + T + 1`. Composition therefore preserves polynomial
bit cost; no constant-time parsing is asserted. The actual quantum gate
count is the decoded word's length, whose bound is another conclusion.

The reference density is quantified only after the actual output tapes and
cannot influence either machine. The maximum-eigenstate bridge below does
not supply a producer or a proof that this target is inhabited. -/
def CompleteFiniteAlgorithmClaim : Prop :=
  DecoderPolynomialTime ∧
  ∃ (q cB dB cT dT : ℕ)
    (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
    0 < cB ∧ 0 < cT ∧
    ∀ G : GraphInput,
      let L := (graphBits G).length
      let B := cB * (L + 1) ^ dB
      let T := cT * (L + 1) ^ dT
      ∃ output : (Fin B → Bool) → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits,
        (∀ seed : Fin B → Bool,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (graphBits G ++ List.ofFn seed) (output seed) T T ∧
          (output seed).length ≤ T ∧
          (decodeWord G.n (output seed)).isSome = true ∧
          (decodedWord G.n (output seed)).length ≤ T) ∧
        ∀ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
          ρ.PosSemidef → Matrix.trace ρ = 1 →
          finiteRatio * (Matrix.trace (graphHamiltonian G * ρ)).re ≤
            (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool, outputEnergy G (output seed)

/-! ## The original spectral optimum, including the zero-qubit graph -/

/-- The norm is explicitly that of the Euclidean continuous linear map,
never the default norm on a matrix regarded as a function of its entries.
Since the actual graph Hamiltonian is PSD, this is its largest eigenvalue. -/
noncomputable def graphOptimum (G : GraphInput) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin G.n → Fin 2) (𝕜 := ℂ) (graphHamiltonian G)‖

theorem graphHamiltonian_posSemidef (G : GraphInput) :
    (graphHamiltonian G).PosSemidef := by
  classical
  simp only [graphHamiltonian, globalGraphHamiltonian, Complex.ofReal_one, one_smul]
  exact Matrix.posSemidef_sum Finset.univ fun e _ =>
    SimpleGraphProjectorGeometry.singletProjector_posSemidef _ _ (edge_endpoints_ne G e)

/-- Every physical density is bounded by the same original-Hamiltonian
spectral optimum. The comparison keeps the explicitly fixed Euclidean
operator norm throughout. -/
theorem density_energy_le_graphOptimum (G : GraphInput)
    (ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    (Matrix.trace (graphHamiltonian G * ρ)).re ≤ graphOptimum G := by
  classical
  have htn : Matrix.traceNorm ρ = 1 := by
    simpa only [ht, RCLike.ofReal_re, RCLike.one_re] using
      congrArg (RCLike.re (K := ℂ)) (Matrix.PosSemidef.traceNorm_eq_trace hρ)
  unfold graphOptimum
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  calc
    _ ≤ |(Matrix.trace (graphHamiltonian G * ρ)).re| := le_abs_self _
    _ ≤ ‖Matrix.trace (graphHamiltonian G * ρ)‖ := Complex.abs_re_le_norm _
    _ ≤ Matrix.traceNorm (graphHamiltonian G * ρ) := Matrix.abs_trace_le_traceNorm _
    _ ≤ _ := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = _ := by rw [htn, mul_one]

/-- A physical pure density attains the spectral optimum. No nonempty-vertex
premise is needed: for zero qubits the computational-basis type is a singleton. -/
theorem exists_density_attaining_graphOptimum (G : GraphInput) :
    ∃ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (Matrix.trace (graphHamiltonian G * ρ)).re = graphOptimum G := by
  classical
  obtain ⟨ψ, hnorm, heigen⟩ :=
    WeightedProjectorMatchingBound.exists_unit_top_eigenvector (graphHamiltonian_posSemidef G)
  let v : Qatlib.Foundations.PureStateMath.QState (Fin G.n → Fin 2) := ⇑ψ
  have hv : Qatlib.Foundations.PureStateMath.Normalized v := (normalized_iff_norm_toEuclidean_fromVec v).mpr hnorm
  have he : graphHamiltonian G *ᵥ v = (graphOptimum G : ℂ) • v := by
    exact congrArg (fun x : EuclideanSpace ℂ (Fin G.n → Fin 2) => ⇑x) heigen
  refine ⟨outerProduct v, (outerProduct_density hv).1, (outerProduct_density hv).2, ?_⟩
  have htrace : Matrix.trace (graphHamiltonian G * outerProduct v) =
      Qatlib.Foundations.PureStateMath.Inner v (graphHamiltonian G *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct, Matrix.of_apply,
      Qatlib.Foundations.PureStateMath.Inner, dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [htrace, he, Qatlib.Foundations.PureStateMath.Inner, dotProduct_smul]
  change ((graphOptimum G : ℂ) * Qatlib.Foundations.PureStateMath.Inner v v).re = graphOptimum G
  rw [(normalized_iff_inner_self v).mp hv, mul_one, Complex.ofReal_re]

/-- The reference-state formulation is exactly the desired OPT formulation;
the scalar on the right can be the actual finite fair-bit output average. -/
theorem reference_energy_bound_iff_graphOptimum (G : GraphInput) (expectedEnergy : ℝ) :
    (∀ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      finiteRatio * (Matrix.trace (graphHamiltonian G * ρ)).re ≤ expectedEnergy) ↔
    finiteRatio * graphOptimum G ≤ expectedEnergy := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, ht, he⟩ := exists_density_attaining_graphOptimum G
    simpa only [he] using h ρ hρ ht
  · intro h ρ hρ ht
    exact (mul_le_mul_of_nonneg_left (density_energy_le_graphOptimum G ρ hρ ht)
      (by norm_num [finiteRatio])).trans h

/-- The bridge uses exactly the same actual output tapes and fixed-gate
execution as the target, with the literal uniform fair-bit denominator. -/
theorem finite_output_energy_bound_iff_graphOptimum
    (G : GraphInput) (B : ℕ) (output : (Fin B → Bool) → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (∀ ρ : Matrix (Fin G.n → Fin 2) (Fin G.n → Fin 2) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      finiteRatio * (Matrix.trace (graphHamiltonian G * ρ)).re ≤
        (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool, outputEnergy G (output seed)) ↔
    finiteRatio * graphOptimum G ≤
      (2 ^ B : ℝ)⁻¹ * ∑ seed : Fin B → Bool, outputEnergy G (output seed) :=
  reference_energy_bound_iff_graphOptimum G _

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
