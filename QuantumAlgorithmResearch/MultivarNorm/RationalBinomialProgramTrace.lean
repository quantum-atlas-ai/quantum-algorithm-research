module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketInputBounds
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRoot

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Shared target generation with actual square-root traces

All six roots supply the returned target. Iteration counts and digital payload
are distinguished from the bit cost of arithmetic primitives and runtime memory.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem lower_eq (q : ℚ) (N : ℕ) :
    (binomialSqrtDownTraced q N).1 = rationalBinomialSqrtDown q N :=
  binomial_binary_sqrt_down q N

private theorem upper_eq (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperTraced c ε).1 = rationalBinomialComplexUpper c ε := by
  simp only [binomialComplexUpperTraced,lower_eq]
  rfl

private theorem packet_eq (c : ℚ × ℚ) (N : ℕ) :
    (binomialRationalPacketTraced c N).1 = binomialRationalPacket c N :=
  (binomial_integer_packet_binary _ _ _ _).1

private theorem program_eq (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (binomialProgramPacketTraced t d u η).1 = binomialProgramPacket t d u η := by
  simp only [binomialProgramPacketTraced,packet_eq]
  rfl

/-- Explicitly shared source roots and scalar roots supply the original complete record. -/
theorem binomial_target_packet_traced (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketTraced d z τ η).1 = binomialTargetPacket d z τ η ∧
    (binomialTargetPacketTraced d z τ η).2.length = 6 := by
  constructor
  · simp only [binomialTargetPacketTraced,upper_eq,lower_eq,program_eq]
    rfl
  · simp only [binomialTargetPacketTraced,binomialProgramPacketTraced,
      List.length_append,List.length_cons,List.length_nil]

private theorem size_product (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem grid_input_size (q : ℚ) (N : ℕ) (hq : q ≤ 1) :
    (⌊q*(N : ℚ)^2⌋₊).size ≤ 2*N.size := by
  have hv : q*(N : ℚ)^2 ≤ ((N*N : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul,pow_two,one_mul] using
      mul_le_mul_of_nonneg_right hq (sq_nonneg (N : ℚ))
  have hm : ⌊q*(N : ℚ)^2⌋₊ ≤ N*N := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono hv
  have hs := (Nat.size_le_size hm).trans (size_product N N)
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem lower_bound (q : ℚ) (N : ℕ) (hq : q ≤ 1) :
    (binomialSqrtDownTraced q N).2.length ≤ 2*N.size ∧
    ∀ t ∈ (binomialSqrtDownTraced q N).2,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 2*N.size+1 ∧
      t.candidate.size ≤ 2*N.size+1 ∧ t.square.size ≤ 4*N.size+1 := by
  have h := binomial_binary_sqrt ⌊q*(N : ℚ)^2⌋₊
  have hw := grid_input_size q N hq
  refine ⟨h.2.1.le.trans hw,?_⟩
  intro t ht
  obtain ⟨he,hb,hc,hs⟩ := h.2.2 t ht
  exact ⟨he,by omega,by omega,by omega⟩

private theorem upper_bound (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperTraced c ε).2.length ≤ 2*(rationalBinomialGrid ε).size ∧
    ∀ t ∈ (binomialComplexUpperTraced c ε).2,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 2*(rationalBinomialGrid ε).size+1 ∧
      t.candidate.size ≤ 2*(rationalBinomialGrid ε).size+1 ∧
      t.square.size ≤ 4*(rationalBinomialGrid ε).size+1 := by
  have hq : rationalBinomialComplexSquare c/(rationalBinomialComplexSize c)^2 ≤ 1 := by
    by_cases hs : rationalBinomialComplexSize c = 0
    · simp [hs]
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hs)).2
      simpa only [one_mul] using (rational_binomial_complex_size_bounds c).2.1
  exact lower_bound _ _ hq

private theorem packet_bound (c : ℚ × ℚ) (N : ℕ) :
    (binomialRationalPacketTraced c N).2.length ≤ 2*N.size ∧
    ∀ t ∈ (binomialRationalPacketTraced c N).2,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 2*N.size+1 ∧
      t.candidate.size ≤ 2*N.size+1 ∧ t.square.size ≤ 4*N.size+1 := by
  let v := binomialCommonInput (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den)
  have hq : 1-rationalBinomialComplexSquare v ≤ 1 := by
    have h : 0 ≤ rationalBinomialComplexSquare v := by
      unfold rationalBinomialComplexSquare
      positivity
    linarith
  exact lower_bound _ _ hq

private theorem payload_bound (xs : List BinomialSqrtTrial) (B : ℕ)
    (h : ∀ t ∈ xs, t.bits ≤ B) : (xs.map BinomialSqrtTrial.bits).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := h t (by simp)
    have hx := ih (fun u hu => h u (by simp [hu]))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using
      Nat.add_le_add ht hx

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem traces_payload_bound (traces : List (List BinomialSqrtTrial)) (B : ℕ)
    (h : ∀ xs ∈ traces, ∀ t ∈ xs, t.bits ≤ B) :
    binomialTraceBits traces ≤ binomialTraceSteps traces*B := by
  induction traces with
  | nil => simp [binomialTraceBits,binomialTraceSteps]
  | cons xs traces ih =>
    have hx := payload_bound xs B (h xs (by simp))
    have ht := ih (fun ys hy => h ys (by simp [hy]))
    simpa only [binomialTraceBits,binomialTraceSteps,List.map_cons,List.sum_cons,Nat.add_mul] using
      Nat.add_le_add hx ht

/-- The complete executed root trace is linear in input bits; its digital payload is quadratic.
Arithmetic primitive time, floor/gcd/reduction and runtime memory are not asserted. -/
theorem binomial_target_trace_bounds (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let traces := (binomialTargetPacketTraced d z τ η).2
    binomialTraceSteps traces ≤ 6*((rationalBinomialGrid (rationalBinomialComplexSlack τ)).size+
      (binomialScalarPrecisionGrid η).size) ∧
    binomialTraceSteps traces ≤ 126+36*L ∧
    (∀ xs ∈ traces, ∀ t ∈ xs,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 33+8*L ∧
      t.candidate.size ≤ 33+8*L ∧ t.square.size ≤ 65+16*L) ∧
    binomialTraceBits traces ≤ (126+36*L)*(131+32*L) := by
  let L := binomialTargetInputBits d z τ η
  let ε := rationalBinomialComplexSlack τ
  let N := rationalBinomialGrid ε
  let M := binomialScalarPrecisionGrid η
  let D := binomialComplexUpperTraced d ε
  let Z := binomialComplexUpperTraced z ε
  let β := rationalBinomialScale D.1 Z.1 ε
  let T := binomialSqrtDownTraced (1-|D.1|/β) N
  let u : ℚ × ℚ := (z.1/(2*β*T.1^2),z.2/(2*β*T.1^2))
  let δ : ℚ × ℚ := (d.1/β,d.2/β)
  let U := binomialRationalPacketTraced u M
  let A := binomialRationalPacketTraced (binomialRationalCoupling T.1 δ) M
  let R := binomialRationalPacketTraced (T.1,0) M
  let traces := (binomialTargetPacketTraced d z τ η).2
  have he : traces = [D.2,Z.2,T.2,U.2,A.2,R.2] := rfl
  have hN : N.size ≤ 16+4*L := (binomial_source_height_bits d z τ η).2.1
  have hM : M.size ≤ 5+2*L := binomial_precision_grid_input_bits d z τ η
  have hβeq : β = rationalBinomialComplexScale d z τ := by
    dsimp only [β,D,Z]
    rw [upper_eq,upper_eq]
    rfl
  have hβ : 0 < β := by
    rw [hβeq]
    exact (rational_binomial_complex_parameters d z τ hτ hc).1
  have hq : 1-|D.1|/β ≤ 1 := by
    have h := div_nonneg (abs_nonneg D.1) hβ.le
    linarith
  have hD := upper_bound d ε
  have hZ := upper_bound z ε
  have hT := lower_bound (1-|D.1|/β) N hq
  have hU := packet_bound u M
  have hA := packet_bound (binomialRationalCoupling T.1 δ) M
  have hR := packet_bound (T.1,0) M
  have hDl : D.2.length ≤ 2*N.size := hD.1
  have hZl : Z.2.length ≤ 2*N.size := hZ.1
  have hTl : T.2.length ≤ 2*N.size := hT.1
  have hUl : U.2.length ≤ 2*M.size := hU.1
  have hAl : A.2.length ≤ 2*M.size := hA.1
  have hRl : R.2.length ≤ 2*M.size := hR.1
  have hcount : binomialTraceSteps traces ≤ 6*(N.size+M.size) := by
    simp only [binomialTraceSteps,he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have hinput : binomialTraceSteps traces ≤ 126+36*L := by omega
  have widen (xs : List BinomialSqrtTrial) (k : ℕ)
      (h : ∀ t ∈ xs, t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 2*k+1 ∧
        t.candidate.size ≤ 2*k+1 ∧ t.square.size ≤ 4*k+1) (hk : k ≤ 16+4*L) :
      ∀ t ∈ xs, t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 33+8*L ∧
        t.candidate.size ≤ 33+8*L ∧ t.square.size ≤ 65+16*L := by
    intro t ht
    obtain ⟨hs,hb,hc,hq⟩ := h t ht
    exact ⟨hs,by omega,by omega,by omega⟩
  have hMN : M.size ≤ 16+4*L := by omega
  have hw : ∀ xs ∈ traces, ∀ t ∈ xs,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 33+8*L ∧
      t.candidate.size ≤ 33+8*L ∧ t.square.size ≤ 65+16*L := by
    intro xs hx
    rw [he] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact widen _ N.size hD.2 hN
    · exact widen _ N.size hZ.2 hN
    · exact widen _ N.size hT.2 hN
    · exact widen _ M.size hU.2 hMN
    · exact widen _ M.size hA.2 hMN
    · exact widen _ M.size hR.2 hMN
  have hb : binomialTraceBits traces ≤ binomialTraceSteps traces*(131+32*L) := by
    apply traces_payload_bound
    intro xs hx t ht
    obtain ⟨_,hb,hc,hs⟩ := hw xs hx t ht
    unfold BinomialSqrtTrial.bits
    omega
  exact ⟨hcount,hinput,hw,hb.trans (Nat.mul_le_mul_right _ hinput)⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The actually traced target supplies both root resources and the original-query consumer. -/
theorem binomial_traced_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let run := binomialTargetPacketTraced d z τ η
    let p := run.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    p.bits ≤ 20000+7200*binomialTargetInputBits d z τ η ∧ run.2.length = 6 ∧
    binomialTraceSteps run.2 ≤ 126+36*binomialTargetInputBits d z τ η ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have hp := binomial_target_packet_resources d z τ η hτ hc hη S A U hU hs
  have he := binomial_target_packet_traced d z τ η
  have ht := binomial_target_trace_bounds d z τ η hτ hc
  dsimp only
  rw [he.1]
  exact ⟨hp.1,he.2,ht.2.1,hp.2⟩

end QuantumAlgorithmResearch.MultivarNorm
