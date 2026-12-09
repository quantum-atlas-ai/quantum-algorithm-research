import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachineModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleRepresentation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Physical input/output widths and the quantitative raw-machine consumer.
The output-width proof uses the actual completed producer stage. The raw
compiler charges its input expansion, all actual sweeps and output cleanup.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
open Turing

open RawScheduleProducer
attribute [local irreducible] schedulePayloads
attribute [local irreducible] computedRawSchedule

private theorem sum_budget_factors (a b c x : ℕ) :
    a*x+b*x+c*x=(a+b+c)*x := by
  rw [Nat.add_mul,Nat.add_mul]

private theorem framed_signed_length_le (zs : List ℤ) (B : ℕ) :
    (∀ i<zs.length,(rawScheduleSignedEncoding (zs.getD i 0)).length≤B) →
    ((zs.map rawScheduleSignedEncoding).flatMap rawScheduleFrame).length≤
      zs.length*(2*B+1) := by
  induction zs with
  | nil => intro _; exact Nat.zero_le _
  | cons z zs ih =>
    intro h
    have hz : (rawScheduleSignedEncoding z).length≤B := by
      simpa only [List.getD_cons_zero] using h 0 (by simp only [List.length_cons]; omega)
    have ht : ∀ i<zs.length,(rawScheduleSignedEncoding (zs.getD i 0)).length≤B := by
      intro i hi
      have hh := h (i+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getD_cons_succ] using hh
    have hs := ih ht
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons]
    rw [raw_schedule_frame_length]
    nlinarith

/-- The physical input contains all ten original structural words and their
framing. Its length is bounded without any physical-domain assumptions. -/
theorem raw_schedule_input_length_le (A Ω T E Z : BinaryRationalInput) :
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    (rawScheduleInputStream A Ω T E Z).length≤12*W := by
  dsimp only
  rw [raw_schedule_input_stream_length]
  omega

/-- A single uniform width bound covers the physical input stream and the
complete serialized stream of all 22 original unreduced signed payloads. -/
theorem raw_schedule_stream_lengths :
    ∃ K : ℕ,0<K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0<A.value → A.value<Ω.value →
      let r := (computedRawSchedule A Ω T E Z).value
      let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
      (rawScheduleInputStream A Ω T E Z).length≤12*W ∧
      (rawScheduleOutputStream r).length≤(44*K+66)*W := by
  obtain ⟨K,hK,hwidth⟩ := final_stage_uniform_tape_lengths
  refine ⟨K,hK,?_⟩
  intro A Ω T E Z ha haw
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  have hW : 1≤W := by dsimp only [W]; omega
  obtain ⟨f,_,_,_,hstage⟩ := complete_dag_execution A Ω T E Z ha haw
  have hb : ∀ port : Register,(f port).length≤K*W := by
    simpa only [W,r,schedule_payloads_output] using hwidth A Ω T E Z f hstage
  have hdata : ∀ port : Register,(dataOutputFrame A Ω T E Z r port).length≤K*W+1 := by
    simpa only [schedule_payloads_output] using
      data_output_frame_length_le A Ω T E Z f hstage (K*W) hb
  have hpayload : ∀ i<r.integers.length,
      (rawScheduleSignedEncoding (r.integers.getD i 0)).length≤K*W+1 := by
    intro i hi
    have hi22 : i<22 := by simpa only [raw_schedule_integer_count] using hi
    have hh := hdata (⟨i,by omega⟩ : Register)
    simpa only [dataOutputFrame,outputTapes,if_pos hi22] using hh
  have hout : (rawScheduleOutputStream r).length≤22*(2*(K*W+1)+1) := by
    simpa only [rawScheduleOutputStream,raw_schedule_integer_count] using
      framed_signed_length_le r.integers (K*W+1) hpayload
  refine ⟨raw_schedule_input_length_le A Ω T E Z,?_⟩
  change (rawScheduleOutputStream r).length≤(44*K+66)*W
  nlinarith only [hout,hW]

/-- The actual stopped TM2 execution is compiled to one fixed raw binary
machine. Its accumulated sweep clock controls time, its maximum sweep clock
controls visited space, and both physical I/O squares are paid explicitly. -/
theorem raw_schedule_raw_tm0_of_tm2 (h : RawScheduleTM2Specification) :
    RawScheduleRawTM0Specification := by
  obtain ⟨C,_,hsource⟩ := h
  obtain ⟨K,_,hwidth⟩ := raw_schedule_stream_lengths
  obtain ⟨q,N,Cr,hCr,hcompile⟩ :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler_separate rawScheduleTM2 (184 : Fin 191) (185 : Fin 191)
  let O := 44*K+67
  let D := 169+C+O^2
  have hD : 0<D := by dsimp only [D]; omega
  refine ⟨q,N,Cr*D,Cr*D,Nat.mul_pos hCr hD,Nat.mul_pos hCr hD,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  let r := (computedRawSchedule A Ω T E Z).value
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
  have hW : 1≤W := by dsimp only [W]; omega
  obtain ⟨steps,v,_,_,hrun,_,_,_,hclock,hmax,_⟩ :=
    hsource A Ω T E Z ha haw he he1 hz hz1
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock rawScheduleTM2 steps (initial A Ω T E Z)≤C*W^6 at hclock
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock rawScheduleTM2 steps (initial A Ω T E Z)≤C*W^3 at hmax
  have hactual :
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun rawScheduleTM2 steps
        (TM2.init (184 : Fin 191) (rawScheduleInputStream A Ω T E Z).reverse)=
      some ⟨none,v,Function.update (fun _ : Fin 191 => []) 185
        (rawScheduleOutputStream r).reverse⟩ := by
    simpa only [initial,final] using hrun
  have hraw := hcompile (rawScheduleInputStream A Ω T E Z)
    (rawScheduleOutputStream r) steps v hactual
  obtain ⟨hi,ho⟩ := hwidth A Ω T E Z ha haw
  change (rawScheduleInputStream A Ω T E Z).length≤12*W at hi
  change (rawScheduleOutputStream r).length≤(44*K+66)*W at ho
  have hi1 : 1+(rawScheduleInputStream A Ω T E Z).length≤13*W := by omega
  have ho1 : 1+(rawScheduleOutputStream r).length≤O*W := by
    dsimp only [O]
    nlinarith only [ho,hW]
  have hi2 : (1+(rawScheduleInputStream A Ω T E Z).length)^2≤169*W^2 := by
    calc
      _ ≤ (13*W)^2 := Nat.pow_le_pow_left hi1 2
      _ = 169*W^2 := mul_pow 13 W 2
  have ho2 : (1+(rawScheduleOutputStream r).length)^2≤O^2*W^2 := by
    calc
      _ ≤ (O*W)^2 := Nat.pow_le_pow_left ho1 2
      _ = O^2*W^2 := mul_pow O W 2
  have h26 : W^2≤W^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h23 : W^2≤W^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hi6 := hi2.trans (Nat.mul_le_mul_left 169 h26)
  have ho6 := ho2.trans (Nat.mul_le_mul_left (O^2) h26)
  have hi3 := hi2.trans (Nat.mul_le_mul_left 169 h23)
  have ho3 := ho2.trans (Nat.mul_le_mul_left (O^2) h23)
  have ht :
      (1+(rawScheduleInputStream A Ω T E Z).length)^2+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock rawScheduleTM2 steps (initial A Ω T E Z)+
        (1+(rawScheduleOutputStream r).length)^2≤D*W^6 := by
    calc
      _ ≤ 169*W^6+C*W^6+O^2*W^6 :=
        Nat.add_le_add (Nat.add_le_add hi6 hclock) ho6
      _ = D*W^6 := sum_budget_factors 169 C (O^2) (W^6)
  have hs :
      (1+(rawScheduleInputStream A Ω T E Z).length)^2+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock rawScheduleTM2 steps (initial A Ω T E Z)+
        (1+(rawScheduleOutputStream r).length)^2≤D*W^3 := by
    calc
      _ ≤ 169*W^3+C*W^3+O^2*W^3 :=
        Nat.add_le_add (Nat.add_le_add hi3 hmax) ho3
      _ = D*W^3 := sum_budget_factors 169 C (O^2) (W^3)
  apply runs_mono hraw
  · calc
      _ ≤ Cr*(D*W^6) := Nat.mul_le_mul_left Cr ht
      _ = (Cr*D)*W^6 := (Nat.mul_assoc Cr D (W^6)).symm
  · calc
      _ ≤ Cr*(D*W^3) := Nat.mul_le_mul_left Cr hs
      _ = (Cr*D)*W^3 := (Nat.mul_assoc Cr D (W^3)).symm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
