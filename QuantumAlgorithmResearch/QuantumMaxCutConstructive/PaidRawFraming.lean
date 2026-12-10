import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual raw length framing of an arbitrary runtime word. This specializes
the paid frame-and-pack machine with an empty right word. The length header,
source cleanup, and both raw I/O passes remain charged. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFraming

theorem output_length (bits : Bits) : (framed bits).length ≤ 3*bits.length+1 := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
 simp only [framed,List.length_append,natBits_length]
 omega

theorem initial_eq (bits : Bits) :
 PaidFramedPairPack.initial bits []=TM2.init PaidFramedPairPack.leftSlot bits.reverse := by
 unfold PaidFramedPairPack.initial TM2.init
 congr 1
 funext k
 cases k with
 | frame k=>cases k <;> simp [PaidFramedPairPack.state,PaidFramedPairPack.leftSlot]
 | _=>simp [PaidFramedPairPack.state,PaidFramedPairPack.leftSlot]

/-- A single fixed machine produces the header from the actual runtime length. -/
theorem raw_frame :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ bits : Bits, Runs M bits (framed bits)
  (coef*(1+bits.length)^3) (coef*(1+bits.length)^3) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler PaidFramedPairPack.program
  PaidFramedPairPack.leftSlot PaidFramedPairPack.outputSlot
 refine ⟨states,100010*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro bits
 have e:=PaidFramedPairPack.source_exec bits []
 rw [initial_eq] at e
 obtain ⟨ticks,hr,hclock⟩:=e
 have hr':Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFramedPairPack.program ticks
  (TM2.init PaidFramedPairPack.leftSlot bits.reverse)=
  some ⟨none,default,Function.update (fun _=>[]) PaidFramedPairPack.outputSlot (framed bits).reverse⟩:=by
  simpa only [PaidFramedPairPack.finalState,List.append_nil] using hr
 have h:=hM bits (framed bits) ticks default hr'
 let P:=1+bits.length
 have hP:0<P:=by dsimp [P];omega
 have h23:P^2≤P^3:=Nat.pow_le_pow_right hP (by decide:2≤3)
 have ho:1+(framed bits).length≤3*P:=by have hh:=output_length bits;dsimp [P];omega
 have ho2:(1+(framed bits).length)^2≤9*P^2:=by
  calc
   _≤(3*P)^2:=Nat.pow_le_pow_left ho 2
   _=9*P^2:=by ring
 have hc:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFramedPairPack.program ticks
  (TM2.init PaidFramedPairPack.leftSlot bits.reverse)≤100000*P^3:=by
  simpa only [PaidFramedPairPack.budget,List.length_nil,Nat.add_zero] using hclock
 have hb:(1+bits.length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFramedPairPack.program ticks
  (TM2.init PaidFramedPairPack.leftSlot bits.reverse)+(1+(framed bits).length)^2≤100010*P^3:=by
  change P^2+_+_≤_
  nlinarith only [hc,ho2,h23]
 have hf:=Nat.mul_le_mul_left C hb
 have hf':C*((1+bits.length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFramedPairPack.program ticks
  (TM2.init PaidFramedPairPack.leftSlot bits.reverse)+(1+(framed bits).length)^2)≤(100010*C)*P^3:=
  hf.trans_eq (by ring)
 exact runs_mono h hf' hf'

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFraming
