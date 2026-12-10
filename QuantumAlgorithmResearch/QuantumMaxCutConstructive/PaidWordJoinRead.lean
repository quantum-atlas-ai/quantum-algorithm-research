import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The two canonical-natural readers used by the fixed word joiner, lifted
to its full bank set. These contracts apply to canonical input prefixes;
they make no claim about behavior on malformed prefixes. -/
set_option autoImplicit false

open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinRead

theorem outerCode_injective : Function.Injective outerCode := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [outerCode]

theorem readCode_injective : Function.Injective QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode := by
  intro i j h
  cases i <;> cases j <;> simp_all [QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode]

/-- The outer reader consumes one canonical field and saves its payload in
reverse order, preserving every bank outside its three-slot footprint. -/
theorem outer_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (n : ℕ) (tail : Bits)
    (hreader : saved (.bank .reader) = natBits n ++ tail)
    (hmarkers : saved (.bank .markers) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.outer .unary), v, saved⟩
      ⟨some (.reset .counter), putOuter v (true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple tail [] (n.bits.reverse ++ saved (.bank .payload)))⟩
      (50 * (1 + (natBits n ++ tail).length + (saved (.bank .payload)).length) ^ 2) := by
  let out := saved (.bank .payload)
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (natBits n ++ tail) [] out) = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same outerCode saved _ outerCode_injective
    intro k
    fin_cases k <;> simp [outerCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple, out, hreader, hmarkers]
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.valid_execution n tail out (getOuter v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution outerCode Label.outer (.reset .counter)
    getOuter putOuter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at outerCode saved data outerCode_injective k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update outerCode saved data outerCode_injective k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program (program M)
    (fun _ => rfl) v ticks _ _ hr
  have hv : putOuter v (getOuter v) = v := by cases v; rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hv, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hv, hi] using hC.trans_le hc

/-- Each word header is read and re-emitted into the actual shared header
bank. Its natural value remains in counter until the following drain. -/
theorem read_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    (second : Bool) (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (n : ℕ) (tail : Bits)
    (hreader : saved (.bank .reader) = natBits n ++ tail)
    (hmarkers : saved (.bank .markers) = [])
    (hpayload : saved (.bank .payload) = [])
    (hcounter : saved (.bank .counter) = [])
    (htemp : saved (.bank .temp) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read second (.read .unary)), v, saved⟩
      ⟨some (.drain second 0),
        putRead v ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store tail [] [] n.bits [] ((natBits n).reverse ++ saved (.bank .header)))⟩
      (500 * (1 + (natBits n ++ tail).length + (saved (.bank .header)).length) ^ 2) := by
  let out := saved (.bank .header)
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store (natBits n ++ tail) [] [] [] [] out) = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ readCode_injective
    intro k
    cases k <;> simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, out, hreader, hmarkers, hpayload, hcounter, htemp]
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail out (getRead v)
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode (Label.read second) (.drain second 0)
    getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved data readCode_injective k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved data readCode_injective k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (program M)
    (fun _ => rfl) v ticks _ _ hr
  have hv : putRead v (getRead v) = v := by
    cases v with | mk a b => cases b with | mk c d => cases d with | mk e f => rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hv, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hv, hi] using hC.trans_le hc

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinRead
