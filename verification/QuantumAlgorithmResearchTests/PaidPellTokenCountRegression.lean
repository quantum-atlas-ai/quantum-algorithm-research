import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenCount
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The fixed source reads only the original stream. Its complete final state
-- has one canonical count word, with all parser, tally and counter banks empty.
example (xs : List PaidPellTokenCount.Token) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenCount.program
  (TM2.init PaidPellTokenCount.rawSlot
   (xs.flatMap (fun a=>PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellTokenCount.outputSlot (natBits xs.length).reverse⟩
  (1000000*(1+(xs.flatMap (fun a=>
   PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2)).length)^3) :=
 PaidPellTokenCount.source_exec xs

-- No supplied count, q, header, initialized tally or child run is a premise.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ xs : List (ℕ×ℕ×ℕ×Bool),
  Runs M (xs.flatMap (fun a=>PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2))
   (natBits xs.length)
   (coef*(1+(xs.flatMap (fun a=>
    PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2)).length)^3)
   (coef*(1+(xs.flatMap (fun a=>
    PaidPellIndexEnumeration.encodeNatural a.1 a.2.1 a.2.2.1 a.2.2.2)).length)^3) :=
 PaidPellTokenCount.raw_count

-- The same raw machine is chosen before k and every actual finite-index list.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (xs : List (PellRationalSelection.Index k)),
  Runs M (xs.flatMap PaidPellIndexEnumeration.encodeIndex) (natBits xs.length)
   (coef*(1+(xs.flatMap PaidPellIndexEnumeration.encodeIndex).length)^3)
   (coef*(1+(xs.flatMap PaidPellIndexEnumeration.encodeIndex).length)^3) :=
 PaidPellTokenCount.pell_count
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ k : ℕ,
  Runs M ((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex)
   (natBits (2*(PellGateParameters.denominator k)^3))
   (coef*(1+((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex).length)^3)
   (coef*(1+((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex).length)^3) := by
 obtain ⟨q,C,M,hC,hM⟩:=PaidPellTokenCount.pell_count
 refine ⟨q,C,M,hC,?_⟩
 intro k
 simpa only [PellRationalSelection.indices_length] using hM k (PellRationalSelection.indices k)

-- Empty input still physically emits natBits 0, the singleton false bit.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenCount.program
 (TM2.init PaidPellTokenCount.rawSlot [])
 ⟨none,default,Function.update (fun _=>[]) PaidPellTokenCount.outputSlot [false]⟩
 1000000 := PaidPellTokenCount.source_exec []
private def pair : List PaidPellTokenCount.Token := [(0,0,0,false),(0,0,0,true)]
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenCount.program
 (PaidPellTokenCount.initial pair)
 ⟨none,default,PaidPellTokenCount.finalState 2⟩
 (PaidPellTokenCount.budget pair) := PaidPellTokenCount.source_exec pair

-- A Some false reader bit is restored and parsed, rather than ending the loop.
example (bits tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenCount.program
  ⟨some .check,default,PaidPellTokenCount.state [] (false::bits) [] [] tally [] [] []⟩
  ⟨some (.bridge 0),default,PaidPellTokenCount.state [] (false::bits) [] [] tally [] [] []⟩
  (20*(1+(false::bits).length)^2) := PaidPellTokenCount.check_cons_call false bits tally
example (xs : List PaidPellTokenCount.Token) (tally : Bits) (W : ℕ)
 (h : (PaidPellTokenCount.stream xs).length+tally.length+xs.length ≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenCount.program
  ⟨some .check,default,PaidPellTokenCount.state [] (PaidPellTokenCount.stream xs) [] [] tally [] [] []⟩
  ⟨some (.length .count),default,PaidPellTokenCount.state [] [] [] []
   (List.replicate xs.length false++tally) [] [] []⟩
  (60000*xs.length*(1+W)^2+3) := PaidPellTokenCount.scan_exec xs tally W h

example : Fintype PaidPellTokenCount.Slot := inferInstance
example : Fintype PaidPellTokenCount.Label := inferInstance
example : Fintype PaidPellTokenCount.Local := inferInstance
