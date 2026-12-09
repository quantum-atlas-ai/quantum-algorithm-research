import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFullPipeline
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual addition of two original fraction codecs.  The full addition
pipeline retains its arithmetic scratch; the residual compiler physically
moves its result and drains every original bank before returning. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

abbrev rawKey : PaidFractionAdditionFullPipeline.Slot := .pipe (.product (PaidFractionAdditionProducts.Slot.work
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
abbrev outputKey : PaidFractionAdditionFullPipeline.Slot := .emit .output

def input (x y : Frac) : Bits := RedundantGridTable.encode x ++ RedundantGridTable.encode y
def output (x y : Frac) : Bits := RedundantGridTable.encode (add x y)

/-- Bounds concern the original eight stored fields, including redundant zeros
and signed denominators; no reduction or value-based bound is used. -/
theorem input_bound (x y : Frac) : Bound (input x y).length x ∧ Bound (input x y).length y := by
  exact GaussianCodec.encode_bound (x,y)

theorem output_length (x y : Frac) : (output x y).length ≤ 16*(input x y).length+28 := by
  obtain ⟨hx,hy⟩ := input_bound x y
  have h := RedundantGridTable.encode_length (add_bound hx hy)
  change (output x y).length ≤ 8*((input x y).length+(input x y).length+2)+12 at h
  omega

theorem body_budget_bound (x y : Frac) :
    PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ 524000000*(1+(input x y).length)^3+10 := by
  have h := PaidFractionAdditionFullPipeline.fullBudget_input_length_bound
    x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
  have he : (PaidFractionAdditionProducts.input
      x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2).length = (input x y).length := by
    simp only [input, PaidFractionAdditionProducts.input, RedundantGridTable.encode,
      List.length_append]
    omega
  unfold PaidFractionAdditionFullPipeline.budgetOfFractions
  rwa [he] at h

/-- The same original input and the exact existing four-field sum are used
by the body execution and the subsequent paid cleanup. -/
theorem source_exec (x y : Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFullPipeline.program (TM2.init rawKey (input x y).reverse)
      ⟨none, default, PaidFractionAdditionFullPipeline.outputOfFractions x y⟩ (PaidFractionAdditionFullPipeline.budgetOfFractions x y) :=
  PaidFractionAdditionFullPipeline.source_exec_budget_fractions x y

def rawCoefficient (banks : ℕ) : ℕ :=
  1+524000010+41*2025+banks*((524000010+1)^2+3*(524000010+1)+3)+2

theorem raw_budget_bound (x y : Frac) :
    PaidResidualCompiler.rawBudget (K := PaidFractionAdditionFullPipeline.Slot) (input x y) (output x y)
      (PaidFractionAdditionFullPipeline.budgetOfFractions x y) ≤
    rawCoefficient (Fintype.card PaidFractionAdditionFullPipeline.Slot)*(1+(input x y).length)^6 := by
  let u := 1+(input x y).length
  let A := 524000010
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h13 : u ≤ u^3 := Nat.le_self_pow (by decide) u
  have h16 : 1 ≤ u^6 := Nat.one_le_pow _ _ hu
  have h26 : u^2 ≤ u^6 := Nat.pow_le_pow_right hu (by decide)
  have h36 : u^3 ≤ u^6 := Nat.pow_le_pow_right hu (by decide)
  have hb3 : PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ A*u^3 := by
    have hb := body_budget_bound x y
    have hu3 : 1 ≤ u^3 := Nat.one_le_pow _ _ hu
    change PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ 524000010*u^3
    change PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ 524000000*u^3+10 at hb
    nlinarith only [hb,hu3]
  have hb6 : PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ A*u^6 := hb3.trans (Nat.mul_le_mul_left A h36)
  have hs : (input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ (A+1)*u^3 := by
    have hn : (input x y).length ≤ u := by dsimp [u]; omega
    nlinarith only [hb3,hn,h13]
  have hs2 : ((input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y)^2 ≤ (A+1)^2*u^6 := by
    have hh := Nat.pow_le_pow_left hs 2
    have he : ((A+1)*u^3)^2=(A+1)^2*u^6 := by ring
    rwa [he] at hh
  have hs6 : (input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y ≤ (A+1)*u^6 :=
    hs.trans (Nat.mul_le_mul_left (A+1) h36)
  have ho : 1+(output x y).length ≤ 45*u := by
    have hh := output_length x y
    dsimp [u]
    omega
  have ho2 : (1+(output x y).length)^2 ≤ 2025*u^6 := by
    have hh := Nat.pow_le_pow_left ho 2
    have he : (45*u)^2=2025*u^2 := by ring
    rw [he] at hh
    exact hh.trans (Nat.mul_le_mul_left 2025 h26)
  have hc : ((input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y)^2+
      3*((input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y)+3 ≤
      ((A+1)^2+3*(A+1)+3)*u^6 := by
    nlinarith only [hs2,hs6,h16]
  have hcm := Nat.mul_le_mul_left (Fintype.card PaidFractionAdditionFullPipeline.Slot) hc
  unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
  change u^2+(PaidFractionAdditionFullPipeline.budgetOfFractions x y+40*(1+(output x y).length)^2+
      Fintype.card PaidFractionAdditionFullPipeline.Slot*(((input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y)^2+
        3*((input x y).length+PaidFractionAdditionFullPipeline.budgetOfFractions x y)+3)+2)+(1+(output x y).length)^2 ≤
    (1+A+41*2025+Fintype.card PaidFractionAdditionFullPipeline.Slot*((A+1)^2+3*(A+1)+3)+2)*u^6
  nlinarith only [h26,hb6,ho2,hcm,h16]

/-- One fixed raw machine precedes both arbitrary valid fractions.  All
arithmetic, exact stored-field output, residual erasure and raw I/O are paid. -/
theorem raw_addition :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0 < coef ∧ ∀ x y : Frac,
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode (add x y))
        (coef*(1+(RedundantGridTable.encode x ++ RedundantGridTable.encode y).length)^6)
        (coef*(1+(RedundantGridTable.encode x ++ RedundantGridTable.encode y).length)^6) := by
  obtain ⟨q,M,C,hC,hM⟩ := PaidResidualCompiler.raw_residual_compiler PaidFractionAdditionFullPipeline.program rawKey outputKey
  refine ⟨q,C*rawCoefficient (Fintype.card PaidFractionAdditionFullPipeline.Slot),M,
    Nat.mul_pos hC (by unfold rawCoefficient; omega),?_⟩
  intro x y
  have h := hM (input x y) (output x y) (PaidFractionAdditionFullPipeline.budgetOfFractions x y) default
    (PaidFractionAdditionFullPipeline.outputOfFractions x y) (source_exec x y) (PaidFractionAdditionFullPipeline.outputOfFractions_encode_add x y)
  have hb := Nat.mul_le_mul_left C (raw_budget_bound x y)
  have he : C*(rawCoefficient (Fintype.card PaidFractionAdditionFullPipeline.Slot)*(1+(input x y).length)^6)=
      (C*rawCoefficient (Fintype.card PaidFractionAdditionFullPipeline.Slot))*(1+(input x y).length)^6 := by ring
  exact runs_mono h (hb.trans_eq he) (hb.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
