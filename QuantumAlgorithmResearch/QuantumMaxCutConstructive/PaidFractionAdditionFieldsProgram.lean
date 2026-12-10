import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionProducts
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionAddBridge
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A shared finite consumer for six parsed fraction-addition fields.

The first four fields are the two numerator Pair products and the last two
fields are the denominator product.  The parent keeps the denominator fields
in their own argument stacks while embedding the existing two-coordinate
`PaidFourFieldPairAdditionProgram` for the numerator.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFieldsProgram
open PaidFourFieldPairAdditionProgram
open PaidFractionAdditionAddBridge

inductive Slot where
  | arg (i : Fin 6)
  | child (k : PaidFourFieldPairAdditionProgram.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | child (l : PaidFourFieldPairAdditionProgram.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.child (.route (.emit 0 .count))⟩
abbrev Local := PaidFourFieldPairAdditionProgram.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def operands (a b c d e f : Bits) : Fin 6 → Bits
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def input (a b c d e f : ℕ) : Bits :=
  natBits a ++ (natBits b ++ (natBits c ++
    (natBits d ++ (natBits e ++ natBits f))))

def productInput (a b c d e f g h : ℕ) : Bits :=
  input (leftFirst a b c d e f g h)
    (leftSecond a b c d e f g h)
    (rightFirst a b c d e f g h)
    (rightSecond a b c d e f g h)
    (c * g + d * h) (c * h + d * g)

theorem productInput_length_formula (a b c d e f g h : ℕ) :
    1 + (productInput a b c d e f g h).length =
      7 + 2 * ((leftFirst a b c d e f g h).bits.length +
        (leftSecond a b c d e f g h).bits.length +
        (rightFirst a b c d e f g h).bits.length +
        (rightSecond a b c d e f g h).bits.length +
        (c * g + d * h).bits.length + (c * h + d * g).bits.length) := by
  simp [productInput, input, List.length_append, natBits_length]
  omega

theorem product_output_eq_input (a b c d e f g h : ℕ) :
    PaidFractionAdditionProducts.output a b c d e f g h =
      productInput a b c d e f g h := by
  simp [productInput, input, PaidFractionAdditionProducts.output,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output, leftFirst, leftSecond, rightFirst,
    rightSecond, List.append_assoc]

def childArg (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩

def childCode : PaidFourFieldPairAdditionProgram.Slot → Slot
  | .route (.arg i) => .arg (childArg i)
  | .route k => .child (.route k)
  | .leftWork k => .child (.leftWork k)
  | .rightWork k => .child (.rightWork k)

def state (args : Fin 6 → Bits)
    (child : PaidFourFieldPairAdditionProgram.Slot → Bits) : Slot → Bits
  | .arg i => args i
  | .child k => child k

def finalChildState (initial final : PaidFourFieldPairAdditionProgram.Slot → Bits) :
    PaidFourFieldPairAdditionProgram.Slot → Bits
  | .route (.arg i) => initial (.route (.arg i))
  | k => final k

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .child l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt childCode Label.child .done id (fun _ x => x)
      (PaidFourFieldPairAdditionProgram.program l)
  | .done => .load (fun _ => default) .halt

private theorem childCode_inj : Function.Injective childCode := by
  intro x y h
  cases x with
  | route k =>
    cases y with
    | route l =>
      cases k <;> cases l <;> simp [childCode, childArg] at h ⊢
      exact Fin.ext h
    | leftWork l => cases k <;> simp [childCode] at h
    | rightWork l => cases k <;> simp [childCode] at h
  | leftWork k =>
    cases y with
    | route l => cases l <;> simp [childCode] at h
    | leftWork l => cases k <;> cases l <;> simp_all [childCode]
    | rightWork l => simp [childCode] at h
  | rightWork k =>
    cases y with
    | route l => cases l <;> simp [childCode] at h
    | leftWork l => simp [childCode] at h
    | rightWork l => cases k <;> cases l <;> simp_all [childCode]

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift (v : Local) (S T : Slot → Bits)
    (s t : PaidFourFieldPairAdditionProgram.Slot → Bits)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFourFieldPairAdditionProgram.program
      ⟨some (.route (.emit 0 .count)), v, s⟩ ⟨none, default, t⟩ budget)
    (hS : ∀ k, S (childCode k) = s k)
    (hT : ∀ k, T (childCode k) = t k)
    (ho : ∀ j, (∀ k, childCode k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.child (.route (.emit 0 .count))), v, S⟩
      ⟨some .done, default, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution childCode Label.child .done id
    (fun _ x => x) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame childCode S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at childCode S data childCode_inj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update childCode S data childCode_inj k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidFourFieldPairAdditionProgram.program program (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same childCode S s childCode_inj hS
  have hf := frame_eq childCode childCode_inj S T t hT ho
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hi]
      using hnc.trans_le hc

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

set_option maxHeartbeats 5000000 in
theorem source_exec (a b c d e f : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.child (.route (.emit 0 .count))), default,
        state (operands a.bits b.bits c.bits d.bits e.bits f.bits)
          (PaidFourFieldPairAdditionProgram.state
            (PaidFourFieldPairRouting.operands a.bits b.bits c.bits d.bits)
            [] [] [] [])⟩
      ⟨none, default,
        state (operands [] [] [] [] e.bits f.bits)
          (finalChildState
            (PaidFourFieldPairAdditionProgram.state
              (PaidFourFieldPairRouting.operands a.bits b.bits c.bits d.bits)
              [] [] [] [])
            (PaidFourFieldPairAdditionProgram.state
              (PaidFourFieldPairRouting.operands [] [] [] []) [] []
              (natBits (a + c)).reverse (natBits (b + d)).reverse))⟩
      (1000000 * (1 +
        (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1) := by
  let args0 := operands a.bits b.bits c.bits d.bits e.bits f.bits
  let argsE := operands [] [] [] [] e.bits f.bits
  let childS := PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands a.bits b.bits c.bits d.bits) [] [] [] []
  let childT := PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands [] [] [] []) [] []
      (natBits (a + c)).reverse (natBits (b + d)).reverse
  let childF := finalChildState childS childT
  let S := state args0 childS
  let T := state argsE childF
  have eraw := PaidFourFieldPairAdditionProgram.source_exec a b c d
  have er := lift default S T childS childT
    (1000000 * (1 +
      (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) eraw
    (by
      intro k
      cases k with
      | route k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | temp => rfl
        | left => rfl
        | right => rfl
      | leftWork k => rfl
      | rightWork k => rfl)
    (by
      intro k
      cases k with
      | route k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | temp => rfl
        | left => rfl
        | right => rfl
      | leftWork k => rfl
      | rightWork k => rfl)
    (by
      intro j hj
      cases j with
      | arg i =>
        fin_cases i
        · exact (hj (.route (.arg 0)) (by rfl)).elim
        · exact (hj (.route (.arg 1)) (by rfl)).elim
        · exact (hj (.route (.arg 2)) (by rfl)).elim
        · exact (hj (.route (.arg 3)) (by rfl)).elim
        · rfl
        · rfl
      | child k =>
        cases k with
        | route k =>
          cases k with
          | arg i => rfl
          | temp => exact (hj (.route .temp) (by rfl)).elim
          | left => exact (hj (.route .left) (by rfl)).elim
          | right => exact (hj (.route .right) (by rfl)).elim
        | leftWork k => exact (hj (.leftWork k) (by rfl)).elim
        | rightWork k => exact (hj (.rightWork k) (by rfl)).elim)
  have er' := er.trans (done_step T default)
  have hbudget :
      1000000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2 + 1 ≤
        1000000 * (1 +
          (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [List.length_append]
    omega
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.child (.route (.emit 0 .count))), default,
      state args0 childS⟩
    ⟨none, default, state argsE childF⟩ _ at er'
  simpa [args0, argsE, childS, childT, childF, S, T, state] using er'.mono hbudget

set_option maxHeartbeats 5000000 in
theorem source_exec_empty_child (a b c d e f : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.child (.route (.emit 0 .count))), default,
        state (operands a.bits b.bits c.bits d.bits e.bits f.bits)
          (PaidFourFieldPairAdditionProgram.state
            (PaidFourFieldPairRouting.operands [] [] [] []) [] [] [] [])⟩
      ⟨none, default,
        state (operands [] [] [] [] e.bits f.bits)
          (finalChildState
            (PaidFourFieldPairAdditionProgram.state
              (PaidFourFieldPairRouting.operands [] [] [] []) [] [] [] [])
            (PaidFourFieldPairAdditionProgram.state
              (PaidFourFieldPairRouting.operands [] [] [] []) [] []
              (natBits (a + c)).reverse (natBits (b + d)).reverse))⟩
      (1000000 * (1 +
        (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1) := by
  let args0 := operands a.bits b.bits c.bits d.bits e.bits f.bits
  let argsE := operands [] [] [] [] e.bits f.bits
  let childS := PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands a.bits b.bits c.bits d.bits) [] [] [] []
  let childT := PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands [] [] [] []) [] []
      (natBits (a + c)).reverse (natBits (b + d)).reverse
  let childEmpty := PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands [] [] [] []) [] [] [] []
  let childF := finalChildState childEmpty childT
  let S := state args0 childEmpty
  let T := state argsE childF
  have eraw := PaidFourFieldPairAdditionProgram.source_exec a b c d
  have er := lift default S T childS childT
    (1000000 * (1 +
      (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) eraw
    (by
      intro k
      cases k with
      | route k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | temp => rfl
        | left => rfl
        | right => rfl
      | leftWork k => cases k <;> rfl
      | rightWork k => cases k <;> rfl)
    (by
      intro k
      cases k with
      | route k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | temp => rfl
        | left => rfl
        | right => rfl
      | leftWork k => cases k <;> rfl
      | rightWork k => cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | arg i =>
        fin_cases i
        · exact (hj (.route (.arg 0)) (by rfl)).elim
        · exact (hj (.route (.arg 1)) (by rfl)).elim
        · exact (hj (.route (.arg 2)) (by rfl)).elim
        · exact (hj (.route (.arg 3)) (by rfl)).elim
        · rfl
        · rfl
      | child k =>
        cases k with
        | route k =>
          cases k with
          | arg i => rfl
          | temp => exact (hj (.route .temp) (by rfl)).elim
          | left => exact (hj (.route .left) (by rfl)).elim
          | right => exact (hj (.route .right) (by rfl)).elim
        | leftWork k => exact (hj (.leftWork k) (by rfl)).elim
        | rightWork k => exact (hj (.rightWork k) (by rfl)).elim)
  have er' := er.trans (done_step T default)
  have hbudget :
      1000000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2 + 1 ≤
        1000000 * (1 +
          (a.bits ++ b.bits ++ c.bits ++ d.bits ++ e.bits ++ f.bits).length) ^ 2 + 1 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [List.length_append]
    omega
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.child (.route (.emit 0 .count))), default, state args0 childEmpty⟩
    ⟨none, default, state argsE childF⟩ _ at er'
  simpa [args0, argsE, childS, childT, childEmpty, childF, S, T, state] using
    er'.mono hbudget

def productArgs (a b c d e f g h : ℕ) : Fin 6 → Bits :=
  operands (leftFirst a b c d e f g h).bits
    (leftSecond a b c d e f g h).bits
    (rightFirst a b c d e f g h).bits
    (rightSecond a b c d e f g h).bits
    (c * g + d * h).bits (c * h + d * g).bits

def productInnerS (a b c d e f g h : ℕ) :
    PaidFourFieldPairAdditionProgram.Slot → Bits :=
  PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands
      (leftFirst a b c d e f g h).bits
      (leftSecond a b c d e f g h).bits
      (rightFirst a b c d e f g h).bits
      (rightSecond a b c d e f g h).bits)
    [] [] [] []

def productInnerT (a b c d e f g h : ℕ) :
    PaidFourFieldPairAdditionProgram.Slot → Bits :=
  PaidFourFieldPairAdditionProgram.state
    (PaidFourFieldPairRouting.operands [] [] [] []) [] []
    (natBits (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
    (natBits (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse

def productFieldS (a b c d e f g h : ℕ) :
    PaidFourFieldPairAdditionProgram.Slot → Bits :=
  productInnerS a b c d e f g h

def productFieldT (a b c d e f g h : ℕ) :
    PaidFourFieldPairAdditionProgram.Slot → Bits :=
  PaidFractionAdditionFieldsProgram.finalChildState
    (productInnerS a b c d e f g h) (productInnerT a b c d e f g h)

def productConsumerInputState (a b c d e f g h : ℕ) : Slot → Bits :=
  state (productArgs a b c d e f g h) (productFieldS a b c d e f g h)

def productConsumerOutputState (a b c d e f g h : ℕ) : Slot → Bits :=
  state (operands [] [] [] [] (c * g + d * h).bits (c * h + d * g).bits)
    (productFieldT a b c d e f g h)

theorem product_consumer_source_exec (a b c d e f g h : ℕ) :
    ∃ budget, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.child (.route (.emit 0 .count))), default,
        productConsumerInputState a b c d e f g h⟩
      ⟨none, default, productConsumerOutputState a b c d e f g h⟩ budget := by
  refine ⟨1000000 * (1 +
    ((leftFirst a b c d e f g h).bits ++
      (leftSecond a b c d e f g h).bits ++
      (rightFirst a b c d e f g h).bits ++
      (rightSecond a b c d e f g h).bits ++
      (c * g + d * h).bits ++ (c * h + d * g).bits).length) ^ 2 + 1, ?_⟩
  simpa [productConsumerInputState, productConsumerOutputState, productFieldS,
    productFieldT, productArgs, productInnerS, productInnerT, List.length_append] using
    (source_exec
      (leftFirst a b c d e f g h)
      (leftSecond a b c d e f g h)
      (rightFirst a b c d e f g h)
      (rightSecond a b c d e f g h)
      (c * g + d * h) (c * h + d * g))


end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFieldsProgram
