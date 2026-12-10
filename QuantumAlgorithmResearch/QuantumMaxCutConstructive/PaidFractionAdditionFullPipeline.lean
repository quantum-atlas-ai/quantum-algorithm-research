import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionPipeline
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionCanonicalEmitter
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPellSelection
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The producer/reader pipeline followed by the canonical tape emitter.

This shell keeps the producer/reader slots and the emitter slots disjoint.  The
four emitter input slots are framed onto the terminal four-field ABI of the
reader, so the two verified components execute in one finite program.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFullPipeline
open PaidFractionAdditionPipeline
open PaidFractionAdditionCanonicalEmitter
open PaidFractionAdditionTapeReader
open PaidFractionAdditionAddBridge

inductive Slot where
  | pipe (k : PaidFractionAdditionPipeline.Slot)
  | emit (k : PaidFractionAdditionCanonicalEmitter.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | pipeline (l : PaidFractionAdditionPipeline.Label)
  | afterPipeline
  | emitter (l : PaidFractionAdditionCanonicalEmitter.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.pipeline (.product (.start 0))⟩
abbrev Local := PaidFractionAdditionPipeline.Local ×
  PaidFractionAdditionCanonicalEmitter.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def pipelineCode : PaidFractionAdditionPipeline.Slot → Slot := .pipe

def emitterCode : PaidFractionAdditionCanonicalEmitter.Slot → Slot
  | .leftRaw => .pipe (.reader (.consumer (.child (.leftWork .output))))
  | .rightRaw => .pipe (.reader (.consumer (.child (.rightWork .output))))
  | .den1 => .pipe (.reader (.arg 4))
  | .den2 => .pipe (.reader (.arg 5))
  | .temp => .emit .temp
  | .output => .emit .output

def getPipeline (v : Local) := v.1
def putPipeline (v : Local) (x : PaidFractionAdditionPipeline.Local) : Local := (x, v.2)
def getEmitter (v : Local) := v.2
def putEmitter (v : Local) (x : PaidFractionAdditionCanonicalEmitter.Local) : Local := (v.1, x)

def state (p : PaidFractionAdditionPipeline.Slot → Bits)
    (e : PaidFractionAdditionCanonicalEmitter.Slot → Bits) : Slot → Bits
  | .pipe k => p k
  | .emit k => e k

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .pipeline l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt pipelineCode Label.pipeline .afterPipeline
      getPipeline putPipeline (PaidFractionAdditionPipeline.program l)
  | .afterPipeline => .goto (fun _ => .emitter (.transfer 0 0))
  | .emitter l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitterCode Label.emitter .done
      getEmitter putEmitter (PaidFractionAdditionCanonicalEmitter.program l)
  | .done => .load (fun _ => default) .halt

private theorem pipelineCode_inj : Function.Injective pipelineCode := by
  intro x y h
  cases h
  rfl

private theorem emitterCode_inj : Function.Injective emitterCode := by
  intro x y h
  cases x <;> cases y <;> simp [emitterCode] at h ⊢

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

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem afterPipeline_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterPipeline, v, S⟩
      ⟨some (.emitter (.transfer 0 0)), v, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

def clearPipeline (p : PaidFractionAdditionPipeline.Slot → Bits) :
    PaidFractionAdditionPipeline.Slot → Bits :=
  Function.update
    (Function.update
      (Function.update
        (Function.update p
          (.reader (.consumer (.child (.leftWork .output)))) [])
        (.reader (.consumer (.child (.rightWork .output)))) [])
      (.reader (.arg 4)) [])
    (.reader (.arg 5)) []

def outerOutputState (p : PaidFractionAdditionPipeline.Slot → Bits)
    (output : PaidFractionAdditionCanonicalEmitter.Slot → Bits) : Slot → Bits
  | .pipe k => clearPipeline p k
  | .emit k =>
    match k with
    | .temp => output .temp
    | .output => output .output
    | .leftRaw | .rightRaw | .den1 | .den2 => []

def outputState (a b c d e f g h : ℕ) : Slot → Bits :=
  outerOutputState
    (PaidFractionAdditionPipeline.finalState a b c d e f g h)
    (PaidFractionAdditionCanonicalEmitter.outputState
      (leftFirst a b c d e f g h + rightFirst a b c d e f g h)
      (leftSecond a b c d e f g h + rightSecond a b c d e f g h)
      (c * g + d * h) (c * h + d * g))

def fullBudget (a b c d e f g h : ℕ) : ℕ :=
  PaidFractionAdditionPipeline.globalBudget a b c d e f g h +
    PaidFractionAdditionCanonicalEmitter.canonicalBudget
      (leftFirst a b c d e f g h + rightFirst a b c d e f g h)
      (leftSecond a b c d e f g h + rightSecond a b c d e f g h)
      (c * g + d * h) (c * h + d * g) + 2

def canonicalOutputOfAdd (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  (natBits (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.1 ++
    (natBits (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num.2 ++
      (natBits (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.1 ++
        natBits (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den.2))).reverse

def inputOfFractions (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  (RedundantGridTable.encode x ++ RedundantGridTable.encode y).reverse

theorem inputOfFractions_eq_products (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    inputOfFractions x y =
      (PaidFractionAdditionProducts.input
        x.num.1 x.num.2 x.den.1 x.den.2
        y.num.1 y.num.2 y.den.1 y.den.2).reverse := by
  simp [inputOfFractions, RedundantGridTable.encode,
    PaidFractionAdditionProducts.input, List.append_assoc]

theorem inputOfFractions_length_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    1 + (inputOfFractions x y).length ≤ 8 * b + 8 * c + 25 := by
  have hx' := RedundantGridTable.encode_length hx
  have hy' := RedundantGridTable.encode_length hy
  simp [inputOfFractions, List.length_append] at hx' hy' ⊢
  omega

def outputOfFractions (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  outputState x.num.1 x.num.2 x.den.1 x.den.2
    y.num.1 y.num.2 y.den.1 y.den.2

def budgetOfFractions (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  fullBudget x.num.1 x.num.2 x.den.1 x.den.2
    y.num.1 y.num.2 y.den.1 y.den.2

theorem fullBudget_input_length_bound (a b c d e f g h : ℕ) :
    fullBudget a b c d e f g h ≤
      524000000 *
          (1 + (PaidFractionAdditionProducts.input a b c d e f g h).length) ^ 3 + 10 := by
  let L := (PaidFractionAdditionProducts.input a b c d e f g h).length
  let M0 := 2 * L + 1
  let M := 2 * M0 + 1
  have hsum (u v w z : ℕ)
      (hin : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input u w v z).length ≤ L) :
      (natBits (u * w + v * z)).length ≤ M0 := by
    have hout := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.output_length u w v z
    omega
  have hsA : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a g b h).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hsB : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a h b g).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hsC : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input c g d h).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hsD : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input c h d g).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hsRF : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input e c f d).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hsRB : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input e d f c).length ≤ L := by
    dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, L, PaidFractionAdditionProducts.input]
    simp only [List.length_append]
    omega
  have hlf : (natBits (leftFirst a b c d e f g h)).length ≤ M0 :=
    hsum a b g h hsA
  have hrf : (natBits (rightFirst a b c d e f g h)).length ≤ M0 :=
    by simpa [rightFirst] using hsum e f c d hsRF
  have hlb : (natBits (leftSecond a b c d e f g h)).length ≤ M0 :=
    by simpa [leftSecond] using hsum a b h g hsB
  have hrb : (natBits (rightSecond a b c d e f g h)).length ≤ M0 :=
    by simpa [rightSecond] using hsum e f d c hsRB
  have hA :
      (natBits (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).length ≤ M := by
    have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length
      (leftFirst a b c d e f g h) (rightFirst a b c d e f g h)
    simp only [natBits_length] at hlf hrf ⊢
    dsimp [M, M0]
    omega
  have hB :
      (natBits (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).length ≤ M := by
    have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length
      (leftSecond a b c d e f g h) (rightSecond a b c d e f g h)
    simp only [natBits_length] at hlb hrb ⊢
    dsimp [M, M0]
    omega
  have hC : (natBits (c * g + d * h)).length ≤ M := by
    have hs := hsum c d g h hsC
    dsimp [M, M0]
    omega
  have hD : (natBits (c * h + d * g)).length ≤ M := by
    have hs := hsum c d h g hsD
    dsimp [M, M0]
    omega
  have hCb : (c * g + d * h).bits.length ≤ M := by
    have hs := hC
    simp only [natBits_length] at hs
    omega
  have hDb : (c * h + d * g).bits.length ≤ M := by
    have hs := hD
    simp only [natBits_length] at hs
    omega
  have canonical_bound : ∀ {A B C D : ℕ},
      (natBits A).length ≤ M → (natBits B).length ≤ M →
      C.bits.length ≤ M → D.bits.length ≤ M →
      canonicalBudget A B C D ≤ 4000 * (1 + M) ^ 2 := by
    intro A B C D ha hb hc hd
    have ha1 : (natBits A).length * (2 * (natBits A).length + 5) ≤
        M * (2 * M + 5) := by
      exact Nat.mul_le_mul ha (by omega)
    have hb1 : (natBits B).length * (2 * (natBits B).length + 5) ≤
        M * (2 * M + 5) := by
      exact Nat.mul_le_mul hb (by omega)
    have hab : (natBits B).length + (natBits A).length ≤ 2 * M := by omega
    have hb2 : (natBits B).length *
        (2 * ((natBits B).length + (natBits A).length) + 5) ≤
        M * (4 * M + 5) := by
      exact Nat.mul_le_mul hb (by omega)
    have hcn : (natBits C).length ≤ 2 * M + 1 := by
      simp only [natBits_length]
      omega
    have hs1 : 1 + C.bits.length +
        ((natBits B).length + (natBits A).length) ≤ 1 + 3 * M := by omega
    have hs2 : 1 + D.bits.length +
        ((natBits C).length + ((natBits B).length + (natBits A).length)) ≤
        2 + 5 * M := by omega
    have hp1 := Nat.pow_le_pow_left hs1 2
    have hp1' := Nat.mul_le_mul_left 100 hp1
    have hp2 := Nat.pow_le_pow_left hs2 2
    have hp2' := Nat.mul_le_mul_left 100 hp2
    simp only [canonicalBudget, List.length_reverse, List.length_append]
    nlinarith [ha1, hb1, hb2, hp1', hp2']
  have hcan := canonical_bound hA hB hCb hDb
  have hpow : (1 + L) ^ 2 ≤ (1 + L) ^ 3 := by
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hscaled : 64000 * (1 + L) ^ 2 ≤ 64000 * (1 + L) ^ 3 :=
    Nat.mul_le_mul_left 64000 hpow
  have hM : 4000 * (1 + M) ^ 2 = 64000 * (1 + L) ^ 2 := by
    dsimp [M, M0]
    ring
  have hpoly :
      PaidFractionAdditionPipeline.globalBudget a b c d e f g h +
          4000 * (1 + M) ^ 2 + 2 ≤
        524000000 * (1 + L) ^ 3 + 10 := by
    have hpoly' :
        523576960 * (1 + L) ^ 3 + 4 +
              4000 * (1 + M) ^ 2 + 2 ≤
            524000000 * (1 + L) ^ 3 + 10 := by
      rw [hM]
      omega
    simpa [PaidFractionAdditionPipeline.globalBudget, L] using hpoly'
  unfold fullBudget
  calc
    PaidFractionAdditionPipeline.globalBudget a b c d e f g h +
          canonicalBudget
            (leftFirst a b c d e f g h + rightFirst a b c d e f g h)
            (leftSecond a b c d e f g h + rightSecond a b c d e f g h)
            (c * g + d * h) (c * h + d * g) + 2 ≤
        PaidFractionAdditionPipeline.globalBudget a b c d e f g h +
          4000 * (1 + M) ^ 2 + 2 := by
      omega
    _ ≤ 524000000 * (1 + L) ^ 3 + 10 := hpoly

theorem budgetOfFractions_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    budgetOfFractions x y ≤ 524000000 * (8 * b + 8 * c + 25) ^ 3 + 10 := by
  have hbudget := fullBudget_input_length_bound
    x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
  have hlen := inputOfFractions_length_bound hx hy
  rw [inputOfFractions_eq_products] at hlen
  simp only [List.length_reverse] at hlen
  have hpow := Nat.pow_le_pow_left hlen 3
  dsimp [budgetOfFractions]
  calc
    fullBudget x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 ≤
        524000000 *
            (1 + (PaidFractionAdditionProducts.input
              x.num.1 x.num.2 x.den.1 x.den.2
              y.num.1 y.num.2 y.den.1 y.den.2).length) ^ 3 + 10 := hbudget
    _ ≤ 524000000 * (8 * b + 8 * c + 25) ^ 3 + 10 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 524000000 hpow) 10

theorem canonicalOutput_add (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidFractionAdditionCanonicalEmitter.canonicalOutput
      (leftFirst x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 +
        rightFirst x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2)
      (leftSecond x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 +
        rightSecond x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2)
      (x.den.1 * y.den.1 + x.den.2 * y.den.2)
      (x.den.1 * y.den.2 + x.den.2 * y.den.1) =
      canonicalOutputOfAdd x y := by
  simp [PaidFractionAdditionCanonicalEmitter.canonicalOutput, canonicalOutputOfAdd,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.add,
    leftFirst, leftSecond, rightFirst, rightSecond, List.append_assoc]

theorem outputOfFractions_output (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    outputOfFractions x y (.emit .output) = canonicalOutputOfAdd x y := by
  change PaidFractionAdditionCanonicalEmitter.canonicalOutput
      (leftFirst x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 +
        rightFirst x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2)
      (leftSecond x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 +
        rightSecond x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2)
      (x.den.1 * y.den.1 + x.den.2 * y.den.2)
      (x.den.1 * y.den.2 + x.den.2 * y.den.1) = _
  exact canonicalOutput_add x y

theorem outputOfFractions_encode_add (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    outputOfFractions x y (.emit .output) =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y)).reverse := by
  rw [outputOfFractions_output]
  simp [canonicalOutputOfAdd, RedundantGridTable.encode, List.append_assoc]

theorem canonicalOutputOfAdd_length_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    (canonicalOutputOfAdd x y).length ≤ 8 * b + 8 * c + 28 := by
  have hz := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound hx hy
  have henc := RedundantGridTable.encode_length hz
  simp [canonicalOutputOfAdd, RedundantGridTable.encode, List.length_append] at henc ⊢
  omega

theorem outputOfFractions_length_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    (outputOfFractions x y (.emit .output)).length ≤ 8 * b + 8 * c + 28 := by
  rw [outputOfFractions_output]
  exact canonicalOutputOfAdd_length_bound hx hy

theorem certifiedTable_add_budget_bound :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := if r = 0 then z.1 else z.2
      let y := if r' = 0 then z.1 else z.2
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      budgetOfFractions x y ≤ 524000000 * (16 * H + 25) ^ 3 + 10 := by
  intro k i u v r r' z x y H
  have hz := RedundantGridTable.certified_bound k i u v
  have hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound H x := by
    fin_cases r
    · simpa [x] using hz.1
    · simpa [x] using hz.2
  have hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound H y := by
    fin_cases r'
    · simpa [y] using hz.1
    · simpa [y] using hz.2
  have hb := budgetOfFractions_bound hx hy
  have heq : 8 * H + 8 * H + 25 = 16 * H + 25 := by omega
  rw [heq] at hb
  exact hb

theorem source_exec_witness (a b c d e f g h : ℕ) :
    ∃ budget, budget = fullBudget a b c d e f g h ∧ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (PaidFractionAdditionProducts.input a b c d e f g h).reverse)
      ⟨none, default, outputState a b c d e f g h⟩ budget := by
  let A := leftFirst a b c d e f g h + rightFirst a b c d e f g h
  let B := leftSecond a b c d e f g h + rightSecond a b c d e f g h
  let C := c * g + d * h
  let D := c * h + d * g
  let pInput := PaidFractionAdditionProducts.input a b c d e f g h
  let pS := PaidFractionAdditionPipeline.state []
    (PaidFractionAdditionProducts.state
      (PaidFractionAdditionProducts.operands [] [] [] [] [] [] [] [])
      pInput.reverse [] [] [])
    (fun _ => [])
  let pT := PaidFractionAdditionPipeline.finalState a b c d e f g h
  let e0 := PaidFractionAdditionCanonicalEmitter.inputState A B C D
  let S0 := state pS (fun _ => [])
  let T0 := state pT (fun _ => [])
  have pe := PaidFractionAdditionPipeline.source_exec_global a b c d e f g h
  have phi : (TM2.init
      (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
      pInput.reverse : PaidFractionAdditionPipeline.Config) =
      ⟨some (.product (.start 0)), default, pS⟩ := by
    change (⟨some (.product (.start 0)), default,
      Function.update (fun _ => [])
        (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
        pInput.reverse⟩ : PaidFractionAdditionPipeline.Config) = _
    congr 1
    funext j
    cases j with
    | tape => rfl
    | product k =>
      cases k with
      | arg i => fin_cases i <;> rfl
      | output => simp [pS, PaidFractionAdditionPipeline.state,
          PaidFractionAdditionProducts.state]
      | work k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | output => rfl
        | work k => cases k <;> simp [pS, PaidFractionAdditionPipeline.state,
            PaidFractionAdditionProducts.state,
            PaidFractionAdditionProducts.operands, Function.update]
    | reader k => cases k <;> rfl
  rw [phi] at pe
  have ep := lift pipelineCode pipelineCode_inj Label.pipeline .afterPipeline
    getPipeline putPipeline (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionPipeline.program (fun _ => rfl) default S0 T0 pS pT
      (.product (.start 0)) default
      (PaidFractionAdditionPipeline.globalBudget a b c d e f g h) pe
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | pipe k => exact (hj k rfl).elim
      | emit k => rfl)
  have ep' := ep.trans (afterPipeline_step T0 (putPipeline default default))
  have hleft : pT (.reader (.consumer (.child (.leftWork .output)))) = e0 .leftRaw := by
    have hf := congrFun (PaidFractionAdditionPipeline.finalState_fourField a b c d e f g h) 0
    simpa [pT, e0, A, B, C, D, PaidFractionAdditionCanonicalEmitter.inputState,
      PaidFractionAdditionPipeline.finalField,
      PaidFractionAdditionCanonicalEmitter.state,
      PaidFractionAdditionPipeline.fourFieldOutput] using hf
  have hright : pT (.reader (.consumer (.child (.rightWork .output)))) = e0 .rightRaw := by
    have hf := congrFun (PaidFractionAdditionPipeline.finalState_fourField a b c d e f g h) 1
    simpa [pT, e0, A, B, C, D, PaidFractionAdditionCanonicalEmitter.inputState,
      PaidFractionAdditionPipeline.finalField,
      PaidFractionAdditionCanonicalEmitter.state,
      PaidFractionAdditionPipeline.fourFieldOutput] using hf
  have hden1 : pT (.reader (.arg 4)) = e0 .den1 := by
    have hf := congrFun (PaidFractionAdditionPipeline.finalState_fourField a b c d e f g h) 2
    simpa [pT, e0, A, B, C, D, PaidFractionAdditionCanonicalEmitter.inputState,
      PaidFractionAdditionPipeline.finalField,
      PaidFractionAdditionCanonicalEmitter.state,
      PaidFractionAdditionPipeline.fourFieldOutput] using hf
  have hden2 : pT (.reader (.arg 5)) = e0 .den2 := by
    have hf := congrFun (PaidFractionAdditionPipeline.finalState_fourField a b c d e f g h) 3
    simpa [pT, e0, A, B, C, D, PaidFractionAdditionCanonicalEmitter.inputState,
      PaidFractionAdditionPipeline.finalField,
      PaidFractionAdditionCanonicalEmitter.state,
      PaidFractionAdditionPipeline.fourFieldOutput] using hf
  let eb := PaidFractionAdditionCanonicalEmitter.canonicalBudget A B C D
  have ee := PaidFractionAdditionCanonicalEmitter.source_exec_budget A B C D
  let S1 := T0
  let eT := PaidFractionAdditionCanonicalEmitter.outputState A B C D
  let T1 := outerOutputState pT eT
  have hS_emit : ∀ k, S1 (emitterCode k) = e0 k := by
    intro k
    cases k with
    | leftRaw => simpa [S1, T0, state, emitterCode] using hleft
    | rightRaw => simpa [S1, T0, state, emitterCode] using hright
    | den1 => simpa [S1, T0, state, emitterCode] using hden1
    | den2 => simpa [S1, T0, state, emitterCode] using hden2
    | temp => rfl
    | output => rfl
  have hT_emit : ∀ k, T1 (emitterCode k) = eT k := by
    intro k
    cases k <;> simp [T1, outerOutputState, clearPipeline, emitterCode, eT,
      PaidFractionAdditionCanonicalEmitter.outputState,
      PaidFractionAdditionCanonicalEmitter.state]
  have er := lift emitterCode emitterCode_inj Label.emitter .done
    getEmitter putEmitter (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionCanonicalEmitter.program (fun _ => rfl)
    (putPipeline default default) S1 T1 e0 eT
    (.transfer 0 0) default eb ee hS_emit hT_emit
    (by
      intro j hj
      cases j with
      | pipe k =>
        cases k with
        | tape => rfl
        | product k => rfl
        | reader k =>
          cases k with
          | raw | reader | markers | payload | encoded | temp => rfl
          | arg i =>
            fin_cases i
            · rfl
            · rfl
            · rfl
            · rfl
            · exact (hj (.den1) rfl).elim
            · exact (hj (.den2) rfl).elim
          | consumer k =>
            cases k with
            | arg _ => rfl
            | child k =>
              cases k with
              | route k => rfl
              | leftWork k =>
                cases k with
                | output => exact (hj (.leftRaw) rfl).elim
                | raw | reader | markers | payload | first | second | result | temp => rfl
              | rightWork k =>
                cases k with
                | output => exact (hj (.rightRaw) rfl).elim
                | raw | reader | markers | payload | first | second | result | temp => rfl
      | emit k =>
        cases k with
        | leftRaw | rightRaw | den1 | den2 => rfl
        | temp => exact (hj (.temp) rfl).elim
        | output => exact (hj (.output) rfl).elim)
  have er' := er.trans (done_step T1 (putEmitter (putPipeline default default) default))
  have hall := ep'.trans er'
  rcases hall with ⟨ticks, hr, hc⟩
  have hi : (TM2.init
      (.pipe (.product (PaidFractionAdditionProducts.Slot.work
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
      pInput.reverse : Config) =
      ⟨some (.pipeline (.product (.start 0))), default, S0⟩ := by
    change (⟨some (.pipeline (.product (.start 0))), default,
      Function.update (fun _ => [])
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        pInput.reverse⟩ : Config) = _
    congr 1
    funext j
    cases j with
    | pipe k =>
      cases k with
      | tape => rfl
      | product k =>
        cases k with
        | arg i => fin_cases i <;> rfl
        | output => simp [S0, state, pS, PaidFractionAdditionPipeline.state,
            PaidFractionAdditionProducts.state,
            PaidFractionAdditionProducts.operands, Function.update]
        | work k =>
          cases k with
          | arg i => fin_cases i <;> rfl
          | output => rfl
          | work k => cases k <;> simp [S0, state, pS, PaidFractionAdditionPipeline.state,
              PaidFractionAdditionProducts.state,
              PaidFractionAdditionProducts.operands, Function.update]
      | reader k => cases k <;> rfl
    | emit k => cases k <;> rfl
  rw [hi]
  refine ⟨PaidFractionAdditionPipeline.globalBudget a b c d e f g h + eb + 2, ?_,
    ⟨ticks, ?_, ?_⟩⟩
  · simp [fullBudget, A, B, C, D, eb]
  · simpa [S0, T0, S1, T1, pS, pT, e0, eT, A, B, C, D,
      outputState, outerOutputState, clearPipeline, state] using hr
  · have hbound :
        PaidFractionAdditionPipeline.globalBudget a b c d e f g h + 1 + (eb + 1) ≤
          PaidFractionAdditionPipeline.globalBudget a b c d e f g h + eb + 2 := by omega
    exact hc.trans hbound

theorem source_exec_budget (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (PaidFractionAdditionProducts.input a b c d e f g h).reverse)
      ⟨none, default, outputState a b c d e f g h⟩ (fullBudget a b c d e f g h) := by
  obtain ⟨budget, hbudget, hexec⟩ := source_exec_witness a b c d e f g h
  simpa [hbudget] using hexec

theorem source_exec_budget_fractions (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (inputOfFractions x y))
      ⟨none, default, outputOfFractions x y⟩ (budgetOfFractions x y) := by
  rw [inputOfFractions_eq_products]
  exact source_exec_budget _ _ _ _ _ _ _ _

theorem source_exec_budget_fractions_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (inputOfFractions x y))
      ⟨none, default, outputOfFractions x y⟩
      (524000000 * (8 * b + 8 * c + 25) ^ 3 + 10) := by
  exact (source_exec_budget_fractions x y).mono (budgetOfFractions_bound hx hy)

theorem scoreDifference_execution_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))))
      ⟨none, default,
        outputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))⟩
      (524000000 *
        (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) := by
  exact source_exec_budget_fractions_bound
    (RedundantPellSelection.scores_bound hA i)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (RedundantPellSelection.scores_bound hA j))

theorem scoreDifference_output_comparisonInput (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    (outputOfFractions
      (RedundantPellSelection.scores k A i)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
      (.emit .output)).reverse =
      RedundantPellSelection.comparisonInput k A i j := by
  rw [outputOfFractions_output]
  simp [canonicalOutputOfAdd, RedundantPellSelection.comparisonInput,
    RedundantPellSelection.difference, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub,
    RedundantGridTable.encode, PaidRedundantSign.input, List.reverse_reverse]

theorem scoreDifference_reverse_execution (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair
          (outputOfFractions
            (RedundantPellSelection.scores k A i)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
            (.emit .output)) []⟩
      ⟨none, none,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (RedundantPellSelection.comparisonInput k A i j)⟩
      (((outputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
          (.emit .output)).length) *
        (2 * (outputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
          (.emit .output)).length + 5) + 3) := by
  let bits := outputOfFractions
    (RedundantPellSelection.scores k A i)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
    (.emit .output)
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] none
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] none
  have habi := scoreDifference_output_comparisonInput k A i j
  refine ⟨bits.length + 1, ?_, ?_⟩
  · simpa only [bits, List.append_nil, habi] using hr
  · simpa only [bits, List.length_nil, Nat.add_zero] using hc.le

theorem scoreDifference_output_signRaw (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    outputOfFractions
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))
        (.emit .output) =
      (RedundantPellSelection.comparisonInput k A i j).reverse := by
  have h := congrArg List.reverse (scoreDifference_output_comparisonInput k A i j)
  simpa only [List.reverse_reverse] using h

theorem scoreDifference_sign_execution (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidRedundantSign.program
      (TM2.init PaidRedundantSign.Slot.raw
        (RedundantPellSelection.comparisonInput k A i j).reverse)
      ⟨none, default,
        PaidRedundantSign.state [] [] []
          (PaidRedundantSign.operands [] [] [] []) []
          [decide (PellRationalSelection.scores k
            (RedundantPellSelection.valuesMatrix A)
            (PellGridTable.certifiedTable k) i <
            PellRationalSelection.scores k
              (RedundantPellSelection.valuesMatrix A)
              (PellGridTable.certifiedTable k) j)]⟩
      (1000 *
        (1 + (RedundantPellSelection.comparisonInput k A i j).length) ^ 2) := by
  let d := RedundantPellSelection.difference k A i j
  have hd := RedundantPellSelection.difference_value k A i j
  have h := PaidRedundantSign.source_exec d.num.1 d.num.2 d.den.1 d.den.2
  have htag : RedundantOrder.negativeData d.num.1 d.num.2 d.den.1 d.den.2 =
      decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d < 0) := by
    simpa [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value] using
      (RedundantOrder.negativeData_spec d.num.1 d.num.2 d.den.1 d.den.2)
  rw [htag] at h
  simpa only [d, RedundantPellSelection.comparisonInput, PaidRedundantSign.input,
    RedundantPellSelection.difference, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub,
    RedundantPellSelection.scores_value, sub_neg] using h

theorem scoreDifference_sign_execution_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidRedundantSign.program
      (TM2.init PaidRedundantSign.Slot.raw
        (RedundantPellSelection.comparisonInput k A i j).reverse)
      ⟨none, default,
        PaidRedundantSign.state [] [] []
          (PaidRedundantSign.operands [] [] [] []) []
          [decide (PellRationalSelection.scores k
            (RedundantPellSelection.valuesMatrix A)
            (PellGridTable.certifiedTable k) i <
            PellRationalSelection.scores k
              (RedundantPellSelection.valuesMatrix A)
              (PellGridTable.certifiedTable k) j)]⟩
      (1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2) := by
  have h := scoreDifference_sign_execution k A i j
  have hl := RedundantPellSelection.comparisonInput_length hA i j
  have hlen : 1 + (RedundantPellSelection.comparisonInput k A i j).length ≤
      8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13 := by omega
  have hb := Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hlen 2)
  exact h.mono hb

theorem scoreDifference_sign_spec (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i j).num.1
        (RedundantPellSelection.difference k A i j).num.2
        (RedundantPellSelection.difference k A i j).den.1
        (RedundantPellSelection.difference k A i j).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k) j) := by
  have h := RedundantOrder.negativeData_spec
    (RedundantPellSelection.difference k A i j).num.1
    (RedundantPellSelection.difference k A i j).num.2
    (RedundantPellSelection.difference k A i j).den.1
    (RedundantPellSelection.difference k A i j).den.2
  have hd := RedundantPellSelection.difference_value k A i j
  have htag : RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i j).num.1
        (RedundantPellSelection.difference k A i j).num.2
        (RedundantPellSelection.difference k A i j).den.1
        (RedundantPellSelection.difference k A i j).den.2 =
      decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value
        (RedundantPellSelection.difference k A i j) < 0) := by
    simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value] using h
  rw [htag, hd]
  simp only [sub_neg]

theorem certifiedTable_add_execution :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := if r = 0 then z.1 else z.2
      let y := if r' = 0 then z.1 else z.2
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        (TM2.init
          (.pipe (.product (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
          (inputOfFractions x y))
        ⟨none, default, outputOfFractions x y⟩ (budgetOfFractions x y) := by
  intro k i u v r r' z x y
  exact source_exec_budget_fractions x y

theorem certifiedTable_add_budget_bound_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      budgetOfFractions x y ≤ 524000000 * (16 * H + 25) ^ 3 + 10 := by
  intro k i u v r r' z x y H
  have hz := RedundantGridTable.certified_bound k i u v
  have hx := PaidRedundantFractionProduct.fracAt_bound hz r
  have hy := PaidRedundantFractionProduct.fracAt_bound hz r'
  have hb := budgetOfFractions_bound hx hy
  have heq : 8 * H + 8 * H + 25 = 16 * H + 25 := by omega
  rw [heq] at hb
  exact hb

theorem certifiedTable_add_execution_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        (TM2.init
          (.pipe (.product (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
          (inputOfFractions x y))
        ⟨none, default, outputOfFractions x y⟩ (budgetOfFractions x y) := by
  intro k i u v r r' z x y
  exact source_exec_budget_fractions x y

theorem certifiedTable_add_execution_bound_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
        (TM2.init
          (.pipe (.product (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
          (inputOfFractions x y))
        ⟨none, default, outputOfFractions x y⟩
        (524000000 * (16 * H + 25) ^ 3 + 10) := by
  intro k i u v r r' z x y H
  have hz := RedundantGridTable.certified_bound k i u v
  have hx := PaidRedundantFractionProduct.fracAt_bound hz r
  have hy := PaidRedundantFractionProduct.fracAt_bound hz r'
  have he := source_exec_budget_fractions_bound hx hy
  have heq : 8 * H + 8 * H + 25 = 16 * H + 25 := by omega
  rw [heq] at he
  exact he

theorem certifiedTable_add_input_length_bound_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      1 + (inputOfFractions x y).length ≤ 16 * H + 25 := by
  intro k i u v r r' z x y H
  have hz := RedundantGridTable.certified_bound k i u v
  have hx := PaidRedundantFractionProduct.fracAt_bound hz r
  have hy := PaidRedundantFractionProduct.fracAt_bound hz r'
  have hlen := inputOfFractions_length_bound hx hy
  change 1 + (inputOfFractions x y).length ≤ 16 * H + 25
  calc
    1 + (inputOfFractions x y).length ≤ 8 * H + 8 * H + 25 := hlen
    _ = 16 * H + 25 := by omega

theorem certifiedTable_add_output_length_bound_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      (outputOfFractions x y (.emit .output)).length ≤ 16 * H + 28 := by
  intro k i u v r r' z x y H
  have hz := RedundantGridTable.certified_bound k i u v
  have hx := PaidRedundantFractionProduct.fracAt_bound hz r
  have hy := PaidRedundantFractionProduct.fracAt_bound hz r'
  have hout := outputOfFractions_length_bound hx hy
  change (outputOfFractions x y (.emit .output)).length ≤ 16 * H + 28
  calc
    (outputOfFractions x y (.emit .output)).length ≤ 8 * H + 8 * H + 28 := hout
    _ = 16 * H + 28 := by omega

theorem certifiedFracAt_value (k : ℕ) (i : PellRationalSelection.Triple k)
    (u v r : Fin 2) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value
        (PaidRedundantFractionProduct.fracAt
          (RedundantGridTable.certifiedTable k i u v) r) =
      (if r = 0 then (PellGridTable.certifiedTable k i u v).1
       else (PellGridTable.certifiedTable k i u v).2) := by
  have h := RedundantGridTable.certified_values k i u v
  fin_cases r
  · have h0 := congrArg Prod.fst h
    simpa [PaidRedundantFractionProduct.fracAt, RedundantCayley.values] using h0
  · have h1 := congrArg Prod.snd h
    simpa [PaidRedundantFractionProduct.fracAt, RedundantCayley.values] using h1

theorem certifiedTable_add_value_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) =
        (if r = 0 then (PellGridTable.certifiedTable k i u v).1
         else (PellGridTable.certifiedTable k i u v).2) +
        (if r' = 0 then (PellGridTable.certifiedTable k i u v).1
         else (PellGridTable.certifiedTable k i u v).2) := by
  intro k i u v r r' z x y
  have hx := certifiedFracAt_value k i u v r
  have hy := certifiedFracAt_value k i u v r'
  rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add, hx, hy]

theorem certifiedTable_add_contract_fracAt :
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
          (TM2.init
            (.pipe (.product (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
            (inputOfFractions x y))
          ⟨none, default, outputOfFractions x y⟩
          (524000000 * (16 * H + 25) ^ 3 + 10) ∧
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) =
          (if r = 0 then (PellGridTable.certifiedTable k i u v).1
           else (PellGridTable.certifiedTable k i u v).2) +
          (if r' = 0 then (PellGridTable.certifiedTable k i u v).1
           else (PellGridTable.certifiedTable k i u v).2) := by
  intro k i u v r r' z x y H
  exact ⟨certifiedTable_add_execution_bound_fracAt k i u v r r',
    certifiedTable_add_value_fracAt k i u v r r'⟩

theorem selectedTable_add_contract_fracAt :
    ∀ (k : ℕ) (A : RedundantPellSelection.Qubit) (u v r r' : Fin 2),
      let j := RedundantPellSelection.selected k A
      let z := RedundantGridTable.certifiedTable k j.1 u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
          (TM2.init
            (.pipe (.product (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
            (inputOfFractions x y))
          ⟨none, default, outputOfFractions x y⟩
          (524000000 * (16 * H + 25) ^ 3 + 10) ∧
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) =
          (if r = 0 then (PellGridTable.certifiedTable k j.1 u v).1
           else (PellGridTable.certifiedTable k j.1 u v).2) +
          (if r' = 0 then (PellGridTable.certifiedTable k j.1 u v).1
           else (PellGridTable.certifiedTable k j.1 u v).2) := by
  intro k A u v r r' j z x y H
  exact certifiedTable_add_contract_fracAt k j.1 u v r r'

theorem originalSelectedTable_add_contract_fracAt :
    ∀ (k : ℕ) (A : RedundantPellSelection.Qubit) (u v r r' : Fin 2),
      let j := PellRationalSelection.selected k
        (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k)
      let z := RedundantGridTable.certifiedTable k j.1 u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      RedundantPellSelection.selected k A = j ∧
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
            (TM2.init
              (.pipe (.product (PaidFractionAdditionProducts.Slot.work
                (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
              (inputOfFractions x y))
            ⟨none, default, outputOfFractions x y⟩
            (524000000 * (16 * H + 25) ^ 3 + 10) ∧
          Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y) =
            (if r = 0 then (PellGridTable.certifiedTable k j.1 u v).1
             else (PellGridTable.certifiedTable k j.1 u v).2) +
            (if r' = 0 then (PellGridTable.certifiedTable k j.1 u v).1
             else (PellGridTable.certifiedTable k j.1 u v).2)) := by
  intro k A u v r r' j z x y H
  have hs : RedundantPellSelection.selected k A = j := by
    simpa [j] using RedundantPellSelection.selected_eq k A
  exact ⟨hs, certifiedTable_add_contract_fracAt k j.1 u v r r'⟩

theorem originalSelected_score_min (k : ℕ) (A : RedundantPellSelection.Qubit)
    (i : PellRationalSelection.Index k) :
    PellRationalSelection.scores k (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k)
        (PellRationalSelection.selected k
          (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k)) ≤
      PellRationalSelection.scores k (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i :=
  PellRationalSelection.selected_min k (RedundantPellSelection.valuesMatrix A)
    (PellGridTable.certifiedTable k) i

theorem source_exec (a b c d e f g h : ℕ) :
    ∃ budget, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (PaidFractionAdditionProducts.input a b c d e f g h).reverse)
      ⟨none, default, outputState a b c d e f g h⟩ budget :=
  ⟨fullBudget a b c d e f g h, source_exec_budget a b c d e f g h⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFullPipeline
