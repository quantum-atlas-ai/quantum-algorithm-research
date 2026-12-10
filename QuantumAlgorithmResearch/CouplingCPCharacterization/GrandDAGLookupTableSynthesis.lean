import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Universal `ofBlock`-Free `TableBlock` Synthesis for Arbitrary Classical Sources

This module constructs explicit `TableBlock` families and a universal decision-tree synthesizer
purely from `TableBlock.input`, `TableBlock.push`, `TableBlock.select`, `TableBlock.splice`,
and `TableBlock.mux` (with zero `TableBlock.ofBlock` calls), and uses them to realize any
finite classical coupling source `(G, lookup, D)` within the `TableBlock` compiler pipeline:

1. **Arbitrary Constant Bit-Vector & Dyadic Pair Tables** (`wordBlock`, `wordTable`,
   `pairWordBits`, `pairWordBlock`, `pairWordTable`):
   2-node constant bit-word and numerator/denominator pair tables with exact `decodePair`
   semantics.
2. **Wire-Permutation Image & Preimage Tables** (`permImageBlock`, `permImageTable`,
   `permPreimageBlock`, `permPreimageTable`):
   0-node and 1-node wire-permutation tables generalizing `identityImageTable` and
   `identityPreimageTable` to any `σ : Equiv.Perm (Fin m)`.
3. **Input-Bit Table Multiplexer & Universal Decision-Tree Synthesizer** (`muxBlocks`,
   `muxTables`, `synthByBitsBlock`, `synthByBitsTable`, `treeSynthNodes`, `synthBlock`,
   `synthTable`):
   Synthesizes any Boolean vector function `f : Reg m → Reg o` into a concrete `TableBlock m o`
   without `TableBlock.ofBlock`, proving `matches_synthTable`, `(synthBlock m o f).value x = f x`,
   `(synthTable m o f).nodes = treeSynthNodes o m ≤ 2 ^ m * (3 * o + 2)`, and
   `synthTable_descriptorBitBound_le`.
4. **Universal `ofBlock`-Free Source Realization** (`decodeReg`, `synthImageTable`,
   `synthPreimageTable`, `synthProbTable`, `synthRatioTable`, `universal_source_table_synthesis`):
   Synthesizes all four primitive tables for any `G : GrandRepresentation S κ`, any slot lookup
   `lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)`, and any numerical fields
   `D : GrandNumericalFields n κ` satisfying capacity bounds, certifying `General.Matches`,
   `GrandDAGScan.MatchesLookup G lookup image pre`, and `GrandDAGCounts.fields n κ prob ratio = D`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLookupTableSynthesis
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix GrandDAGScan FixedAngle GrandObserved

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open GrandDAGConcreteTableInstances GrandDAGTableHostBill
open scoped BigOperators Classical

/-! ## 1. Arbitrary Constant Bit-Vector & Dyadic Pair Tables -/

/-- Exact LSB integer evaluation of `GrandDAGScan.bits b v`: the `b`-bit LSB truncation
of `v` evaluates to `v % 2 ^ b`. -/
theorem booleanWordLSBValue_bits (b v : ℕ) :
    booleanWordLSBValue b (GrandDAGScan.bits b v) = v % 2 ^ b := by
  induction b generalizing v with
  | zero =>
    simp [boolean_word_lsb_value]
    omega
  | succ b ih =>
    have hrec : booleanWordLSBValue (b + 1) (GrandDAGScan.bits (b + 1) v) =
        (if v.testBit 0 then 1 else 0) +
          2 * booleanWordLSBValue b (GrandDAGScan.bits b (v / 2)) := by
      rw [boolean_word_lsb_value, Fin.sum_univ_succ, boolean_word_lsb_value, Finset.mul_sum]
      simp only [GrandDAGScan.bits, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        Nat.testBit_succ, pow_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    rw [hrec, ih (v / 2), Nat.testBit_zero]
    have hbit : (if decide (v % 2 = 1) = true then 1 else 0) = v % 2 := by
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    rw [hbit, pow_succ']
    have hdiv := Nat.div_add_mod v 2
    have hdiv2 := Nat.div_add_mod (v / 2) (2 ^ b)
    have hlt : (v / 2) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
    have hlt2 : v % 2 + 2 * ((v / 2) % 2 ^ b) < 2 * 2 ^ b := by omega
    have heq : v = (2 * 2 ^ b) * ((v / 2) / 2 ^ b) + (v % 2 + 2 * ((v / 2) % 2 ^ b)) := by
      linarith
    conv_rhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

/-- When `v < 2 ^ b`, `booleanWordLSBValue b (GrandDAGScan.bits b v) = v`. -/
@[simp] theorem booleanWordLSBValue_bits_of_lt (b v : ℕ) (hv : v < 2 ^ b) :
    booleanWordLSBValue b (GrandDAGScan.bits b v) = v := by
  rw [booleanWordLSBValue_bits, Nat.mod_eq_of_lt hv]

/-- Wire selector for `wordBlock`: maps output bit `i` to the constant-`true` node `.inr ()`
when `w i = true`, and to the constant-`false` node `.inl (.inr ())` when `w i = false`. -/
def wordSelector (m o : ℕ) (w : Reg o) (i : Fin o) : (Fin m ⊕ Unit) ⊕ Unit :=
  if w i then .inr () else .inl (.inr ())

/-- Semantic `GrandDAGBlock` emitting an arbitrary constant bit vector `w : Reg o`
using `2` constant nodes. -/
def wordBlock (m o : ℕ) (w : Reg o) : GrandDAGBlock m (Fin o) :=
  (((GrandDAGBlock.input m).push (.constant false)).push (.constant true)).select
    (wordSelector m o w)

/-- Finite `TableBlock` counterpart of `wordBlock m o w`, constructed without `TableBlock.ofBlock`. -/
def wordTable (m o : ℕ) (w : Reg o) : TableBlock m o :=
  let e0 := ((WireEnum.fin m).sum WireEnum.unit).sum WireEnum.unit
  (((TableBlock.input m).push (.constant false)).push (.constant true)).select
    (fun i : Fin o => e0.toFin (wordSelector m o w i))

@[simp] theorem wordBlock_nodes (m o : ℕ) (w : Reg o) :
    (wordBlock m o w).nodes = 2 := rfl

@[simp] theorem wordTable_nodes (m o : ℕ) (w : Reg o) :
    (wordTable m o w).nodes = 2 := rfl

/-- `wordTable m o w` matches `wordBlock m o w` under `WireEnum.fin o`. -/
theorem matches_wordTable (m o : ℕ) (w : Reg o) :
    General.Matches (WireEnum.fin o) (wordTable m o w) (wordBlock m o w) := by
  have h1 := TableBlock.matches_push (WireEnum.fin m) (TableBlock.input m)
    (GrandDAGBlock.input m) (.constant false) (TableBlock.matches_input m)
  have h2 := TableBlock.matches_push ((WireEnum.fin m).sum WireEnum.unit) _ _
    (.constant true) h1
  exact TableBlock.matches_select (((WireEnum.fin m).sum WireEnum.unit).sum WireEnum.unit)
    (WireEnum.fin o) _ _ (wordSelector m o w) h2

@[simp] theorem wordBlock_value (m o : ℕ) (w : Reg o) (x : Reg m) (i : Fin o) :
    (wordBlock m o w).value x i = w i := by
  by_cases h : w i = true <;>
    simp [wordBlock, wordSelector, h, GrandDAGBlock.Op.value]

@[simp] theorem wordBlock_value_eq (m o : ℕ) (w : Reg o) (x : Reg m) :
    (wordBlock m o w).value x = w := by
  funext i
  exact wordBlock_value m o w x i

/-- Concatenated `2 * B`-bit representation of a numerator/denominator pair `(num, den)`. -/
def pairWordBits (B num den : ℕ) : Reg (2 * B) :=
  GrandDAGCounts.pair B (GrandDAGScan.bits B num) (GrandDAGScan.bits B den)

/-- Semantic `GrandDAGBlock` emitting the `2 * B`-bit pair `(num, den)` using `2` nodes. -/
def pairWordBlock (m B num den : ℕ) : GrandDAGBlock m (Fin (2 * B)) :=
  wordBlock m (2 * B) (pairWordBits B num den)

/-- Finite `TableBlock` counterpart of `pairWordBlock m B num den`, constructed without
`TableBlock.ofBlock`. -/
def pairWordTable (m B num den : ℕ) : TableBlock m (2 * B) :=
  wordTable m (2 * B) (pairWordBits B num den)

@[simp] theorem pairWordBlock_nodes (m B num den : ℕ) :
    (pairWordBlock m B num den).nodes = 2 := rfl

@[simp] theorem pairWordTable_nodes (m B num den : ℕ) :
    (pairWordTable m B num den).nodes = 2 := rfl

/-- `pairWordTable m B num den` matches `pairWordBlock m B num den` under `WireEnum.fin (2 * B)`. -/
theorem matches_pairWordTable (m B num den : ℕ) :
    General.Matches (WireEnum.fin (2 * B))
      (pairWordTable m B num den) (pairWordBlock m B num den) :=
  matches_wordTable m (2 * B) (pairWordBits B num den)

@[simp] theorem pair_comp_lo {α : Type} (w : ℕ) (a b : Fin w → α) :
    GrandDAGCounts.pair w a b ∘ GrandDAGCounts.lo w = a := by
  funext i
  simp [GrandDAGCounts.pair, GrandDAGCounts.lo, i.isLt]

@[simp] theorem pair_comp_hi {α : Type} (w : ℕ) (a b : Fin w → α) :
    GrandDAGCounts.pair w a b ∘ GrandDAGCounts.hi w = b := by
  funext i
  have hlt : ¬ (w + i.val < w) := by omega
  simp [GrandDAGCounts.pair, GrandDAGCounts.hi, hlt]

/-- `GrandDAGCounts.decodePair` on `pairWordBits B num den` recovers `(num % 2 ^ B, den % 2 ^ B)`. -/
@[simp] theorem decodePair_pairWordBits (B num den : ℕ) :
    GrandDAGCounts.decodePair (pairWordBits B num den) = (num % 2 ^ B, den % 2 ^ B) := by
  simp [GrandDAGCounts.decodePair, pairWordBits, booleanWordLSBValue_bits]

/-- `pairWordBlock m B num den` decodes to `(num % 2 ^ B, den % 2 ^ B)` on every input `x`. -/
theorem pairWordBlock_decodePair (m B num den : ℕ) (x : Reg m) :
    GrandDAGCounts.decodePair ((pairWordBlock m B num den).value x) =
      (num % 2 ^ B, den % 2 ^ B) := by
  simp [pairWordBlock]

/-- When `num < 2 ^ B` and `den < 2 ^ B`, `pairWordBlock m B num den` decodes to `(num, den)`. -/
theorem pairWordBlock_decodePair_of_lt (m B num den : ℕ)
    (hnum : num < 2 ^ B) (hden : den < 2 ^ B) (x : Reg m) :
    GrandDAGCounts.decodePair ((pairWordBlock m B num den).value x) = (num, den) := by
  rw [pairWordBlock_decodePair, Nat.mod_eq_of_lt hnum, Nat.mod_eq_of_lt hden]

/-! ## 2. Wire-Permutation Image & Preimage Tables -/

/-- Wire-permutation image semantic `GrandDAGBlock` with `0` internal nodes. -/
def permImageBlock (m R : ℕ) (σ : Equiv.Perm (Fin m)) : GrandDAGBlock (m + R) (Fin m) :=
  (GrandDAGBlock.input (m + R)).select (fun i : Fin m => Fin.castAdd R (σ i))

/-- Finite `TableBlock` counterpart of `permImageBlock m R σ` (`0` internal nodes). -/
def permImageTable (m R : ℕ) (σ : Equiv.Perm (Fin m)) : TableBlock (m + R) m :=
  (TableBlock.input (m + R)).select (fun i : Fin m => Fin.castAdd R (σ i))

@[simp] theorem permImageBlock_nodes (m R : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permImageBlock m R σ).nodes = 0 := rfl

@[simp] theorem permImageTable_nodes (m R : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permImageTable m R σ).nodes = 0 := rfl

/-- `permImageTable m R σ` matches `permImageBlock m R σ` under `WireEnum.fin m`. -/
theorem matches_permImageTable (m R : ℕ) (σ : Equiv.Perm (Fin m)) :
    General.Matches (WireEnum.fin m) (permImageTable m R σ) (permImageBlock m R σ) :=
  TableBlock.matches_select (WireEnum.fin (m + R)) (WireEnum.fin m)
    (TableBlock.input (m + R)) (GrandDAGBlock.input (m + R))
    (fun i : Fin m => Fin.castAdd R (σ i)) (TableBlock.matches_input (m + R))

@[simp] theorem permImageBlock_value (m R : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Reg (m + R)) (i : Fin m) :
    (permImageBlock m R σ).value x i = x (Fin.castAdd R (σ i)) := rfl

/-- Selector for `permPreimageBlock`: output `0` is `.inr ()` (`true`), and output `i.succ`
selects state input wire `σ.symm i`. -/
def permPreimageSelector (m R J : ℕ) (σ : Equiv.Perm (Fin m)) (k : Fin (m + 1)) :
    Fin (m + R + J) ⊕ Unit :=
  Fin.cases (.inr ()) (fun i : Fin m => .inl (Fin.castAdd J (Fin.castAdd R (σ.symm i)))) k

/-- Wire-permutation preimage semantic `GrandDAGBlock` (`1` internal node). -/
def permPreimageBlock (m R J : ℕ) (σ : Equiv.Perm (Fin m)) : GrandDAGScan.Preimage m R J :=
  ((GrandDAGBlock.input (m + R + J)).push (.constant true)).select
    (permPreimageSelector m R J σ)

/-- Finite `TableBlock` counterpart of `permPreimageBlock m R J σ` (`1` internal node). -/
def permPreimageTable (m R J : ℕ) (σ : Equiv.Perm (Fin m)) : TableBlock (m + R + J) (m + 1) :=
  let e0 := (WireEnum.fin (m + R + J)).sum WireEnum.unit
  ((TableBlock.input (m + R + J)).push (.constant true)).select
    (fun k : Fin (m + 1) => e0.toFin (permPreimageSelector m R J σ k))

@[simp] theorem permPreimageBlock_nodes (m R J : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permPreimageBlock m R J σ).nodes = 1 := rfl

@[simp] theorem permPreimageTable_nodes (m R J : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permPreimageTable m R J σ).nodes = 1 := rfl

/-- `permPreimageTable m R J σ` matches `permPreimageBlock m R J σ` under `WireEnum.fin (m + 1)`. -/
theorem matches_permPreimageTable (m R J : ℕ) (σ : Equiv.Perm (Fin m)) :
    General.Matches (WireEnum.fin (m + 1))
      (permPreimageTable m R J σ) (permPreimageBlock m R J σ) := by
  have hp := TableBlock.matches_push (WireEnum.fin (m + R + J))
    (TableBlock.input (m + R + J)) (GrandDAGBlock.input (m + R + J))
    (.constant true) (TableBlock.matches_input (m + R + J))
  exact TableBlock.matches_select ((WireEnum.fin (m + R + J)).sum WireEnum.unit)
    (WireEnum.fin (m + 1)) _ _ (permPreimageSelector m R J σ) hp

@[simp] theorem permPreimageBlock_value_zero (m R J : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Reg (m + R + J)) :
    (permPreimageBlock m R J σ).value x 0 = true := by
  simp [permPreimageBlock, permPreimageSelector, GrandDAGBlock.Op.value]

@[simp] theorem permPreimageBlock_value_succ (m R J : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Reg (m + R + J)) (i : Fin m) :
    (permPreimageBlock m R J σ).value x i.succ =
      x (Fin.castAdd J (Fin.castAdd R (σ.symm i))) := by
  simp [permPreimageBlock, permPreimageSelector]

/-- Any grand representation and slot lookup acting by wire permutation `σ : Equiv.Perm (Fin m)`
satisfy `GrandDAGScan.MatchesLookup` with respect to `permImageBlock m R σ` and
`permPreimageBlock m R J σ`. -/
theorem matchesLookup_perm {n κ m R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (σ : Equiv.Perm (Fin m))
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (himg : ∀ r x i, GrandDAGScan.bits m (G.image r x).val i = GrandDAGScan.bits m x.val (σ i))
    (hlookup_some : ∀ a r j, (lookup a r j).isSome = true)
    (hlookup_bits : ∀ a r j x, lookup a r j = some x →
      ∀ i, GrandDAGScan.bits m x.val i = GrandDAGScan.bits m a.val (σ.symm i)) :
    GrandDAGScan.MatchesLookup G lookup
      (permImageBlock m R σ) (permPreimageBlock m R J σ) where
  state_capacity := hN
  seed_capacity := hR
  image_value := fun r x i => by
    rw [himg r x i]
    simp [GrandDAGScan.stateSeed]
  pre_flag := fun a r j => by
    rw [hlookup_some a r j, permPreimageBlock_value_zero]
  pre_raw := fun a r j x hx i => by
    rw [hlookup_bits a r j x hx i]
    simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]

/-! ## 3. Input-Bit Table Multiplexer & Universal Decision-Tree Synthesizer -/

/-- Multiplex two `GrandDAGBlock m (Fin o)` blocks `gTrue` and `gFalse` on input wire `c : Fin m`. -/
def muxBlocks {m o : ℕ} (c : Fin m)
    (gTrue gFalse : GrandDAGBlock m (Fin o)) : GrandDAGBlock m (Fin o) :=
  let g1 := (GrandDAGBlock.input m).splice gTrue id
  let g2 := g1.splice gFalse Sum.inl
  let g3 := GrandDAGCounts.mux g2 (fun j : Fin o => .inl (.inr j)) (fun j : Fin o => .inr j)
    (.inl (.inl c))
  g3.select Sum.inr

/-- Multiplex two `TableBlock m o` tables `tTrue` and `tFalse` on input wire `c : Fin m`,
constructed purely from `TableBlock.input`, `TableBlock.splice`, `TableBlock.mux`, and
`TableBlock.select` without `TableBlock.ofBlock`. -/
def muxTables {m o : ℕ} (c : Fin m)
    (tTrue tFalse : TableBlock m o) : TableBlock m o :=
  let e1 := (WireEnum.fin m).sum (WireEnum.fin o)
  let e2 := e1.sum (WireEnum.fin o)
  let e3 := e2.sum (WireEnum.fin o)
  let t1 := (TableBlock.input m).splice tTrue id
  let t2 := t1.splice tFalse (fun i : Fin m => e1.toFin (.inl i))
  let t3 := t2.mux (e2.toFin ∘ (fun j : Fin o => .inl (.inr j)))
    (e2.toFin ∘ (fun j : Fin o => .inr j)) (e2.toFin (.inl (.inl c)))
  t3.select (fun j : Fin o => e3.toFin (.inr j))

@[simp] theorem muxBlocks_nodes {m o : ℕ} (c : Fin m)
    (gTrue gFalse : GrandDAGBlock m (Fin o)) :
    (muxBlocks c gTrue gFalse).nodes = gTrue.nodes + gFalse.nodes + 3 * o := by
  simp [muxBlocks, GrandDAGBlock.input]

@[simp] theorem muxTables_nodes {m o : ℕ} (c : Fin m)
    (tTrue tFalse : TableBlock m o) :
    (muxTables c tTrue tFalse).nodes = tTrue.nodes + tFalse.nodes + 3 * o := by
  simp [muxTables]

/-- `muxTables c tTrue tFalse` matches `muxBlocks c gTrue gFalse` whenever `tTrue` matches `gTrue`
and `tFalse` matches `gFalse`. -/
theorem matches_muxTables {m o : ℕ} (c : Fin m)
    (tTrue tFalse : TableBlock m o) (gTrue gFalse : GrandDAGBlock m (Fin o))
    (hTrue : General.Matches (WireEnum.fin o) tTrue gTrue)
    (hFalse : General.Matches (WireEnum.fin o) tFalse gFalse) :
    General.Matches (WireEnum.fin o)
      (muxTables c tTrue tFalse) (muxBlocks c gTrue gFalse) := by
  let e1 := (WireEnum.fin m).sum (WireEnum.fin o)
  let e2 := e1.sum (WireEnum.fin o)
  let e3 := e2.sum (WireEnum.fin o)
  have h1 : General.Matches e1 ((TableBlock.input m).splice tTrue id)
      ((GrandDAGBlock.input m).splice gTrue id) :=
    TableBlock.matches_splice (WireEnum.fin m) (WireEnum.fin o)
      (TableBlock.input m) (GrandDAGBlock.input m) tTrue gTrue id
      (TableBlock.matches_input m) hTrue
  have h2 : General.Matches e2
      (((TableBlock.input m).splice tTrue id).splice tFalse (fun i => e1.toFin (.inl i)))
      (((GrandDAGBlock.input m).splice gTrue id).splice gFalse Sum.inl) :=
    TableBlock.matches_splice e1 (WireEnum.fin o) _ _ tFalse gFalse Sum.inl h1 hFalse
  have h3 := TableBlock.matches_mux e2 _ _
    (fun j : Fin o => .inl (.inr j)) (fun j : Fin o => .inr j) (.inl (.inl c)) h2
  exact TableBlock.matches_select e3 (WireEnum.fin o) _ _ Sum.inr h3

@[simp] theorem muxBlocks_value {m o : ℕ} (c : Fin m)
    (gTrue gFalse : GrandDAGBlock m (Fin o)) (x : Reg m) :
    (muxBlocks c gTrue gFalse).value x =
      if x c then gTrue.value x else gFalse.value x := by
  dsimp only [muxBlocks]
  rw [GrandDAGBlock.value_select]
  change (fun j : Fin o => (GrandDAGCounts.mux
    (((GrandDAGBlock.input m).splice gTrue id).splice gFalse Sum.inl)
    (fun j : Fin o => .inl (.inr j)) (fun j : Fin o => .inr j) (.inl (.inl c))).value x (.inr j)) = _
  rw [GrandDAGCounts.value_mux_right]
  have hc : (((GrandDAGBlock.input m).splice gTrue id).splice gFalse Sum.inl).value x
      (.inl (.inl c)) = x c := by simp
  have hT : (((GrandDAGBlock.input m).splice gTrue id).splice gFalse Sum.inl).value x ∘
      (fun j : Fin o => .inl (.inr j)) = gTrue.value x := by
    funext j
    simp
  have hF : (((GrandDAGBlock.input m).splice gTrue id).splice gFalse Sum.inl).value x ∘
      (fun j : Fin o => .inr j) = gFalse.value x := by
    have hin : ((GrandDAGBlock.input m).splice gTrue id).value x ∘ Sum.inl = x := by
      funext i
      simp
    funext j
    simp [hin]
  rw [hc, hT, hF]

/-- Update bit `c` of a Boolean register `x : Reg m` to `v`. -/
def updateReg {m : ℕ} (x : Reg m) (c : Fin m) (v : Bool) : Reg m :=
  fun i => if i = c then v else x i

/-- Project a Boolean register `x : Reg m` onto its first `d` coordinates, zeroing coordinates
`i.val ≥ d`. -/
def zeroAbove (m d : ℕ) (x : Reg m) : Reg m :=
  fun i => if i.val < d then x i else false

@[simp] theorem zeroAbove_zero (m : ℕ) (x : Reg m) :
    zeroAbove m 0 x = fun _ => false := by
  funext i
  simp [zeroAbove]

@[simp] theorem zeroAbove_self (m : ℕ) (x : Reg m) :
    zeroAbove m m x = x := by
  funext i
  simp [zeroAbove, i.isLt]

theorem updateReg_zeroAbove {m d : ℕ} (hd : d + 1 ≤ m) (x : Reg m) :
    updateReg (zeroAbove m d x) ⟨d, hd⟩ (x ⟨d, hd⟩) = zeroAbove m (d + 1) x := by
  funext i
  dsimp only [updateReg, zeroAbove]
  by_cases hi : i = ⟨d, hd⟩
  · subst hi
    simp
  · have hval : i.val ≠ d := fun h => hi (Fin.ext h)
    have hiff : i.val < d ↔ i.val < d + 1 := by omega
    simp [hi, hiff]

/-- Decision-tree synthesis of a `GrandDAGBlock m (Fin o)` over the first `d ≤ m` input bits. -/
def synthByBitsBlock (m o : ℕ) : (d : ℕ) → d ≤ m → (Reg m → Reg o) → GrandDAGBlock m (Fin o)
  | 0, _, f => wordBlock m o (f (fun _ => false))
  | d + 1, hd, f =>
      let c : Fin m := ⟨d, hd⟩
      muxBlocks c
        (synthByBitsBlock m o d (Nat.le_of_succ_le hd) (fun x => f (updateReg x c true)))
        (synthByBitsBlock m o d (Nat.le_of_succ_le hd) (fun x => f (updateReg x c false)))

/-- Decision-tree synthesis of a `TableBlock m o` over the first `d ≤ m` input bits,
constructed without `TableBlock.ofBlock`. -/
def synthByBitsTable (m o : ℕ) : (d : ℕ) → d ≤ m → (Reg m → Reg o) → TableBlock m o
  | 0, _, f => wordTable m o (f (fun _ => false))
  | d + 1, hd, f =>
      let c : Fin m := ⟨d, hd⟩
      muxTables c
        (synthByBitsTable m o d (Nat.le_of_succ_le hd) (fun x => f (updateReg x c true)))
        (synthByBitsTable m o d (Nat.le_of_succ_le hd) (fun x => f (updateReg x c false)))

/-- Exact internal node count of `synthByBitsBlock m o d hd f` and `synthByBitsTable m o d hd f`. -/
def treeSynthNodes (o : ℕ) : ℕ → ℕ
  | 0 => 2
  | d + 1 => treeSynthNodes o d + treeSynthNodes o d + 3 * o

@[simp] theorem synthByBitsBlock_nodes (m o d : ℕ) (hd : d ≤ m) (f : Reg m → Reg o) :
    (synthByBitsBlock m o d hd f).nodes = treeSynthNodes o d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp [synthByBitsBlock, treeSynthNodes, ih]

@[simp] theorem synthByBitsTable_nodes (m o d : ℕ) (hd : d ≤ m) (f : Reg m → Reg o) :
    (synthByBitsTable m o d hd f).nodes = treeSynthNodes o d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp [synthByBitsTable, treeSynthNodes, ih]

/-- Exact linear-exponential identity: `treeSynthNodes o d + 3 * o = 2 ^ d * (3 * o + 2)`. -/
theorem treeSynthNodes_add_eq (o d : ℕ) :
    treeSynthNodes o d + 3 * o = 2 ^ d * (3 * o + 2) := by
  induction d with
  | zero =>
    simp [treeSynthNodes]
    omega
  | succ d ih =>
    dsimp only [treeSynthNodes]
    calc
      treeSynthNodes o d + treeSynthNodes o d + 3 * o + 3 * o
        = (treeSynthNodes o d + 3 * o) + (treeSynthNodes o d + 3 * o) := by omega
      _ = 2 ^ d * (3 * o + 2) + 2 ^ d * (3 * o + 2) := by rw [ih]
      _ = 2 ^ (d + 1) * (3 * o + 2) := by ring

/-- Upper bound on `treeSynthNodes o d`: at most `2 ^ d * (3 * o + 2)` internal nodes. -/
theorem treeSynthNodes_le (o d : ℕ) :
    treeSynthNodes o d ≤ 2 ^ d * (3 * o + 2) := by
  have h := treeSynthNodes_add_eq o d
  omega

/-- `synthByBitsTable m o d hd f` matches `synthByBitsBlock m o d hd f` under `WireEnum.fin o`. -/
theorem matches_synthByBitsTable (m o d : ℕ) (hd : d ≤ m) (f : Reg m → Reg o) :
    General.Matches (WireEnum.fin o)
      (synthByBitsTable m o d hd f) (synthByBitsBlock m o d hd f) := by
  induction d generalizing f with
  | zero =>
    exact matches_wordTable m o (f (fun _ => false))
  | succ d ih =>
    exact matches_muxTables ⟨d, hd⟩ _ _ _ _
      (ih (Nat.le_of_succ_le hd) _)
      (ih (Nat.le_of_succ_le hd) _)

/-- Classical evaluation of `synthByBitsBlock m o d hd f` on input `x` equals `f (zeroAbove m d x)`. -/
theorem synthByBitsBlock_value (m o d : ℕ) (hd : d ≤ m) (f : Reg m → Reg o) (x : Reg m) :
    (synthByBitsBlock m o d hd f).value x = f (zeroAbove m d x) := by
  induction d generalizing f with
  | zero =>
    simp [synthByBitsBlock]
  | succ d ih =>
    dsimp only [synthByBitsBlock]
    rw [muxBlocks_value, ih, ih]
    cases hxc : x ⟨d, hd⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hxc, updateReg_zeroAbove hd x]
    · simp only [↓reduceIte]
      rw [← hxc, updateReg_zeroAbove hd x]

/-- Universal `GrandDAGBlock` synthesizer for any Boolean vector function `f : Reg m → Reg o`. -/
def synthBlock (m o : ℕ) (f : Reg m → Reg o) : GrandDAGBlock m (Fin o) :=
  synthByBitsBlock m o m (Nat.le_refl m) f

/-- Universal `ofBlock`-free `TableBlock` synthesizer for any Boolean vector function
`f : Reg m → Reg o`. -/
def synthTable (m o : ℕ) (f : Reg m → Reg o) : TableBlock m o :=
  synthByBitsTable m o m (Nat.le_refl m) f

@[simp] theorem synthBlock_nodes (m o : ℕ) (f : Reg m → Reg o) :
    (synthBlock m o f).nodes = treeSynthNodes o m :=
  synthByBitsBlock_nodes m o m (Nat.le_refl m) f

@[simp] theorem synthTable_nodes (m o : ℕ) (f : Reg m → Reg o) :
    (synthTable m o f).nodes = treeSynthNodes o m :=
  synthByBitsTable_nodes m o m (Nat.le_refl m) f

theorem synthBlock_nodes_le (m o : ℕ) (f : Reg m → Reg o) :
    (synthBlock m o f).nodes ≤ 2 ^ m * (3 * o + 2) := by
  rw [synthBlock_nodes]
  exact treeSynthNodes_le o m

theorem synthTable_nodes_le (m o : ℕ) (f : Reg m → Reg o) :
    (synthTable m o f).nodes ≤ 2 ^ m * (3 * o + 2) := by
  rw [synthTable_nodes]
  exact treeSynthNodes_le o m

/-- `synthTable m o f` matches `synthBlock m o f` under `WireEnum.fin o` for every `f : Reg m → Reg o`. -/
theorem matches_synthTable (m o : ℕ) (f : Reg m → Reg o) :
    General.Matches (WireEnum.fin o) (synthTable m o f) (synthBlock m o f) :=
  matches_synthByBitsTable m o m (Nat.le_refl m) f

/-- `synthBlock m o f` evaluates to `f x` on every input `x : Reg m`. -/
@[simp] theorem synthBlock_value (m o : ℕ) (f : Reg m → Reg o) (x : Reg m) :
    (synthBlock m o f).value x = f x := by
  rw [synthBlock, synthByBitsBlock_value, zeroAbove_self]

@[simp] theorem synthBlock_value_apply (m o : ℕ) (f : Reg m → Reg o) (x : Reg m) (i : Fin o) :
    (synthBlock m o f).value x i = f x i :=
  congrFun (synthBlock_value m o f x) i

/-- `synthTable m o f` evaluates to `f x i` on every input `x : Reg m` and output wire `i : Fin o`. -/
@[simp] theorem synthTable_value (m o : ℕ) (f : Reg m → Reg o) (x : Reg m) (i : Fin o) :
    (synthTable m o f).value x i = f x i := by
  rw [(matches_synthTable m o f).value_ofFin x i]
  exact synthBlock_value_apply m o f x i

/-- Descriptor bit-bill bound for `synthTable m o f`. -/
theorem synthTable_descriptorBitBound_le (m o : ℕ) (f : Reg m → Reg o) :
    descriptorBitBound (synthTable m o f) ≤
      tableBlockBitBill m (2 ^ m * (3 * o + 2)) o :=
  descriptorBitBound_le_of_nodes_le (synthTable m o f) (synthTable_nodes_le m o f)

/-! ## 4. Universal `ofBlock`-Free Source Realization -/

/-- Decode a `b`-bit LSB register `x : Reg b` into `Option (Fin n)`. -/
def decodeReg (n b : ℕ) (x : Reg b) : Option (Fin n) :=
  if h : booleanWordLSBValue b x < n then
    some ⟨booleanWordLSBValue b x, h⟩
  else
    none

/-- When `n ≤ 2 ^ b`, `decodeReg n b` is a left inverse to `GrandDAGScan.bits b` on `Fin n`. -/
@[simp] theorem decodeReg_bits {n b : ℕ} (hN : n ≤ 2 ^ b) (x : Fin n) :
    decodeReg n b (GrandDAGScan.bits b x.val) = some x := by
  have hx : x.val < 2 ^ b := lt_of_lt_of_le x.isLt hN
  simp [decodeReg, booleanWordLSBValue_bits_of_lt b x.val hx, x.isLt]

/-- Classical Boolean specification of the grand-source image map `G.image`. -/
def imageSpec {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) (w : Reg (m + R)) : Reg m :=
  match decodeReg n m (fun i => w (Fin.castAdd R i)),
        decodeReg κ R (fun i => w (Fin.natAdd m i)) with
  | some x, some r => GrandDAGScan.bits m (G.image r x).val
  | _, _ => fun _ => false

/-- Synthesized image `GrandDAGBlock` for `G : GrandRepresentation S κ`. -/
def synthImageBlock {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) : GrandDAGBlock (m + R) (Fin m) :=
  synthBlock (m + R) m (imageSpec G m R)

/-- Synthesized `ofBlock`-free image `TableBlock` for `G : GrandRepresentation S κ`. -/
def synthImageTable {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) : TableBlock (m + R) m :=
  synthTable (m + R) m (imageSpec G m R)

/-- Classical Boolean specification of a slot preimage lookup
`lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)`. -/
def preimageSpec {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (w : Reg (m + R + J)) : Reg (m + 1) :=
  match decodeReg n m (fun i => w (Fin.castAdd J (Fin.castAdd R i))),
        decodeReg κ R (fun i => w (Fin.castAdd J (Fin.natAdd m i))),
        decodeReg (2 ^ J) J (fun i => w (Fin.natAdd (m + R) i)) with
  | some a, some r, some j =>
      match lookup a r j with
      | some x => Fin.cases true (GrandDAGScan.bits m x.val)
      | none => fun _ => false
  | _, _, _ => fun _ => false

/-- Synthesized preimage `GrandDAGBlock` for `lookup`. -/
def synthPreimageBlock {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    GrandDAGScan.Preimage m R J :=
  synthBlock (m + R + J) (m + 1) (preimageSpec m R J lookup)

/-- Synthesized `ofBlock`-free preimage `TableBlock` for `lookup`. -/
def synthPreimageTable {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    TableBlock (m + R + J) (m + 1) :=
  synthTable (m + R + J) (m + 1) (preimageSpec m R J lookup)

/-- Classical Boolean specification of the seed-probability pair table for
`D : GrandNumericalFields n κ`. -/
def probSpec {n κ : ℕ} (D : GrandNumericalFields n κ) (R B : ℕ) (w : Reg R) : Reg (2 * B) :=
  match decodeReg κ R w with
  | some r => pairWordBits B (D.probability r).1 (D.probability r).2
  | none => fun _ => false

/-- Synthesized seed-probability `GrandDAGBlock` for `D : GrandNumericalFields n κ`. -/
def synthProbBlock {n κ : ℕ} (D : GrandNumericalFields n κ) (R B : ℕ) :
    GrandDAGBlock R (Fin (2 * B)) :=
  synthBlock R (2 * B) (probSpec D R B)

/-- Synthesized `ofBlock`-free seed-probability `TableBlock` for `D : GrandNumericalFields n κ`. -/
def synthProbTable {n κ : ℕ} (D : GrandNumericalFields n κ) (R B : ℕ) :
    TableBlock R (2 * B) :=
  synthTable R (2 * B) (probSpec D R B)

/-- Classical Boolean specification of the stationary-ratio pair table for
`D : GrandNumericalFields n κ`. -/
def ratioSpec {n κ : ℕ} (D : GrandNumericalFields n κ) (m B : ℕ) (w : Reg (2 * m)) :
    Reg (2 * B) :=
  match decodeReg n m (w ∘ GrandDAGCounts.lo m),
        decodeReg n m (w ∘ GrandDAGCounts.hi m) with
  | some x, some a => pairWordBits B (D.ratio x a).1 (D.ratio x a).2
  | _, _ => fun _ => false

/-- Synthesized stationary-ratio `GrandDAGBlock` for `D : GrandNumericalFields n κ`. -/
def synthRatioBlock {n κ : ℕ} (D : GrandNumericalFields n κ) (m B : ℕ) :
    GrandDAGBlock (2 * m) (Fin (2 * B)) :=
  synthBlock (2 * m) (2 * B) (ratioSpec D m B)

/-- Synthesized `ofBlock`-free stationary-ratio `TableBlock` for `D : GrandNumericalFields n κ`. -/
def synthRatioTable {n κ : ℕ} (D : GrandNumericalFields n κ) (m B : ℕ) :
    TableBlock (2 * m) (2 * B) :=
  synthTable (2 * m) (2 * B) (ratioSpec D m B)

theorem matches_synthImageTable {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) :
    General.Matches (WireEnum.fin m) (synthImageTable G m R) (synthImageBlock G m R) :=
  matches_synthTable (m + R) m (imageSpec G m R)

theorem matches_synthPreimageTable {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    General.Matches (WireEnum.fin (m + 1))
      (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup) :=
  matches_synthTable (m + R + J) (m + 1) (preimageSpec m R J lookup)

theorem matches_synthProbTable {n κ : ℕ} (D : GrandNumericalFields n κ) (R B : ℕ) :
    General.Matches (WireEnum.fin (2 * B)) (synthProbTable D R B) (synthProbBlock D R B) :=
  matches_synthTable R (2 * B) (probSpec D R B)

theorem matches_synthRatioTable {n κ : ℕ} (D : GrandNumericalFields n κ) (m B : ℕ) :
    General.Matches (WireEnum.fin (2 * B)) (synthRatioTable D m B) (synthRatioBlock D m B) :=
  matches_synthTable (2 * m) (2 * B) (ratioSpec D m B)

/-- Universal `MatchesLookup` theorem: for any `G : GrandRepresentation S κ` and any
`lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)` with `n ≤ 2 ^ m` and `κ ≤ 2 ^ R`,
`synthImageBlock G m R` and `synthPreimageBlock m R J lookup` satisfy
`GrandDAGScan.MatchesLookup G lookup`. -/
theorem matchesLookup_synth {n κ m R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R) :
    GrandDAGScan.MatchesLookup G lookup
      (synthImageBlock G m R) (synthPreimageBlock m R J lookup) where
  state_capacity := hN
  seed_capacity := hR
  image_value := fun r x i => by
    have hx : (fun k : Fin m => GrandDAGScan.stateSeed (b := m) (R := R) x r (Fin.castAdd R k)) =
        GrandDAGScan.bits m x.val := by
      funext k
      simp [GrandDAGScan.stateSeed]
    have hr : (fun k : Fin R => GrandDAGScan.stateSeed (b := m) (R := R) x r (Fin.natAdd m k)) =
        GrandDAGScan.bits R r.val := by
      funext k
      simp [GrandDAGScan.stateSeed]
    simp [synthImageBlock, imageSpec, hx, hr, decodeReg_bits hN, decodeReg_bits hR]
  pre_flag := fun a r j => by
    have ha : (fun k : Fin m =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.castAdd J (Fin.castAdd R k))) = GrandDAGScan.bits m a.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]
    have hr : (fun k : Fin R =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.castAdd J (Fin.natAdd m k))) = GrandDAGScan.bits R r.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]
    have hj : (fun k : Fin J =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.natAdd (m + R) k)) = GrandDAGScan.bits J j.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput]
    simp only [synthPreimageBlock, synthBlock_value_apply, preimageSpec, ha, hr, hj,
      decodeReg_bits hN, decodeReg_bits hR, decodeReg_bits (Nat.le_refl (2 ^ J))]
    cases lookup a r j <;> rfl
  pre_raw := fun a r j x hx i => by
    have ha : (fun k : Fin m =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.castAdd J (Fin.castAdd R k))) = GrandDAGScan.bits m a.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]
    have hr : (fun k : Fin R =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.castAdd J (Fin.natAdd m k))) = GrandDAGScan.bits R r.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]
    have hj : (fun k : Fin J =>
        GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j
          (Fin.natAdd (m + R) k)) = GrandDAGScan.bits J j.val := by
      funext k
      simp [GrandDAGScan.sourcePreInput]
    simp [synthPreimageBlock, preimageSpec, ha, hr, hj,
      decodeReg_bits hN, decodeReg_bits hR, decodeReg_bits (Nat.le_refl (2 ^ J)), hx]

/-- Universal numerical-field realization theorem: when all numerator/denominator pairs of
`D : GrandNumericalFields n κ` fit in `B` bits (`< 2 ^ B`), `GrandDAGCounts.fields` on
`synthProbBlock D R B` and `synthRatioBlock D m B` recovers `D` identically. -/
theorem fields_synthProb_synthRatio {n κ m B R : ℕ}
    (D : GrandNumericalFields n κ) (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) :
    GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (synthProbBlock D R B) (synthRatioBlock D m B) = D := by
  cases D with
  | mk probField ratioField =>
    dsimp only [GrandDAGCounts.fields]
    congr 1
    · funext r
      obtain ⟨h1, h2⟩ := hprob_lt r
      simp [synthProbBlock, probSpec, decodeReg_bits hR,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    · funext x a
      obtain ⟨h1, h2⟩ := hratio_lt x a
      simp [synthRatioBlock, ratioSpec, decodeReg_bits hN,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-- Master universal `ofBlock`-free source-table synthesis theorem:
for any `G : GrandRepresentation S κ`, any slot lookup
`lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)`, and any numerical fields
`D : GrandNumericalFields n κ` whose entries fit in `B` bits, the four synthesized tables
`(synthImageTable G m R, synthPreimageTable m R J lookup, synthProbTable D R B, synthRatioTable D m B)`
are constructed without `TableBlock.ofBlock` and satisfy:
1. All four `General.Matches` correspondence invariants,
2. `GrandDAGScan.MatchesLookup G lookup (synthImageBlock G m R) (synthPreimageBlock m R J lookup)`,
3. `GrandDAGCounts.fields n κ (synthProbBlock D R B) (synthRatioBlock D m B) = D`, and
4. Explicit exponential-in-bit-width node bounds:
   - `(synthImageTable G m R).nodes ≤ 2 ^ (m + R) * (3 * m + 2)`,
   - `(synthPreimageTable m R J lookup).nodes ≤ 2 ^ (m + R + J) * (3 * m + 5)`,
   - `(synthProbTable D R B).nodes ≤ 2 ^ R * (6 * B + 2)`,
   - `(synthRatioTable D m B).nodes ≤ 2 ^ (2 * m) * (6 * B + 2)`. -/
theorem universal_source_table_synthesis {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) :
    let imageT := synthImageTable G m R
    let image := synthImageBlock G m R
    let preT := synthPreimageTable m R J lookup
    let pre := synthPreimageBlock m R J lookup
    let probT := synthProbTable D R B
    let prob := synthProbBlock D R B
    let ratioT := synthRatioTable D m B
    let ratio := synthRatioBlock D m B
    General.Matches (WireEnum.fin m) imageT image ∧
      General.Matches (WireEnum.fin (m + 1)) preT pre ∧
      General.Matches (WireEnum.fin (2 * B)) probT prob ∧
      General.Matches (WireEnum.fin (2 * B)) ratioT ratio ∧
      GrandDAGScan.MatchesLookup G lookup image pre ∧
      GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
      imageT.nodes ≤ 2 ^ (m + R) * (3 * m + 2) ∧
      preT.nodes ≤ 2 ^ (m + R + J) * (3 * m + 5) ∧
      probT.nodes ≤ 2 ^ R * (6 * B + 2) ∧
      ratioT.nodes ≤ 2 ^ (2 * m) * (6 * B + 2) := by
  dsimp only
  have himg_le := synthTable_nodes_le (m + R) m (imageSpec G m R)
  have hpre_le := synthTable_nodes_le (m + R + J) (m + 1) (preimageSpec m R J lookup)
  have hpre_eq : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
  rw [hpre_eq] at hpre_le
  have hprob_le := synthTable_nodes_le R (2 * B) (probSpec D R B)
  have hprob_eq : 3 * (2 * B) + 2 = 6 * B + 2 := by omega
  rw [hprob_eq] at hprob_le
  have hratio_le := synthTable_nodes_le (2 * m) (2 * B) (ratioSpec D m B)
  rw [hprob_eq] at hratio_le
  exact ⟨matches_synthImageTable G m R,
    matches_synthPreimageTable m R J lookup,
    matches_synthProbTable D R B,
    matches_synthRatioTable D m B,
    matchesLookup_synth G lookup hN hR,
    fields_synthProb_synthRatio D hN hR hprob_lt hratio_lt,
    himg_le, hpre_le, hprob_le, hratio_le⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLookupTableSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export GrandDAGLookupTableSynthesis
  (booleanWordLSBValue_bits booleanWordLSBValue_bits_of_lt
   wordSelector wordBlock wordTable wordBlock_nodes wordTable_nodes
   matches_wordTable wordBlock_value wordBlock_value_eq
   pairWordBits pairWordBlock pairWordTable pairWordBlock_nodes pairWordTable_nodes
   matches_pairWordTable decodePair_pairWordBits
   pairWordBlock_decodePair pairWordBlock_decodePair_of_lt
   permImageBlock permImageTable permImageBlock_nodes permImageTable_nodes
   matches_permImageTable permImageBlock_value
   permPreimageSelector permPreimageBlock permPreimageTable
   permPreimageBlock_nodes permPreimageTable_nodes
   matches_permPreimageTable permPreimageBlock_value_zero permPreimageBlock_value_succ
   matchesLookup_perm
   muxBlocks muxTables muxBlocks_nodes muxTables_nodes
   matches_muxTables muxBlocks_value
   updateReg zeroAbove synthByBitsBlock synthByBitsTable
   treeSynthNodes synthByBitsBlock_nodes synthByBitsTable_nodes
   treeSynthNodes_add_eq treeSynthNodes_le
   matches_synthByBitsTable synthByBitsBlock_value
   synthBlock synthTable synthBlock_nodes synthTable_nodes
   synthBlock_nodes_le synthTable_nodes_le
   matches_synthTable synthBlock_value synthBlock_value_apply synthTable_value
   synthTable_descriptorBitBound_le
   decodeReg decodeReg_bits
   imageSpec synthImageBlock synthImageTable
   preimageSpec synthPreimageBlock synthPreimageTable
   probSpec synthProbBlock synthProbTable
   ratioSpec synthRatioBlock synthRatioTable
   matches_synthImageTable matches_synthPreimageTable
   matches_synthProbTable matches_synthRatioTable
   matchesLookup_synth fields_synthProb_synthRatio
   universal_source_table_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLookupTableSynthesis
  (booleanWordLSBValue_bits booleanWordLSBValue_bits_of_lt
   wordSelector wordBlock wordTable wordBlock_nodes wordTable_nodes
   matches_wordTable wordBlock_value wordBlock_value_eq
   pairWordBits pairWordBlock pairWordTable pairWordBlock_nodes pairWordTable_nodes
   matches_pairWordTable decodePair_pairWordBits
   pairWordBlock_decodePair pairWordBlock_decodePair_of_lt
   permImageBlock permImageTable permImageBlock_nodes permImageTable_nodes
   matches_permImageTable permImageBlock_value
   permPreimageSelector permPreimageBlock permPreimageTable
   permPreimageBlock_nodes permPreimageTable_nodes
   matches_permPreimageTable permPreimageBlock_value_zero permPreimageBlock_value_succ
   matchesLookup_perm
   muxBlocks muxTables muxBlocks_nodes muxTables_nodes
   matches_muxTables muxBlocks_value
   updateReg zeroAbove synthByBitsBlock synthByBitsTable
   treeSynthNodes synthByBitsBlock_nodes synthByBitsTable_nodes
   treeSynthNodes_add_eq treeSynthNodes_le
   matches_synthByBitsTable synthByBitsBlock_value
   synthBlock synthTable synthBlock_nodes synthTable_nodes
   synthBlock_nodes_le synthTable_nodes_le
   matches_synthTable synthBlock_value synthBlock_value_apply synthTable_value
   synthTable_descriptorBitBound_le
   decodeReg decodeReg_bits
   imageSpec synthImageBlock synthImageTable
   preimageSpec synthPreimageBlock synthPreimageTable
   probSpec synthProbBlock synthProbTable
   ratioSpec synthRatioBlock synthRatioTable
   matches_synthImageTable matches_synthPreimageTable
   matches_synthProbTable matches_synthRatioTable
   matchesLookup_synth fields_synthProb_synthRatio
   universal_source_table_synthesis)
end QuantumAlgorithmResearch.CouplingCPCharacterization
