import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArithmetic
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCounts
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredRootConstruction
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual registered square roots by a scaled pinned bisection DAG. The
append-only backend feeds numerator and four times denominator to b rounds,
deriving the desired integer isqrt/rootCount from returned bits. This is not
Python's quotient/greedy CSE word. No correct-root certificate is an input. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredRoot
set_option autoImplicit false
set_option maxHeartbeats 500000

private theorem approx_bounds (A D k : ℕ) (h : A<D) :
    (booleanRootApprox A D k)^2*D ≤ A*2^(2*k) ∧
      A*2^(2*k) < (booleanRootApprox A D k+1)^2*D := by
  induction k with
  | zero => simpa [booleanRootApprox] using h
  | succ k ih =>
    have hp : 2^(2*(k+1))=4*2^(2*k) := by
      rw [Nat.mul_add,pow_add]
      norm_num
      ring
    have hl := Nat.mul_le_mul_left 4 ih.1
    have hh := Nat.mul_lt_mul_of_pos_left ih.2 (by decide : 0<4)
    simp only [booleanRootApprox]
    rw [hp]
    split_ifs with ht
    · constructor
      · simpa only [hp] using ht
      · nlinarith only [hh]
    · constructor
      · nlinarith only [hl]
      · have ht' := Nat.lt_of_not_ge ht
        nlinarith only [ht',hp]

private theorem quarter_isqrt (u v b : ℕ) (hv : 0<v) (hu : u≤v) (hb : 0<b) :
    booleanRootApprox u (4*v) b=Nat.sqrt (2^(2*b-2)*u/v) := by
  have hA : u<4*v := by omega
  have hr := approx_bounds u (4*v) b hA
  have hp : 2^(2*b)=4*2^(2*b-2) := by
    have he : 2*b=2+(2*b-2) := by omega
    rw [he,pow_add]
    norm_num
  rw [hp] at hr
  apply Nat.eq_sqrt'.mpr
  constructor
  · apply (Nat.le_div_iff_mul_le hv).mpr
    nlinarith only [hr.1]
  · apply (Nat.div_lt_iff_lt_mul hv).mpr
    nlinarith only [hr.2]



open GrandDAGBlock
open GrandDAGCounts
open scoped BigOperators

def rootBlock (w b : ℕ) : GrandDAGBlock (2*w) (Fin b) :=
  let p := booleanRootProgram w b
  ⟨p.nodes,p.graph,p.output⟩

def rootBlockImpl (w b : ℕ) : GrandDAGBlock (2*w) (Fin b) :=
  let p := RegisteredRootConstruction.program w b
  ⟨p.nodes,p.graph,p.output⟩

@[csimp] theorem rootBlock_compiler_eq : @rootBlock=@rootBlockImpl := by
  funext w b
  exact (congrArg (fun p : BooleanDAGWord (2*w) b =>
    (⟨p.nodes,p.graph,p.output⟩ : GrandDAGBlock (2*w) (Fin b)))
    (RegisteredRootConstruction.program_eq w b)).symm

private theorem value_rootBlock (w b : ℕ) (x : Reg (2*w)) :
    booleanWordLSBValue b ((rootBlock w b).value x) =
      booleanRootApprox (booleanWordLSBValue w (booleanWordAdderLeft w x))
        (booleanWordLSBValue w (booleanWordAdderRight w x)) b :=
  boolean_root_value w b x

attribute [local irreducible] booleanRootProgram

private theorem left_pair (w : ℕ) (a b : Reg w) :
    booleanWordAdderLeft w (booleanWordAdderInput w a b)=a := by
  funext i
  simp [booleanWordAdderLeft,booleanWordAdderInput,i.isLt]

private theorem right_pair (w : ℕ) (a b : Reg w) :
    booleanWordAdderRight w (booleanWordAdderInput w a b)=b := by
  funext i
  simp [booleanWordAdderRight,booleanWordAdderInput,show ¬w+i.val<w from by omega]

private theorem pad_value (w v : ℕ) (hw : w≤v) (x : Reg w) :
    booleanWordLSBValue v (pad w v x false)=booleanWordLSBValue w x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value]
  simp [pad]

private theorem shift_value (w k : ℕ) (x : Reg w) :
    booleanWordLSBValue (k+w) (shift w k x false)=2^k*booleanWordLSBValue w x := by
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value,Finset.mul_sum]
  simp only [shift,Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,
    if_false,zero_mul,Fin.val_natAdd,pow_add]
  simp only [Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  ring

def quarter {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι) (u v : Fin w → ι) (b : ℕ) :
    GrandDAGBlock m (ι ⊕ Fin b) :=
  let z := g.push (.constant false)
  let a : Fin (2+w) → ι ⊕ Unit := pad w (2+w) (Sum.inl ∘ u) (.inr ())
  let d : Fin (2+w) → ι ⊕ Unit := shift w 2 (Sum.inl ∘ v) (.inr ())
  (z.splice (rootBlock (2+w) b) (pair (2+w) a d)).select
    (Sum.elim (fun i => .inl (.inl i)) Sum.inr)

@[simp] theorem value_quarter_left {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) (x : Reg m) (i : ι) :
    (quarter g u v b).value x (.inl i)=g.value x i := by
  simp [quarter]

-- Uniform actual appended DAG output: raw data and legality, no root certificate.
theorem value_quarter_nat {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) (x : Reg m)
    (hv : 0<booleanWordLSBValue w (g.value x ∘ v))
    (hu : booleanWordLSBValue w (g.value x ∘ u)≤booleanWordLSBValue w (g.value x ∘ v))
    (hb : 0<b) :
    booleanWordLSBValue b (fun j => (quarter g u v b).value x (.inr j)) =
      Nat.sqrt (2^(2*b-2)*booleanWordLSBValue w (g.value x ∘ u)/
        booleanWordLSBValue w (g.value x ∘ v)) := by
  let z := g.push (.constant false)
  let a : Fin (2+w) → ι ⊕ Unit := pad w (2+w) (Sum.inl ∘ u) (.inr ())
  let d : Fin (2+w) → ι ⊕ Unit := shift w 2 (Sum.inl ∘ v) (.inr ())
  have ha : z.value x ∘ a=pad w (2+w) (g.value x ∘ u) false := by
    funext j
    dsimp only [a,pad,Function.comp_def]
    split_ifs <;> simp [z,Op.value]
  have hd : z.value x ∘ d=shift w 2 (g.value x ∘ v) false := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [d,shift,z,Op.value]
    · simp [d,shift,z]
  change booleanWordLSBValue b (fun j =>
    (z.splice (rootBlock (2+w) b) (pair (2+w) a d)).value x (.inr j))=_
  simp only [value_splice_right]
  change booleanWordLSBValue b ((rootBlock (2+w) b).value
    (z.value x ∘ pair (2+w) a d))=_
  rw [value_rootBlock,pair_map,left_pair,right_pair,ha,hd,pad_value w (2+w) (by omega),shift_value]
  norm_num only [pow_two] -- four is the actual low-two-zero shift
  exact quarter_isqrt _ _ _ hv hu hb


private theorem quotient_root_count (H u v : ℕ) (hv : 0<v) :
    Nat.sqrt (H^2*u/v)=Dyadic.rootCount H ((u : ℚ)/(v : ℚ)) := by
  let r := Nat.sqrt (H^2*u/v)
  let p : ℚ := (u : ℚ)/(v : ℚ)
  have hp : 0≤p := by dsimp [p]; positivity
  have hvR : (0 : ℝ)<v := by exact_mod_cast hv
  have hlo : r^2*v≤H^2*u := (Nat.le_div_iff_mul_le hv).mp (Nat.sqrt_le' _)
  have hhi : H^2*u<(r+1)^2*v := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_sqrt' _)
  have hpR : (0 : ℝ)≤(p : ℝ) := by exact_mod_cast hp
  have hpcast : (p : ℝ)=(u : ℝ)/(v : ℝ) := by simp [p]
  have hsq : ((H : ℝ)*Real.sqrt (p : ℝ))^2=(H : ℝ)^2*(u : ℝ)/(v : ℝ) := by
    rw [mul_pow,Real.sq_sqrt hpR,hpcast]
    ring
  have hlR : (r : ℝ)^2≤(H : ℝ)^2*(u : ℝ)/(v : ℝ) :=
    (le_div_iff₀ hvR).mpr (by exact_mod_cast hlo)
  have hhR : (H : ℝ)^2*(u : ℝ)/(v : ℝ)<((r : ℝ)+1)^2 :=
    (div_lt_iff₀ hvR).mpr (by exact_mod_cast hhi)
  have hn : 0≤(H : ℝ)*Real.sqrt (p : ℝ) := by positivity
  have hrn : (0 : ℝ)≤r := by positivity
  have hr : (r : ℝ)≤(H : ℝ)*Real.sqrt (p : ℝ) ∧
      (H : ℝ)*Real.sqrt (p : ℝ)<(r : ℝ)+1 := by
    constructor <;> nlinarith only [hsq,hlR,hhR,hn,hrn]
  have hold := Dyadic.rootCount_bounds H p hp
  change r=Dyadic.rootCount H p
  apply Nat.le_antisymm
  · by_contra h
    have hN : Dyadic.rootCount H p+1≤r := by omega
    have hR : (Dyadic.rootCount H p : ℝ)+1≤(r : ℝ) := by exact_mod_cast hN
    linarith only [hr.1,hold.2,hR]
  · by_contra h
    have hN : r+1≤Dyadic.rootCount H p := by omega
    have hR : (r : ℝ)+1≤(Dyadic.rootCount H p : ℝ) := by exact_mod_cast hN
    linarith only [hr.2,hold.1,hR]

-- Nonreduced rationals and the endpoint are derived from actual returned data.
theorem value_quarter_rootCount {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) (x : Reg m)
    (hv : 0<booleanWordLSBValue w (g.value x ∘ v))
    (hu : booleanWordLSBValue w (g.value x ∘ u)≤booleanWordLSBValue w (g.value x ∘ v))
    (hb : 0<b) :
    booleanWordLSBValue b (fun j => (quarter g u v b).value x (.inr j)) =
      Dyadic.rootCount (2^b/2) ((booleanWordLSBValue w (g.value x ∘ u) : ℚ)/
        (booleanWordLSBValue w (g.value x ∘ v) : ℚ)) := by
  rw [value_quarter_nat g u v b x hv hu hb]
  have hH : 2^b/2=2^(b-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    simp [pow_succ]
  have hp : 2^(2*b-2)=(2^b/2)^2 := by
    rw [hH,← pow_mul]
    congr 1
    omega
  rw [hp]
  exact quotient_root_count _ _ _ hv

@[simp] theorem nodes_quarter {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) :
    (quarter g u v b).nodes=g.nodes+1+(booleanRootProgram (2+w) b).nodes := rfl

theorem nodes_quarter_le {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) :
    (quarter g u v b).nodes≤g.nodes+3+128*b*(w+b+3)^2 := by
  have h := (boolean_root_resources (2+w) b).1
  rw [nodes_quarter]
  have he : 2+w+b+1=w+b+3 := by omega
  rw [he] at h
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredRoot
