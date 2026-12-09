import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSingletonPreparation
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Exact MSB-first streaming decision for the original 49/50 singleton coin.
The finite remainder and order are data; physical tape execution is separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinScanData
open FiniteBinaryCoin Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling DyadicSingletonPreparation

inductive Order where | less | equal | greater deriving DecidableEq,Fintype,Inhabited
abbrev State := Fin 50 × Order
def initial : State := (⟨49,by decide⟩,.equal)
def digit (r : Fin 50) : Bool := decide (25 ≤ r.val)
def nextOrder (o : Order) (bit threshold : Bool) : Order :=
 match o with
 | .less => .less
 | .greater => .greater
 | .equal => if bit=threshold then .equal else if bit then .greater else .less
def advance (s : State) (bit : Bool) : State :=
 (⟨(2*s.1.val)%50,Nat.mod_lt _ (by decide)⟩,nextOrder s.2 bit (digit s.1))
def scan (bits : List Bool) : State := bits.foldl advance initial
def output (bits : List Bool) : Bool := decide ((scan bits).2 = .less)
def value (bits : List Bool) : ℕ := bits.foldl (fun n bit => 2*n+(if bit then 1 else 0)) 0
def threshold (a : ℕ) : ℕ := 49*2^a/50
def remainder (a : ℕ) : ℕ := 49*2^a%50
def orderOf (x y : ℕ) : Order := if x<y then .less else if y<x then .greater else .equal

theorem counted_iff_threshold (a : ℕ) (bits : Reg a) :
 (counted singletonCDF a bits).1 = true ↔ 50*((bitVecEquiv a bits).val+1) ≤ 49*2^a := by
 simp only [counted,decide_eq_true_eq]
 rw [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.sampleCounted_interval singletonCDF a bits (0 : Fin 2)]
 change (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff singletonCDF a 0 ≤ (bitVecEquiv a bits).val ∧
   (bitVecEquiv a bits).val < Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff singletonCDF a 1) ↔ _
 rw [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff_zero]
 simp only [Nat.zero_le,true_and]
 rw [Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.cutoff,cumulative_one,Nat.lt_iff_add_one_le,Nat.le_floor_iff (by positivity)]
 simp only [Nat.cast_add,Nat.cast_one]
 constructor <;> intro h
 · have hq : (50:ℚ)*((bitVecEquiv a bits).val+1) ≤ 49*(2:ℚ)^a := by linarith
   exact_mod_cast hq
 · have hq : (50:ℚ)*((bitVecEquiv a bits).val+1) ≤ 49*(2:ℚ)^a := by exact_mod_cast h
   linarith

theorem counted_iff_index (a : ℕ) (bits : Reg a) :
 (counted singletonCDF a bits).1 = true ↔ (bitVecEquiv a bits).val < threshold a := by
 rw [counted_iff_threshold]
 unfold threshold
 omega

theorem scan_nil : scan [] = initial := rfl
theorem output_nil : output [] = false := rfl
theorem scan_snoc (bits : List Bool) (bit : Bool) : scan (bits++[bit])=advance (scan bits) bit := by
 simp [scan,List.foldl_append]

theorem value_snoc (bits : List Bool) (bit : Bool) :
 value (bits++[bit])=2*value bits+(if bit then 1 else 0) := by
 simp [value,List.foldl_append]

theorem remainder_lt (a : ℕ) : remainder a < 50 := Nat.mod_lt _ (by decide)

theorem threshold_succ (a : ℕ) :
 threshold (a+1)=2*threshold a+(if 25≤remainder a then 1 else 0) := by
 unfold threshold remainder
 rw [pow_succ]
 have hr:=Nat.mod_lt (49*2^a) (by decide : 0<50)
 have he:=Nat.mod_add_div (49*2^a) 50
 split_ifs <;> omega

theorem remainder_succ (a : ℕ) : remainder (a+1)=2*remainder a%50 := by
 unfold remainder
 rw [pow_succ]
 omega

theorem order_step (x y : ℕ) (bit thresholdBit : Bool) :
 nextOrder (orderOf x y) bit thresholdBit =
 orderOf (2*x+(if bit then 1 else 0)) (2*y+(if thresholdBit then 1 else 0)) := by
 cases bit <;> cases thresholdBit <;> simp only [orderOf,Bool.false_eq_true,↓reduceIte] <;>
  split_ifs <;> simp_all [nextOrder] <;> omega

theorem scan_spec (bits : List Bool) :
 (scan bits).1.val=remainder bits.length ∧
 (scan bits).2=orderOf (value bits) (threshold bits.length) := by
 induction bits using List.reverseRecOn with
 | nil => simp [scan,initial,remainder,threshold,value,orderOf]
 | append_singleton bits bit ih =>
  rw [scan_snoc]
  simp only [List.length_append,List.length_singleton]
  constructor
  · simp only [advance]
    rw [remainder_succ,ih.1]
  · simp only [advance]
    rw [ih.2,value_snoc,threshold_succ]
    have hd : digit (scan bits).1=decide (25≤remainder bits.length) := by
     simp only [digit,ih.1]
    rw [hd]
    simpa only [decide_eq_true_eq] using
     order_step (value bits) (threshold bits.length) bit (decide (25≤remainder bits.length))

theorem value_reg : ∀ (a : ℕ) (bits : Reg a), value (List.ofFn bits)=(bitVecEquiv a bits).val := by
 intro a
 induction a with
 | zero => intro bits; rfl
 | succ a ih =>
  intro bits
  rw [List.ofFn_succ',List.concat_eq_append,value_snoc,ih]
  have h : (bitVecEquiv (a+1) bits).val=(boolEquivFin2 (bits (Fin.last a))).val+
   2*(bitVecEquiv a (fun i=>bits i.castSucc)).val := rfl
  rw [h]
  cases hb : bits (Fin.last a) <;> simp [boolEquivFin2,Nat.add_comm]

theorem output_eq_counted (a : ℕ) (bits : Reg a) :
 output (List.ofFn bits)=(counted singletonCDF a bits).1 := by
 have hs:=scan_spec (List.ofFn bits)
 simp only [List.length_ofFn,value_reg] at hs
 cases h:(counted singletonCDF a bits).1 with
 | false =>
  have hn : ¬(bitVecEquiv a bits).val < threshold a := by
   intro hl
   have hh: (counted singletonCDF a bits).1=true := (counted_iff_index a bits).2 hl
   rw [h] at hh
   contradiction
  by_cases hg : threshold a < (bitVecEquiv a bits).val <;> simp [output,hs.2,orderOf,hn,hg]
 | true =>
  have hl : (bitVecEquiv a bits).val < threshold a := (counted_iff_index a bits).1 h
  simp [output,hs.2,orderOf,hl]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinScanData
