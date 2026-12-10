import QuantumAlgorithmResearch.DenseHistory.RoundedPauliClock
import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite signed dyadic data for the retained actual Pauli chain. The producer
materializes field entries before bond entries, caches the actual integer
floor numerators once, and uses their natural absolute values as PREPARE
weights. It retains the common denominator 2^bits rather than multiplying
the reduced rational denominators. The floor is only applied to finite Rat
input; no inaccessible real coefficients or normalization are read.

The semantic scale is identified with the existing roundedNormalization,
and the same entry list reconstructs the existing rounded cut on n qubits.
The zero-mass branch proves only that this rounded cut is zero. Obtaining
the retained input, arithmetic, table storage, source SELECT construction,
and further implementation errors are not free and are not certified here.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliDyadicWeights

open FilteredEvolution
open FilteredEvolution.PauliChain
open scoped BigOperators

/-- A sparse physical field/bond tag; all retained wires belong to original n. -/
abbrev TermTag (n : ℕ) := Fin n ⊕ Fin (n-1)

structure Entry (n : ℕ) where
  tag : TermTag n
  numerator : ℤ
  deriving DecidableEq

structure Packet (n : ℕ) where
  entries : List (Entry n)
  denominator : ℕ
  deriving DecidableEq

/-- Finite rational floor, exactly the integer already used by dyadicRound. -/
def numerator (bits : ℕ) (x : ℚ) : ℤ := ⌊(2:ℚ)^bits*x⌋

def denominator (bits : ℕ) : ℕ := 2^bits

def retainedEntries (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) : List (Entry n) :=
  List.ofFn (fun j : Fin R =>
    ⟨.inl (Fin.castLE hRn j),numerator bits (h j.val)⟩) ++
  List.ofFn (fun j : Fin (R-1) =>
    ⟨.inr (Fin.castLE (Nat.sub_le_sub_right hRn 1) j),numerator bits (J j.val)⟩)

/-- The expensive finite numerator operations occur only in cached entries. -/
def produce (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) : Packet n :=
  let es := retainedEntries n R hRn bits h J
  ⟨es,denominator bits⟩

def weight {n : ℕ} (e : Entry n) : ℕ := e.numerator.natAbs

def negative {n : ℕ} (e : Entry n) : Bool := decide (e.numerator<0)

def weights {n : ℕ} (p : Packet n) : List ℕ := p.entries.map weight

def signs {n : ℕ} (p : Packet n) : List Bool := p.entries.map negative

def mass {n : ℕ} (p : Packet n) : ℕ := (weights p).sum

def scale {n : ℕ} (p : Packet n) : ℚ := (mass p:ℚ)/p.denominator

def coefficient {n : ℕ} (D : ℕ) (e : Entry n) : ℚ := (e.numerator:ℚ)/D

/-- Semantic Pauli word decoded from a compact sparse physical tag. -/
def word {n : ℕ} : TermTag n → PauliWord n
  | .inl j => singleWord n .X j.val
  | .inr j => bondWord n j.val

theorem denominator_pos (bits : ℕ) : 0<denominator bits := pow_pos (by decide) bits

theorem numerator_rounding (bits : ℕ) (x : ℚ) :
    (numerator bits x:ℚ)/(2:ℚ)^bits=Clock.dyadicRound bits x := rfl

/-- Optional integer-only evaluation bridge; negative inputs use Int division. -/
theorem numerator_eq_integer_division (bits : ℕ) (x : ℚ) :
    numerator bits x = (((2^bits:ℕ):ℤ)*x.num)/(x.den:ℤ) := by
  have hs : (2:ℚ)^bits*x = ((((2^bits:ℕ):ℤ)*x.num:ℤ):ℚ)/(x.den:ℚ) := by
    calc
      (2:ℚ)^bits*x = (2:ℚ)^bits*((x.num:ℚ)/(x.den:ℚ)) := by
        rw [x.num_div_den]
      _ = _ := by push_cast; ring
  rw [numerator,hs,Rat.floor_intCast_div_natCast]

theorem produce_denominator (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    (produce n R hRn bits h J).denominator=2^bits := rfl

theorem produce_denominator_pos (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    0<(produce n R hRn bits h J).denominator := denominator_pos bits

theorem lengths (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    (produce n R hRn bits h J).entries.length=R+(R-1) ∧
      (weights (produce n R hRn bits h J)).length=R+(R-1) ∧
      (signs (produce n R hRn bits h J)).length=R+(R-1) := by
  simp [produce,retainedEntries,weights,signs]

private theorem natAbs_cast (z : ℤ) : (z.natAbs:ℚ)=|(z:ℚ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun x : ℤ => (x:ℚ)) (Int.natCast_natAbs z)

theorem coefficient_abs {n : ℕ} (D : ℕ) (hD : 0<D) (e : Entry n) :
    |coefficient D e|=(weight e:ℚ)/D := by
  have hDq : (0:ℚ)<(D:ℚ) := by exact_mod_cast hD
  rw [coefficient,abs_div,abs_of_pos hDq]
  rw [← natAbs_cast]
  rfl

/-- The stored sign and natural weight recover the same actual coefficient. -/
theorem signed_weight {n : ℕ} (D : ℕ) (_hD : 0<D) (e : Entry n) :
    (if negative e then (-1:ℚ) else 1)*(weight e:ℚ)/D=coefficient D e := by
  by_cases hn : e.numerator<0
  · have hq : (e.numerator:ℚ)<0 := by exact_mod_cast hn
    simp [negative,hn,coefficient,weight,abs_of_neg hq]
  · have hq : (0:ℚ)≤e.numerator := by exact_mod_cast (le_of_not_gt hn)
    simp [negative,hn,coefficient,weight,abs_of_nonneg hq]

theorem field_entry_coefficient (n R : ℕ) (hRn : R≤n) (bits : ℕ)
    (h _J : ℕ → ℚ) (j : Fin R) :
    coefficient (denominator bits)
      (⟨.inl (Fin.castLE hRn j),numerator bits (h j.val)⟩ : Entry n)=
      roundedCoefficient bits h j.val := by
  simpa only [coefficient,denominator,Nat.cast_pow,Nat.cast_ofNat,roundedCoefficient] using
    numerator_rounding bits (h j.val)

theorem bond_entry_coefficient (n R : ℕ) (hRn : R≤n) (bits : ℕ)
    (_h J : ℕ → ℚ) (j : Fin (R-1)) :
    coefficient (denominator bits)
      (⟨.inr (Fin.castLE (Nat.sub_le_sub_right hRn 1) j),numerator bits (J j.val)⟩ : Entry n)=
      roundedCoefficient bits J j.val := by
  simpa only [coefficient,denominator,Nat.cast_pow,Nat.cast_ofNat,roundedCoefficient] using
    numerator_rounding bits (J j.val)

private theorem list_weight_mass {n : ℕ} (es : List (Entry n)) (D : ℕ) (hD : 0<D) :
    ((es.map weight).sum:ℚ)/D = (es.map (fun e => |coefficient D e|)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [← coefficient_abs D hD e,ih]

/-- The computed packet scale is the absolute mass of its actual entries. -/
theorem scale_absolute_mass {n : ℕ} (p : Packet n) (hD : 0<p.denominator) :
    scale p=(p.entries.map (fun e => |coefficient p.denominator e|)).sum :=
  list_weight_mass p.entries p.denominator hD

/-- Identifies the computed scale with the existing normalization, not a new
independently chosen scale or a supplied normalization certificate. -/
theorem scale_eq_roundedNormalization (n R : ℕ) (hRn : R≤n) (bits : ℕ)
    (h J : ℕ → ℚ) :
    scale (produce n R hRn bits h J)=roundedNormalization R bits h J := by
  rw [scale_absolute_mass _ (produce_denominator_pos n R hRn bits h J)]
  simp only [produce,retainedEntries,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  change (∑ j : Fin R, |coefficient (denominator bits)
      (⟨.inl (Fin.castLE hRn j),numerator bits (h j.val)⟩ : Entry n)|)+
    (∑ j : Fin (R-1), |coefficient (denominator bits)
      (⟨.inr (Fin.castLE (Nat.sub_le_sub_right hRn 1) j),numerator bits (J j.val)⟩ : Entry n)|) = _
  simp_rw [field_entry_coefficient n R hRn bits h J,bond_entry_coefficient n R hRn bits h J]
  rw [Fin.sum_univ_eq_sum_range (fun j => |roundedCoefficient bits h j|),
    Fin.sum_univ_eq_sum_range (fun j => |roundedCoefficient bits J j|)]
  rfl

theorem scale_pos {n : ℕ} (p : Packet n) (hD : 0<p.denominator) (hW : 0 < mass p) :
    0<scale p := by
  unfold scale
  exact div_pos (by exact_mod_cast hW) (by exact_mod_cast hD)

/-- Actual output weights give the required coefficient-normalized Born ratios. -/
theorem positive_ratio {n : ℕ} (p : Packet n) (hD : 0<p.denominator)
    (hW : 0 < mass p) (e : Entry n) :
    (weight e:ℚ)/ mass p=|coefficient p.denominator e|/scale p := by
  rw [coefficient_abs _ hD e,scale]
  have hDq : (p.denominator:ℚ)≠0 := by exact_mod_cast (ne_of_gt hD)
  have hWq : (mass p:ℚ)≠0 := by exact_mod_cast (ne_of_gt hW)
  field_simp [hDq,hWq]

noncomputable def reconstructedCut {n : ℕ} (p : Packet n) : Spin n :=
  (p.entries.map (fun e => (coefficient p.denominator e:ℝ) • pauliWordOp n (word e.tag))).sum

/-- The sparse entry list reconstructs the same rounded cut on original n. -/
theorem reconstructedCut_eq (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    reconstructedCut (produce n R hRn bits h J)=
      cut n R (fun j => (roundedCoefficient bits h j:ℝ))
        (fun j => (roundedCoefficient bits J j:ℝ)) := by
  simp only [reconstructedCut,produce,retainedEntries,List.map_append,List.sum_append,
    List.map_ofFn,List.sum_ofFn,coefficient,denominator,Nat.cast_pow,Nat.cast_ofNat,word]
  change (∑ j : Fin R, (((numerator bits (h j.val):ℚ)/(2:ℚ)^bits:ℚ):ℝ) • single n .X j.val)+
    (∑ j : Fin (R-1), (((numerator bits (J j.val):ℚ)/(2:ℚ)^bits:ℚ):ℝ) • bond n j.val)=_
  simp_rw [numerator_rounding]
  rw [Fin.sum_univ_eq_sum_range (fun j => (Clock.dyadicRound bits (h j):ℝ) • single n .X j),
    Fin.sum_univ_eq_sum_range (fun j => (Clock.dyadicRound bits (J j):ℝ) • bond n j)]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Same actual rounded cut, controlled by the computed finite packet scale. -/
theorem rounded_cut_norm_le_scale (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    ‖cut n R (fun j => (roundedCoefficient bits h j:ℝ))
      (fun j => (roundedCoefficient bits J j:ℝ))‖≤(scale (produce n R hRn bits h J):ℝ) := by
  rw [scale_eq_roundedNormalization]
  exact cut_rational_norm_le n R (roundedCoefficient bits h) (roundedCoefficient bits J)

open scoped Matrix.Norms.L2Operator in
/-- This detects zero rounded local input only; the original integral need not
be zero and coefficient-rounding bias is not erased by this branch. -/
theorem zero_mass_rounded_cut (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ)
    (hW : mass (produce n R hRn bits h J)=0) :
    cut n R (fun j => (roundedCoefficient bits h j:ℝ))
      (fun j => (roundedCoefficient bits J j:ℝ))=0 := by
  have hs : scale (produce n R hRn bits h J)=0 := by simp [scale,hW]
  have hn := rounded_cut_norm_le_scale n R hRn bits h J
  rw [hs,Rat.cast_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- The actual Hamiltonian term-label width, distinct from the outer Taylor
length width and clock-grid width. -/
def labelWidth {n : ℕ} (p : Packet n) : ℕ := TaylorPrefixMasses.width (weights p)

theorem label_width_eq (n R : ℕ) (hRn : R≤n) (bits : ℕ) (h J : ℕ → ℚ) :
    labelWidth (produce n R hRn bits h J)=Nat.clog 2 (R+(R-1)) := by
  rw [labelWidth,TaylorPrefixMasses.width,(lengths n R hRn bits h J).2.1]

theorem zero_radius (n bits : ℕ) (h J : ℕ → ℚ) :
    (produce n 0 (Nat.zero_le n) bits h J).entries=[] ∧
      mass (produce n 0 (Nat.zero_le n) bits h J)=0 := by
  simp [produce,retainedEntries,mass,weights]

theorem single_radius_label_width (n bits : ℕ) (h1n : 1≤n) (h J : ℕ → ℚ) :
    labelWidth (produce n 1 h1n bits h J)=0 := by
  rw [label_width_eq]
  decide

open Matrix in
/-- Thin consumer of the true emitted weights; positivity is the finite mass
branch check, not an input prepared state or coefficient-normalization law. -/
theorem prepare_consumer (n R : ℕ) (hRn : R≤n) (bits k : ℕ) (h J : ℕ → ℚ)
    (hW : 0 < mass (produce n R hRn bits h J)) :
    let ws := weights (produce n R hRn bits h J)
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((TaylorPreparationError.automaticInstructions ws k).map
        TaylorFiniteInstructions.interpret)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))-
        TaylorPreparationError.targetState ws)‖≤1/(2:ℝ)^k :=
  TaylorPreparationError.automatic_error _ k hW

end QuantumAlgorithmResearch.DenseHistory.PauliDyadicWeights
