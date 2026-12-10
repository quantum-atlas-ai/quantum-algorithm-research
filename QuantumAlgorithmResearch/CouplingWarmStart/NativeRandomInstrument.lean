import QuantumAlgorithmResearch.CouplingWarmStart.NativeCostedInstrument
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Literal fresh-bit instruments, followed by the same bounded rejection
selector. All outcomes remain unnormalized; retained complex/reference inputs
are arbitrary. Prefix counts do not certify allocator address ownership. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder ENNReal
set_option autoImplicit false

/-- One fresh standard primitive bit; the wire is released before reuse. -/
def hcNativeFairBitEvents (wire : ℕ) (b : Bool) : List HCNativeEvent :=
  [.zero wire,.gate (.h wire),.measure wire b,.discard wire]

/-- Actual zero append, H, Z projector, and ordinary discard of that bit.
The retained register I can itself include an entangled reference. -/
noncomputable def hcNativeFairBitOutput {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  let H := (1 : Matrix I I ℂ) ⊗ₖ Hadamard
  let P := (1 : Matrix I I ℂ) ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket b)
  Matrix.traceRight (P * (H * (X ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) * Hᴴ) * Pᴴ)

private theorem measured_zero_h (b : Bool) :
    outerProduct (Qatlib.Foundations.PureStateMath.Ket b) * (Hadamard * outerProduct (Qatlib.Foundations.PureStateMath.Ket false) * Hadamardᴴ) *
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket b))ᴴ = (1/2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket b) := by
  ext i j
  cases b <;> cases i <;> cases j <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Hadamard,
      outerProduct,Qatlib.Foundations.PureStateMath.Ket,← pow_two,sqrt2_sq]

theorem hcNativeFairBitOutput_eq {I : Type} [Fintype I] [DecidableEq I]
    (b : Bool) (X : Matrix I I ℂ) : hcNativeFairBitOutput b X=(1/2 : ℂ) • X := by
  unfold hcNativeFairBitOutput
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,measured_zero_h]
  ext i j
  simp [Matrix.traceRight,Matrix.kroneckerMap_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket,mul_comm]

/-- Chronological MSB-first outcomes: the head bit is sampled first.
The sampler follows only this measured path, not all finite denotation paths. -/
def hcNativeFairEvents (wire : ℕ) : (k : ℕ) → Reg k → List HCNativeEvent
  | 0,_ => []
  | k+1,bits => hcNativeFairBitEvents wire (bits 0) ++
      hcNativeFairEvents wire k (fun i => bits i.succ)

noncomputable def hcNativeFairOutput {I : Type} [Fintype I] [DecidableEq I] :
    (k : ℕ) → Reg k → Matrix I I ℂ → Matrix I I ℂ
  | 0,_,X => X
  | k+1,bits,X => hcNativeFairOutput k (fun i => bits i.succ)
      (hcNativeFairBitOutput (bits 0) X)

theorem hcNativeFairOutput_eq {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (bits : Reg k) (X : Matrix I I ℂ) :
    hcNativeFairOutput k bits X=((2 : ℂ)^k)⁻¹ • X := by
  induction k generalizing X with
  | zero => simp [hcNativeFairOutput]
  | succ k ih =>
    rw [hcNativeFairOutput,ih,hcNativeFairBitOutput_eq,smul_smul]
    congr 1
    simp [pow_succ,mul_comm]

/-- Each actual measured bit word has precisely the existing fairBitsCosted
joint outcome/bit-cost weight; a different reported cost has zero weight. -/
theorem hcNativeFairOutput_costed {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (bits : Reg k) (X : Matrix I I ℂ) :
    hcNativeFairOutput k bits X = ((fairBitsCosted k (bits,k)).toReal : ℂ) • X := by
  rw [hcNativeFairOutput_eq,fair_bit_program_joint_distribution]
  simp [PMF.uniformOfFintype'_apply,ENNReal.toReal_inv,ENNReal.toReal_pow]


private theorem fair_prefix_bill (wire : ℕ) (b : Bool) (es : List HCNativeEvent) :
    hcNativeBill (hcNativeFairBitEvents wire b ++ es)=
      let a := hcNativeBill es
      ⟨1+a.gates,1+a.zeros,1+a.measurements,1+a.discards,a.net,
        min 0 a.low,max 1 a.high⟩ := by
  let a := hcNativeBill es
  change (⟨0+(1+(0+(0+a.gates))),1+(0+(0+(0+a.zeros))),
    0+(0+(1+(0+a.measurements))),0+(0+(0+(1+a.discards))),
    1+(0+(0+(-1+a.net))),
    min 0 (1+min 0 (0+min 0 (0+min (-1) (-1+a.low)))),
    max 1 (1+max 0 (0+max 0 (0+max 0 (-1+a.high))))⟩ : HCNativeBill)=_
  dsimp only [a]
  congr 1 <;> omega

theorem hcNativeFairEvents_bill (wire k : ℕ) (bits : Reg k) :
    hcNativeBill (hcNativeFairEvents wire k bits)=
      ⟨k,k,k,k,0,0,(if k=0 then 0 else 1)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hcNativeFairEvents,fair_prefix_bill,ih]
    dsimp only
    by_cases hk : k=0
    · simp [hk]
    · simp [hk,add_comm]

/-- The returned integer has the same MSB-first head/tail recurrence as the
Python shift/or loop. This is a value statement, not just uniformity. -/
theorem hcNativeFair_decode_cons (k : ℕ) (b : Bool) (tail : Reg k) :
    (bitVecEquiv (k+1) (Fin.cons b tail)).val =
      (if b then 1 else 0)*2^k+(bitVecEquiv k tail).val := by
  cases b with
  | false => simpa [boolEquivFin2] using bitVecEquiv_cons_val k false tail
  | true => simpa [boolEquivFin2] using bitVecEquiv_cons_val k true tail


private def fairEventsList (wire : ℕ) : List Bool → List HCNativeEvent
  | [] => []
  | b::bs => hcNativeFairBitEvents wire b ++ fairEventsList wire bs

private theorem fairEventsList_bill (wire : ℕ) (bs : List Bool) :
    hcNativeBill (fairEventsList wire bs)=
      ⟨bs.length,bs.length,bs.length,bs.length,0,0,(if bs.length=0 then 0 else 1)⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [fairEventsList,fair_prefix_bill,ih]
    dsimp only
    by_cases he : bs.length=0
    · simp [he]
    · simp [he,add_comm]

private theorem fairEvents_as_list (wire k : ℕ) (bits : Reg k) :
    hcNativeFairEvents wire k bits=fairEventsList wire (List.ofFn bits) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hcNativeFairEvents,List.ofFn_succ,fairEventsList,ih]

/-- A finite denotation path, not an enumeration algorithm for the sampler.
The vertex is computed by the original decoder while constructing paths. -/
structure HCNativeSelectorPath (n : ℕ) where
  vertex : Fin n
  draws : List (Reg (Nat.clog 2 n))

private def nativeBitWords (k : ℕ) : List (Reg k) :=
  List.ofFn ((bitVecEquiv k).symm)

private theorem nativeBitWords_sum {M : Type} [AddCommMonoid M]
    (k : ℕ) (f : Reg k → M) :
    ((nativeBitWords k).map f).sum=∑ b : Reg k,f b := by
  rw [nativeBitWords,List.map_ofFn,List.sum_ofFn]
  exact (bitVecEquiv k).symm.sum_comp f

def hcNativeSelectorPaths (n : ℕ) (hn : 0<n) : ℕ → List (HCNativeSelectorPath n)
  | 0 => [⟨⟨0,hn⟩,[]⟩]
  | L+1 => (nativeBitWords (Nat.clog 2 n)).flatMap (fun bits =>
      match decodeBoundedBits (Nat.clog 2 n) n bits with
      | some v => [⟨v,[bits]⟩]
      | none => (hcNativeSelectorPaths n hn L).map (fun p => ⟨p.vertex,bits::p.draws⟩))

def HCNativeSelectorPath.bitCost {n : ℕ} (p : HCNativeSelectorPath n) : ℕ :=
  Nat.clog 2 n*p.draws.length

def HCNativeSelectorPath.events {n : ℕ} (wire : ℕ)
    (p : HCNativeSelectorPath n) : List HCNativeEvent :=
  fairEventsList wire (p.draws.flatMap (fun bits => List.ofFn bits))

private noncomputable def selectorTraceOutput {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) : List (Reg k) → Matrix I I ℂ → Matrix I I ℂ
  | [],X => X
  | bits::rest,X => selectorTraceOutput k rest (hcNativeFairOutput k bits X)

noncomputable def HCNativeSelectorPath.output {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} (p : HCNativeSelectorPath n) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  selectorTraceOutput (Nat.clog 2 n) p.draws X

theorem HCNativeSelectorPath.bill {n : ℕ} (wire : ℕ) (p : HCNativeSelectorPath n) :
    hcNativeBill (p.events wire)=
      ⟨p.bitCost,p.bitCost,p.bitCost,p.bitCost,0,0,(if p.bitCost=0 then 0 else 1)⟩ := by
  rw [HCNativeSelectorPath.events,fairEventsList_bill]
  have hl : (p.draws.flatMap (fun bits => List.ofFn bits)).length=p.bitCost := by
    unfold HCNativeSelectorPath.bitCost
    induction p.draws with
    | nil => simp
    | cons b bs ih => simp [ih,Nat.mul_add,add_comm]
  rw [hl]

theorem hcNativeSelectorPaths_length_le (n : ℕ) (hn : 0<n) (L : ℕ)
    (p : HCNativeSelectorPath n) (hp : p∈hcNativeSelectorPaths n hn L) : p.draws.length≤L := by
  induction L generalizing p with
  | zero =>
    simp only [hcNativeSelectorPaths,List.mem_singleton] at hp
    subst p
    simp
  | succ L ih =>
    simp only [hcNativeSelectorPaths,List.mem_flatMap] at hp
    obtain ⟨bits,_,hp⟩ := hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst p
      simp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact Nat.succ_le_succ (ih q hq)

theorem HCNativeSelectorPath.bit_bound {n : ℕ} (hn : 0<n) (L : ℕ)
    (p : HCNativeSelectorPath n) (hp : p∈hcNativeSelectorPaths n hn L) :
    p.bitCost≤L*Nat.clog 2 n := by
  have h := Nat.mul_le_mul_left (Nat.clog 2 n) (hcNativeSelectorPaths_length_le n hn L p hp)
  simpa [HCNativeSelectorPath.bitCost,Nat.mul_comm] using h


/-- Unconditional measured selector marginal, including every early return
and the exhausted vertex-zero fallback. Finite sums denote the instrument;
the runtime follows only the actually observed path. -/
noncomputable def hcNativeSelectorOutput {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0<n) (L : ℕ) (i : Fin n) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ((hcNativeSelectorPaths n hn L).map (fun p => if p.vertex=i then p.output X else 0)).sum

private theorem sum_flatMap {A M : Type} [AddCommMonoid M] (xs : List A) (f : A → List M) :
    (xs.flatMap f).sum=(xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem selectorOutput_succ {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0<n) (L : ℕ) (i : Fin n) (X : Matrix I I ℂ) :
    hcNativeSelectorOutput n hn (L+1) i X =
      ∑ bits : Reg (Nat.clog 2 n),
        match decodeBoundedBits (Nat.clog 2 n) n bits with
        | some v => if v=i then hcNativeFairOutput (Nat.clog 2 n) bits X else 0
        | none => hcNativeSelectorOutput n hn L i (hcNativeFairOutput (Nat.clog 2 n) bits X) := by
  unfold hcNativeSelectorOutput
  rw [hcNativeSelectorPaths,List.map_flatMap,sum_flatMap,nativeBitWords_sum]
  apply Finset.sum_congr rfl
  intro bits _
  split
  · simp [HCNativeSelectorPath.output,selectorTraceOutput]
  · simp only [List.map_map,Function.comp_def,HCNativeSelectorPath.output,selectorTraceOutput]

private theorem selectorProbability_succ (n : ℕ) (hn : 0<n) (L : ℕ) (i : Fin n) :
    hcSelectorProbability n hn (L+1) i =
      ((2 : ℝ)^Nat.clog 2 n)⁻¹+hcSelectorReject n*hcSelectorProbability n hn L i := by
  rw [hcSelectorProbability_formula,hcSelectorProbability_formula,pow_succ]
  unfold hcSelectorReject
  have hn0 : (n : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hp0 : (2 : ℝ)^Nat.clog 2 n≠0 := by positivity
  field_simp
  ring

private theorem reject_card_coefficient (n : ℕ) :
    ((2^Nat.clog 2 n-n : ℕ) : ℂ)*((2 : ℂ)^Nat.clog 2 n)⁻¹ =
      (hcSelectorReject n : ℂ) := by
  have hle := Nat.le_pow_clog (by decide : 1<2) n
  rw [Nat.cast_sub hle,Nat.cast_pow,Nat.cast_ofNat]
  simp only [hcSelectorReject,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  field_simp

/-- Actual fresh standard primitives produce exactly the original selector
law on every retained complex input, including reference coherences. -/
theorem hcNativeSelectorOutput_eq {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0<n) (L : ℕ) (i : Fin n) (X : Matrix I I ℂ) :
    hcNativeSelectorOutput n hn L i X=(hcSelectorProbability n hn L i : ℂ) • X := by
  induction L generalizing X with
  | zero =>
    rw [hcSelectorProbability_formula]
    simp [hcNativeSelectorOutput,hcNativeSelectorPaths,HCNativeSelectorPath.output,
      selectorTraceOutput,Fin.ext_iff,eq_comm]
  | succ L ih =>
    rw [selectorOutput_succ]
    simp_rw [hcNativeFairOutput_eq,ih,smul_smul]
    let c : ℂ := ((2 : ℂ)^Nat.clog 2 n)⁻¹
    let q : ℂ := (hcSelectorProbability n hn L i : ℂ)
    have he (bits : Reg (Nat.clog 2 n)) :
        (match decodeBoundedBits (Nat.clog 2 n) n bits with
        | some v => if v=i then c • X else 0
        | none => (q*c) • X) =
        ((if decodeBoundedBits (Nat.clog 2 n) n bits=some i then c else 0)+
          (if decodeBoundedBits (Nat.clog 2 n) n bits=none then q*c else 0)) • X := by
      split <;> simp_all
    change (∑ bits : Reg (Nat.clog 2 n), _) = _
    dsimp only [c,q] at he
    simp_rw [he]
    rw [← Finset.sum_smul,Finset.sum_add_distrib]
    have hc := bounded_bit_decoder_fibers (Nat.clog 2 n) n (Nat.le_pow_clog (by decide) n)
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hc.1 i,hc.2]
    rw [selectorProbability_succ]
    push_cast
    congr 1
    calc
      _ = ((2 : ℂ)^Nat.clog 2 n)⁻¹ +
        (((2^Nat.clog 2 n-n : ℕ) : ℂ)*((2 : ℂ)^Nat.clog 2 n)⁻¹)*
          (hcSelectorProbability n hn L i : ℂ) := by ring
      _ = _ := by rw [reject_card_coefficient]


theorem HCNativeSelectorPath.output_eq {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} (p : HCNativeSelectorPath n) (X : Matrix I I ℂ) :
    p.output X=((2 : ℂ)^p.bitCost)⁻¹ • X := by
  unfold HCNativeSelectorPath.output HCNativeSelectorPath.bitCost
  induction p.draws generalizing X with
  | nil => simp [selectorTraceOutput]
  | cons b bs ih =>
    rw [selectorTraceOutput,ih,hcNativeFairOutput_eq,smul_smul]
    simp [Nat.mul_add,pow_add,mul_comm]


private theorem fairList_append_bill (wire : ℕ) (bs : List Bool) (es : List HCNativeEvent)
    (g z m d : ℕ) (peak : ℤ) (hp : 1≤peak)
    (hb : hcNativeBill es=⟨g,z,m,d,0,0,peak⟩) :
    hcNativeBill (fairEventsList wire bs ++ es)=
      ⟨bs.length+g,bs.length+z,bs.length+m,bs.length+d,0,0,peak⟩ := by
  induction bs with
  | nil => simpa [fairEventsList] using hb
  | cons b bs ih =>
    rw [fairEventsList,List.append_assoc,fair_prefix_bill,ih]
    dsimp only [List.length_cons]
    congr 1 <;> omega

/-- A complete single selected call: all observed selector bits are released
before the fresh factory bank, then the actual native graph word. -/
def hcNativeMeasuredCallEvents {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : HCNativeSelectorPath n) (q : FactoryNativePath) :
    List HCNativeEvent :=
  p.events n ++ hcNativeCostedCallEvents p.vertex (Ls p.vertex) h A q

theorem hcNativeMeasuredCall_bill {n : ℕ} (Ls : Fin n → List (Fin n))
    (h : ℕ) (A : Bool → ℕ) (p : HCNativeSelectorPath n) (q : FactoryNativePath) :
    hcNativeBill (hcNativeMeasuredCallEvents Ls h A p q)=
      let d := (Ls p.vertex).length
      let Z := p.bitCost+(q.attempts+(if q.fallsBack then 1 else 0))*factoryNativeWidth h+2*d+1
      ⟨p.bitCost+q.attempts*(factoryNativeAttemptWord h A).length+19+34*d,
        Z,p.bitCost+q.attempts,Z,0,0,max (factoryNativeWidth h : ℤ) (2*d+2)⟩ := by
  have hf : 1≤(factoryNativeWidth h : ℤ) := by unfold factoryNativeWidth; omega
  have hb := fairList_append_bill n (p.draws.flatMap (fun bits => List.ofFn bits))
    (hcNativeCostedCallEvents p.vertex (Ls p.vertex) h A q) _ _ _ _ _
    (le_trans hf (le_max_left _ _)) (hcNativeCostedCall_bill p.vertex (Ls p.vertex) h A q)
  have hl : (p.draws.flatMap (fun bits => List.ofFn bits)).length=p.bitCost := by
    unfold HCNativeSelectorPath.bitCost
    induction p.draws with
    | nil => simp
    | cons b bs ih => simp [ih,Nat.mul_add,add_comm]
  rw [hl] at hb
  simpa only [hcNativeMeasuredCallEvents,HCNativeSelectorPath.events,Nat.add_assoc] using hb

/-- The same finite denotation paths supply the selected vertex, actual
unnormalized retained input, native factory outcome and literal resource word. -/
noncomputable def hcNativeMeasuredSelectedOutput {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (selectorTrials h : ℕ) (A : Bool → ℕ)
    (factoryTrials : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ((hcNativeSelectorPaths n hn selectorTrials).map (fun p =>
    ((factoryNativePaths factoryTrials).map (fun q =>
      hcNativeCostedCallOutput p.vertex (Ls p.vertex) h A q (p.output X))).sum)).sum

private theorem group_selected_paths {n : ℕ} (ps : List (HCNativeSelectorPath n))
    (T : Fin n → MatrixMap (Reg n) (Reg n) ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    (ps.map (fun p => T p.vertex (p.output X))).sum =
      ∑ v : Fin n,T v ((ps.map (fun p => if p.vertex=v then p.output X else 0)).sum) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,map_add,Finset.sum_add_distrib,← ih]
    congr 1
    simp [apply_ite,eq_comm]

/-- Arbitrary complex input, all selector exits and all factory exits, with
no free uniform-bit/vertex or output/error/fee certificate assumption. -/
theorem hcNativeMeasuredSelectedOutput_eq {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (selectorTrials h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b,A b≤2^h) (factoryTrials : ℕ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredSelectedOutput hn Ls selectorTrials h A factoryTrials X =
      hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials X := by
  unfold hcNativeMeasuredSelectedOutput
  simp_rw [hcNativeCostedCall_output_sum _ _ h A hA factoryTrials]
  rw [group_selected_paths (hcNativeSelectorPaths n hn selectorTrials)
    (fun v => hcNativeWordStep v (Ls v) (factoryNativeEnvironment h A factoryTrials)) X]
  change (∑ v : Fin n,hcNativeWordStep v (Ls v) (factoryNativeEnvironment h A factoryTrials)
    (hcNativeSelectorOutput n hn selectorTrials v X)) = _
  simp_rw [hcNativeSelectorOutput_eq,map_smul]
  simp [hcNativeSelectedMap,LinearMap.sum_apply]


/-- Per-path hard bounds for the same complete selected native call. Host,
address ownership and the remaining controller phases are not these counts. -/
theorem hcNativeMeasuredCall_resource_bound {n : ℕ} (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (h : ℕ) (hh : 1≤h) (A : Bool → ℕ)
    (selectorTrials factoryTrials D : ℕ) (hD : ∀ v,(Ls v).length≤D)
    (p : HCNativeSelectorPath n) (hp : p∈hcNativeSelectorPaths n hn selectorTrials)
    (q : FactoryNativePath) (hq : q∈factoryNativePaths factoryTrials) :
    let b := hcNativeBill (hcNativeMeasuredCallEvents Ls h A p q)
    b.gates ≤ selectorTrials*Nat.clog 2 n+factoryTrials*(140*h+10)+19+34*D ∧
      b.zeros ≤ selectorTrials*Nat.clog 2 n+(factoryTrials+1)*(2*h+2)+2*D+1 ∧
      b.measurements ≤ selectorTrials*Nat.clog 2 n+factoryTrials ∧
      b.discards=b.zeros ∧ b.net=0 ∧ b.low=0 ∧ b.high ≤ max (2*h+2 : ℤ) (2*D+2) := by
  have hr := p.bit_bound hn selectorTrials hp
  have ha := factoryNativePaths_attempts_le factoryTrials q hq
  have hg := (factoryNativeAttemptWord_counts h A hh).2
  rw [(finiteCodeCircuit_counts _ _).2] at hg
  have hgate := Nat.mul_le_mul ha hg
  have hf : (if q.fallsBack then 1 else 0)≤1 := by split <;> omega
  have hzero := Nat.mul_le_mul_right (2*h+2)
    (show q.attempts+(if q.fallsBack then 1 else 0)≤factoryTrials+1 by omega)
  have hd := hD p.vertex
  rw [hcNativeMeasuredCall_bill,factoryNativeWidth_eq h hh]
  dsimp only
  refine ⟨by omega,by omega,by omega,rfl,rfl,rfl,?_⟩
  apply max_le_max le_rfl
  exact_mod_cast (show 2*(Ls p.vertex).length+2≤2*D+2 by omega)


/-- Actual graph/list caller of the existing CPTP channel, with its same
rational thresholds, bounded retries and integer selector precision. -/
theorem hcNativeMeasuredSelectedOutput_channel {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0<n)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (u v h : ℕ) (hd : 0<u+v) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeMeasuredSelectedOutput hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h) X =
      (hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd).map X := by
  exact hcNativeMeasuredSelectedOutput_eq hn Ls h h _
    (factoryRationalThresholds_le u (u+v) h hd (by omega)) (4*h) X

end QuantumAlgorithmResearch.CouplingWarmStart
