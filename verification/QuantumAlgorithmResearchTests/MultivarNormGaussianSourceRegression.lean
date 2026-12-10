import QuantumAlgorithmResearch.MultivarNorm.CompactTailSourceProducts
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Independent field-width, actual-child, dot-fold and original-input consumers. -/
namespace Tests.MultivarNormGaussianSource
open Matrix QuantumAlgorithmResearch.MultivarNorm

private theorem fields_width (z : GaussianRational) (w : ℕ)
    (rn : z.re.num.natAbs.size ≤ w) (rd : z.re.den.size ≤ w)
    (imn : z.im.num.natAbs.size ≤ w) (imd : z.im.den.size ≤ w) :
    (compactGaussianHeight z).size ≤ w := by
  apply Nat.size_le.mpr
  simp only [compactGaussianHeight,compactRationalHeight,max_lt_iff]
  exact ⟨⟨Nat.size_le.mp rn,Nat.size_le.mp rd⟩,
    ⟨Nat.size_le.mp imn,Nat.size_le.mp imd⟩⟩

/-- The caller supplies only the eight original canonical fields. -/
example (x y : GaussianRational) (w : ℕ) (hw : 1 ≤ w)
    (xrn : x.re.num.natAbs.size ≤ w) (xrd : x.re.den.size ≤ w)
    (xin : x.im.num.natAbs.size ≤ w) (xid : x.im.den.size ≤ w)
    (yrn : y.re.num.natAbs.size ≤ w) (yrd : y.re.den.size ≤ w)
    (yin : y.im.num.natAbs.size ≤ w) (yid : y.im.den.size ≤ w) :
    (GaussianStructural.add x y).value=x+y ∧
    (GaussianStructural.conj x).value=star x ∧
    (GaussianStructural.mul x y).value=x*y ∧
    ((GaussianStructural.add x y).cells ≤ (GaussianStructural.add x y).work ∧
      (GaussianStructural.add x y).work ≤ 100000000000*(w+1)^4) ∧
    ((GaussianStructural.conj x).cells ≤ (GaussianStructural.conj x).work ∧
      (GaussianStructural.conj x).work ≤ 100000000000*(w+1)^4) ∧
    ((GaussianStructural.mul x y).cells ≤ (GaussianStructural.mul x y).work ∧
      (GaussianStructural.mul x y).work ≤ 100000000000*(w+1)^4) := by
  exact GaussianStructural.arithmetic_spec x y w hw
    (fields_width x w xrn xrd xin xid) (fields_width y w yrn yrd yin yid)

example (x y : GaussianRational) :
    (GaussianStructural.mul x y).value=
      (⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re⟩ : GaussianRational) := by
  rw [GaussianStructural.mul_value]
  ext <;> simp
  ring

/-- Explicit ledger: final operations use the actual, already charged children. -/
example (x y : GaussianRational) :
    let ac := BinomialStructural.ratMul x.re y.re
    let bd := BinomialStructural.ratMul x.im y.im
    let ad := BinomialStructural.ratMul x.re y.im
    let bc := BinomialStructural.ratMul x.im y.re
    let re := BinomialStructural.ratSub ac.value bd.value
    let im := BinomialStructural.ratAdd ad.value bc.value
    (GaussianStructural.mul x y).value=(⟨re.value,im.value⟩ : GaussianRational) ∧
    (GaussianStructural.mul x y).work=
      ac.work+bd.work+ad.work+bc.work+re.work+im.work+16 ∧
    (GaussianStructural.mul x y).cells=
      ac.cells+bd.cells+ad.cells+bc.cells+re.cells+im.cells := by
  exact ⟨rfl,rfl,rfl⟩

def x : GaussianRational := ⟨1/2,1/3⟩
def y : GaussianRational := ⟨2/3,1⟩

/-- Real cancellation and nontrivial imaginary denominator formation. -/
example : (GaussianStructural.mul x y).value=(⟨0,13/18⟩ : GaussianRational) := by
  decide +kernel
example : 16 < (GaussianStructural.mul x y).work ∧
    0 < (GaussianStructural.mul x y).cells := by decide +kernel
example : (GaussianStructural.conj x).value=(⟨1/2,-1/3⟩ : GaussianRational) := by
  decide +kernel
example : (GaussianStructural.mul x (GaussianStructural.conj x).value).value=
    (⟨13/36,0⟩ : GaussianRational) := by
  rw [GaussianStructural.mul_value,GaussianStructural.conj_value]
  decide +kernel
example (z : GaussianRational) : (GaussianStructural.mul 0 z).value=0 := by
  rw [GaussianStructural.mul_value,zero_mul]
example (z : GaussianRational) :
    (GaussianStructural.conj (GaussianStructural.conj z).value).value=z := by
  rw [GaussianStructural.conj_value,GaussianStructural.conj_value,star_star]

/-- Literal whole-fold contract, including the nonzero empty-list tariff. -/
example {I : Type} [DecidableEq I] (f g : I → GaussianRational) (w : ℕ)
    (hf : ∀ i, (compactGaussianHeight (f i)).size ≤ w)
    (hg : ∀ i, (compactGaussianHeight (g i)).size ≤ w)
    (hs : ∀ S : Finset I, (compactGaussianHeight (∑ i ∈ S,f i*g i)).size ≤ w)
    (is : List I) (hn : is.Nodup) :
    (GaussianStructural.dot f g is).value=(∑ i ∈ is.toFinset,f i*g i) ∧
    (GaussianStructural.dot f g is).cells ≤ (GaussianStructural.dot f g is).work ∧
    (GaussianStructural.dot f g is).work ≤
      is.length*(2*(100000000000*(w+1)^4)+3)+1 :=
  GaussianStructural.dot_spec f g w hf hg hs is hn

example (f g : Fin 0 → GaussianRational) :
    (GaussianStructural.dot f g []).value=0 ∧
    (GaussianStructural.dot f g []).work=1 ∧
    (GaussianStructural.dot f g []).cells=0 := ⟨rfl,rfl,rfl⟩

/-- Distinct indices are necessary for the stated finite-set value semantics. -/
example : (GaussianStructural.dot (fun _ : Fin 1 => 1) (fun _ => 1) [0,0]).value=2 := by
  decide +kernel
example : (∑ _i ∈ ([0,0] : List (Fin 1)).toFinset,(1 : GaussianRational))=1 := by
  decide +kernel

/-- The tail consumer expands the exponent and all three result/budget clauses. -/
example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    ∀ t : ℕ, t < D →
    let Y := compactTailLevelTable v A t
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    (∀ j : Fin k, ∀ i l : Fin r,
      (GaussianStructural.conj A[j][l][i]).value=(compactTailStepAdjTables A)[j][i][l] ∧
      ((GaussianStructural.conj A[j][l][i]).cells ≤ (GaussianStructural.conj A[j][l][i]).work ∧
        (GaussianStructural.conj A[j][l][i]).work ≤ 100000000000*(w+1)^4)) ∧
    (∀ j : Fin k, ∀ i l : Fin r,
      (compactTailLeftSource A Y j i l).value=(compactTailStepLeftTables A Y)[j][i][l] ∧
      (compactTailLeftSource A Y j i l).cells ≤ (compactTailLeftSource A Y j i l).work ∧
      (compactTailLeftSource A Y j i l).work ≤ r*(2*(100000000000*(w+1)^4)+3)+1) ∧
    (∀ j : Fin k, ∀ i l : Fin r,
      (compactTailTermSource A Y j i l).value=(compactTailStepTermTables A Y)[j][i][l] ∧
      (compactTailTermSource A Y j i l).cells ≤ (compactTailTermSource A Y j i l).work ∧
      (compactTailTermSource A Y j i l).work ≤ r*(2*(100000000000*(w+1)^4)+3)+1) := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,GaussianStructural.SourceBound,
    GaussianStructural.dotWorkCap,GaussianStructural.workCap] using compact_tail_source_products

def sampleV : Vector GaussianRational 2 := #v[1,⟨0,1⟩]
def sampleA : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![(⟨0,1/2⟩ : GaussianRational),0;0,⟨0,1/2⟩]]

example : (compactTailLeftSource sampleA (compactTailLevelTable sampleV sampleA 0) 0 0 1).value=
    (⟨1/2,0⟩ : GaussianRational) := by decide +kernel
example : (compactTailTermSource sampleA (compactTailLevelTable sampleV sampleA 0) 0 0 1).value=
    (⟨0,-1/4⟩ : GaussianRational) := by decide +kernel

example : (compactTailTermSource sampleA (compactTailLevelTable sampleV sampleA 0) 0 0 1).work ≤
    GaussianStructural.dotWorkCap 2 (compactTailRunTraceExponent 1 2 1*Nat.size 2+1) := by
  have h := compact_tail_source_products 1 2 1 sampleV sampleA 2
    (by omega) (by decide +kernel) (by decide +kernel) 0 (by omega)
  exact (h.2.2 0 0 1).2.2

#print axioms GaussianStructural.arithmetic_spec
#print axioms GaussianStructural.dot_spec
#print axioms compact_tail_source_products


/-- Addition-only traversal has no hidden multiplication at each index. -/
example {I : Type} [DecidableEq I] (f : I → GaussianRational) (w : ℕ)
    (hs : ∀ S : Finset I, (compactGaussianHeight (∑ i ∈ S,f i)).size ≤ w)
    (is : List I) (hn : is.Nodup) :
    (GaussianStructural.sum f is).value=(∑ i ∈ is.toFinset,f i) ∧
    (GaussianStructural.sum f is).cells ≤ (GaussianStructural.sum f is).work ∧
    (GaussianStructural.sum f is).work ≤ is.length*(100000000000*(w+1)^4+3)+1 :=
  GaussianStructural.sum_spec f w hs is hn

example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    ∀ t : ℕ, t < D → ∀ i l : Fin r,
    let Y := compactTailLevelTable v A t
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    (compactTailLetterSource A Y i l).value=(compactTailStepTable A Y)[i][l] ∧
    (compactTailLetterSource A Y i l).cells ≤ (compactTailLetterSource A Y i l).work ∧
    (compactTailLetterSource A Y i l).work ≤ k*(100000000000*(w+1)^4+3)+1 := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,GaussianStructural.sumWorkCap,
    GaussianStructural.workCap] using compact_tail_source_letter

example (r : ℕ) (Y : GaussianRationalTable r) (i l : Fin r) :
    (compactTailLetterSource (#v[] : Vector (GaussianRationalTable r) 0) Y i l).value=0 ∧
    (compactTailLetterSource (#v[] : Vector (GaussianRationalTable r) 0) Y i l).work=1 ∧
    (compactTailLetterSource (#v[] : Vector (GaussianRationalTable r) 0) Y i l).cells=0 :=
  ⟨rfl,rfl,rfl⟩

example : (compactTailLetterSource sampleA (compactTailLevelTable sampleV sampleA 0) 0 1).value=
    (⟨0,-1/4⟩ : GaussianRational) := by decide +kernel

#print axioms GaussianStructural.sum_spec
#print axioms compact_tail_source_letter

end Tests.MultivarNormGaussianSource
