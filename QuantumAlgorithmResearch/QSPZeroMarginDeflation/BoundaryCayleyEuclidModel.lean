module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Explicit dense rational arithmetic. No Polynomial division, mathematical
gcd, classical equality or ideal root executes. Fuel counts cancellations;
termination guards are checked BEFORE fuel is consumed. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

abbrev BoundaryCayleyRatWords := List ℚ

def boundaryCayleyRatTrim : BoundaryCayleyRatWords → BoundaryCayleyRatWords
  | [] => []
  | c::cs =>
    let t := boundaryCayleyRatTrim cs
    if t = [] then if c = 0 then [] else [c] else c::t

def boundaryCayleyRatAdd : BoundaryCayleyRatWords → BoundaryCayleyRatWords → BoundaryCayleyRatWords
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::boundaryCayleyRatAdd as bs

def boundaryCayleyRatScale (c : ℚ) (a : BoundaryCayleyRatWords) : BoundaryCayleyRatWords :=
  a.map (c*·)

def boundaryCayleyRatSub (a b : BoundaryCayleyRatWords) : BoundaryCayleyRatWords :=
  boundaryCayleyRatAdd a (boundaryCayleyRatScale (-1) b)

def boundaryCayleyRatShift (k : ℕ) (a : BoundaryCayleyRatWords) : BoundaryCayleyRatWords :=
  List.replicate k 0 ++ a

structure BoundaryCayleyRatDivision where
  quotient : BoundaryCayleyRatWords
  remainder : BoundaryCayleyRatWords
  deriving Repr, DecidableEq

def boundaryCayleyRatDivAux : ℕ → BoundaryCayleyRatWords → BoundaryCayleyRatWords →
    BoundaryCayleyRatWords → Option BoundaryCayleyRatDivision
  | fuel, a, b, q =>
    if a = [] ∨ a.length < b.length then some ⟨q,a⟩ else
    match fuel with
    | 0 => none
    | n+1 =>
      let k := a.length-b.length
      let c := a.getLastD 0/b.getLastD 0
      let r := boundaryCayleyRatTrim
        (boundaryCayleyRatSub a (boundaryCayleyRatShift k (boundaryCayleyRatScale c b)))
      boundaryCayleyRatDivAux n r b (boundaryCayleyRatAdd q (boundaryCayleyRatShift k [c]))

def boundaryCayleyRatDivRun (a b : BoundaryCayleyRatWords) : Option BoundaryCayleyRatDivision :=
  let b := boundaryCayleyRatTrim b
  if b = [] then none else boundaryCayleyRatDivAux 5 (boundaryCayleyRatTrim a) b []

def boundaryCayleyRatEuclidAux : ℕ → BoundaryCayleyRatWords → BoundaryCayleyRatWords →
    Option BoundaryCayleyRatWords
  | fuel, a, b =>
    if b = [] then some a else
    match fuel with
    | 0 => none
    | n+1 =>
      match boundaryCayleyRatDivRun a b with
      | none => none
      | some d => boundaryCayleyRatEuclidAux n b d.remainder

def boundaryCayleyRatEuclidRun (a b : BoundaryCayleyRatWords) : Option BoundaryCayleyRatWords :=
  boundaryCayleyRatEuclidAux 5 (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b)

def boundaryCayleyRatSource (p : BoundaryCayleyInput) : BoundaryCayleyRatWords :=
  let q := boundaryCayleyDefect p
  [q.c0,q.c1,q.c2,q.c3,q.c4]

def boundaryCayleyRatDerivativeSource (p : BoundaryCayleyInput) : BoundaryCayleyRatWords :=
  let q := boundaryCayleyDefect p
  [q.c1,2*q.c2,3*q.c3,4*q.c4]

structure BoundaryCayleyContactResult where
  gcdWords : BoundaryCayleyRatWords
  coordinate : ℚ
  etaRe : ℤ
  etaIm : ℤ
  etaDen : ℕ
  deriving Repr, DecidableEq

def boundaryCayleyContactBuild (g : BoundaryCayleyRatWords) (a b : ℚ) : BoundaryCayleyContactResult :=
  let r := -a/b
  let m := r.num
  let n := r.den
  ⟨g,r,m^2-(n:ℤ)^2,-2*m*(n:ℤ),m.natAbs^2+n^2⟩

def boundaryCayleyContactRun (p : BoundaryCayleyInput) : Option BoundaryCayleyContactResult :=
  if 0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 then
    match boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p) (boundaryCayleyRatDerivativeSource p) with
    | some [a,b] => if b = 0 then none else some (boundaryCayleyContactBuild [a,b] a b)
    | _ => none
  else none

/-- Mathematical interpretations only. All actual arithmetic above is List/Rat. -/
noncomputable def boundaryCayleyRatPolynomial : BoundaryCayleyRatWords → Polynomial ℚ
  | [] => 0
  | c::cs => Polynomial.C c+Polynomial.X*boundaryCayleyRatPolynomial cs

noncomputable def boundaryCayleyRatSourcePolynomial (p : BoundaryCayleyInput) : Polynomial ℚ :=
  boundaryCayleyRatPolynomial (boundaryCayleyRatSource p)

noncomputable def boundaryCayleyContactPoint (r : BoundaryCayleyContactResult) : ℂ :=
  ⟨(r.etaRe:ℝ)/(r.etaDen:ℝ),(r.etaIm:ℝ)/(r.etaDen:ℝ)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
