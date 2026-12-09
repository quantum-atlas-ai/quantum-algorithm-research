module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Strict affine (possibly constant) tails at the known Cayley pole. Only
integers, two existing integer sqrt calls and signed Euclidean division execute.
The exact tail, gap and canonical factor are mathematical comparison objects. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure BoundaryCayleyTailPacket where
  denominator : ℕ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  deriving Repr, DecidableEq

def boundaryCayleyTailDelta (a : BoundaryCayleyTailPacket) : ℤ :=
  4*a.quadratic*a.constant-a.linear^2

def boundaryCayleyTailSum (a : BoundaryCayleyTailPacket) : ℤ :=
  a.quadratic+a.constant

def boundaryCayleyTailDiff (a : BoundaryCayleyTailPacket) : ℤ :=
  a.quadratic-a.constant

def boundaryCayleyTailValid (a : BoundaryCayleyTailPacket) : Prop :=
  0 < a.denominator ∧ 0 < a.quadratic ∧ 0 < boundaryCayleyTailDelta a

def boundaryCayleyTailPacketOf (p : BoundaryCayleyInput) : BoundaryCayleyTailPacket :=
  let q := boundaryCayleyDefect p
  ⟨p.denominator,q.c2,q.c1,q.c0⟩

def boundaryCayleyTailRecognize (p : BoundaryCayleyInput) : Option BoundaryCayleyTailPacket :=
  let q := boundaryCayleyDefect p
  if 0 < p.denominator ∧ q.c4 = 0 ∧ q.c3 = 0 ∧
      0 < q.c2 ∧ 0 < 4*q.c2*q.c0-q.c1^2 then
    some (boundaryCayleyTailPacketOf p)
  else none

def boundaryCayleyTailTarget (a : BoundaryCayleyTailPacket) (s : ℕ) : ℕ :=
  s+(512*a.denominator^3*(boundaryCayleyTailSum a).toNat^3).size+4

structure BoundaryCayleyTailResult where
  packet : BoundaryCayleyTailPacket
  deltaRoot : BoundaryCayleySqrtResult
  alphaRoot : BoundaryCayleySqrtResult
  betaRealWord : ℤ
  betaImagWord : ℤ
  tail : GaussianDyadicArray 1
  output : GaussianDyadicArray 2
  deriving Repr, DecidableEq

def boundaryCayleyTailBuild (a : BoundaryCayleyTailPacket) (s : ℕ) : BoundaryCayleyTailResult :=
  let h := boundaryCayleyTailTarget a s
  let r1 := boundaryCayleySqrtRun (boundaryCayleyTailDelta a).toNat 1 h
  let L1 := 2^r1.precision
  let r2 := boundaryCayleySqrtRun ((boundaryCayleyTailSum a).toNat*L1+r1.word)
    (16*a.denominator^2*L1) h
  let D : ℕ := 16*a.denominator^2*r2.word
  let qr := Int.ediv (boundaryCayleyTailDiff a*(2:ℤ)^(2*r2.precision)) (D:ℤ)
  let qi := Int.ediv (a.linear*(2:ℤ)^(2*r2.precision)) (D:ℤ)
  let m := s+6
  let g : ℤ := ((2^m-1:ℕ):ℤ)
  let tail : GaussianDyadicArray 1 := ⟨r2.precision,#v[((r2.word:ℤ),0),(qr,qi)]⟩
  let output : GaussianDyadicArray 2 :=
    ⟨r2.precision+m,#v[(g*(r2.word:ℤ),0),(g*(qr-(r2.word:ℤ)),g*qi),(-g*qr,-g*qi)]⟩
  ⟨a,r1,r2,qr,qi,tail,output⟩

def boundaryCayleyTailRun (p : BoundaryCayleyInput) (s : ℕ) : Option BoundaryCayleyTailResult :=
  match boundaryCayleyTailRecognize p with
  | none => none
  | some a => some (boundaryCayleyTailBuild a s)

noncomputable def boundaryCayleyTailAlpha (a : BoundaryCayleyTailPacket) : ℝ :=
  Real.sqrt (((boundaryCayleyTailSum a:ℝ)+Real.sqrt (boundaryCayleyTailDelta a:ℝ)) /
    (16*(a.denominator:ℝ)^2))

noncomputable def boundaryCayleyTailBeta (a : BoundaryCayleyTailPacket) : ℂ :=
  ⟨(boundaryCayleyTailDiff a:ℝ)/(16*(a.denominator:ℝ)^2*boundaryCayleyTailAlpha a),
    (a.linear:ℝ)/(16*(a.denominator:ℝ)^2*boundaryCayleyTailAlpha a)⟩

noncomputable def boundaryCayleyStrictTail (a : BoundaryCayleyTailPacket) : Polynomial ℂ :=
  Polynomial.C (boundaryCayleyTailAlpha a:ℂ)+Polynomial.C (boundaryCayleyTailBeta a)*Polynomial.X

noncomputable def boundaryCayleyTailComplement (a : BoundaryCayleyTailPacket) : Polynomial ℂ :=
  (1-Polynomial.X)*boundaryCayleyStrictTail a

noncomputable def boundaryCayleyTailGap (a : BoundaryCayleyTailPacket) : ℝ :=
  1/(16*(a.denominator:ℝ)^2*(boundaryCayleyTailSum a:ℝ))

noncomputable def boundaryCayleyTailError (a : BoundaryCayleyTailPacket) (s : ℕ) : ℝ :=
  4*(a.denominator:ℝ)*(boundaryCayleyTailSum a:ℝ)^2/(2:ℝ)^(boundaryCayleyTailTarget a s)

noncomputable def boundaryCayleyTailSlack (s : ℕ) : ℝ := 1/(2:ℝ)^(s+6)

noncomputable def boundaryCayleyTailGamma (s : ℕ) : ℝ := 1-boundaryCayleyTailSlack s

noncomputable def boundaryCayleyTailAlphaValue (r : BoundaryCayleyTailResult) : ℝ :=
  boundaryCayleySqrtValue r.alphaRoot

noncomputable def boundaryCayleyTailBetaValue (r : BoundaryCayleyTailResult) : ℂ :=
  gaussianScalarDecode r.alphaRoot.precision (r.betaRealWord,r.betaImagWord)

noncomputable def boundaryCayleyTailArrayPolynomial (a : GaussianDyadicArray 1) : Polynomial ℂ :=
  generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
