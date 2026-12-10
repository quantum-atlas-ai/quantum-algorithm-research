import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryNormalization
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormBoundary
open QuantumAlgorithmResearch.MultivarNorm

private theorem encode_zero_result : BinomialStructural.encode 0 = ⟨[],1,0⟩ := by
  rw [BinomialStructural.encode,dite_eq_left rfl]

private theorem encode_thirteen_result : BinomialStructural.encode 13 = ⟨[true,false,true,true],47,4⟩ := by
  have h1 : BinomialStructural.encode 1 = ⟨[true],8,1⟩ := by
    rw [BinomialStructural.encode,dite_eq_right (by decide)]
    norm_num [Nat.div2_val,Nat.bodd,encode_zero_result]
  have h3 : BinomialStructural.encode 3 = ⟨[true,true],18,2⟩ := by
    rw [BinomialStructural.encode,dite_eq_right (by decide)]
    norm_num [Nat.div2_val,Nat.bodd,h1]
    decide
  have h6 : BinomialStructural.encode 6 = ⟨[false,true,true],31,3⟩ := by
    rw [BinomialStructural.encode,dite_eq_right (by decide)]
    norm_num [Nat.div2_val,Nat.bodd,h3]
    decide
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,h6]
  decide

example : ((BinomialStructural.encode 13).value,(BinomialStructural.encode 13).work,
    (BinomialStructural.encode 13).cells) = ([true,false,true,true],47,4) := by rw [encode_thirteen_result]
example : ((BinomialStructural.decode [true,false,true,true]).value,
    (BinomialStructural.decode [true,false,true,true]).work,
    (BinomialStructural.decode [true,false,true,true]).cells) = (13,28,0) := by decide
example : (BinomialStructural.decode [true]).value =
    (BinomialStructural.decode [true,false,false,false]).value := by decide
example : (BinomialStructural.decode [true]).work <
    (BinomialStructural.decode [true,false,false,false]).work := by decide

-- A round trip includes both calls, not merely its final payload size.
example (n : ℕ) :
    (BinomialStructural.decode (BinomialStructural.encode n).value).value = n := by
  rw [BinomialStructural.encode_value,BinomialStructural.decode_value,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
example (n : ℕ) :
    (BinomialStructural.encode n).work+(BinomialStructural.decode (BinomialStructural.encode n).value).work ≤
      20*(n.size+1)^2 := by
  have he := (BinomialStructural.encode_spec n).2.2.2
  have hd := (BinomialStructural.decode_spec n.bits).2.2
  rw [BinomialStructural.encode_value,Nat.size_eq_bits_len] at *
  omega

example (n : ℕ) : (BinomialStructural.rootBits n.bits).work < (BinomialStructural.root n).work := by
  simp only [BinomialStructural.root,BinomialStructural.encode_value]
  omega
example : ((BinomialStructural.root 0).value,(BinomialStructural.root 0).work,
    (BinomialStructural.root 0).cells) = (0,10,1) := by
  simp only [BinomialStructural.root,encode_zero_result]; decide
example : ((BinomialStructural.reduce 0 0).value,(BinomialStructural.reduce 0 0).work) = ((0,0),16) := by
  simp only [BinomialStructural.reduce,encode_zero_result]; decide
example : ((BinomialStructural.signed 0 0).value.num,(BinomialStructural.signed 0 0).value.den,
    (BinomialStructural.signed 0 0).work) = (0,1,5) := by decide

example (a d : ℕ) (hd : 0 < d) :
    let r := BinomialStructural.reduce a d
    r.value = (a/Nat.gcd a d,d/Nat.gcd a d) ∧ Nat.Coprime r.value.1 r.value.2 ∧ 0 < r.value.2 ∧
    r.cells ≤ r.work ∧ r.work ≤ 2000000*(max a.size d.size+1)^4 :=
  BinomialStructural.reduce_complete a d hd
example (n : ℕ) :
    let r := BinomialStructural.root n
    r.value = Nat.sqrt n ∧ r.cells ≤ r.work ∧ r.work ≤ 2000000*(n.size+1)^4 :=
  BinomialStructural.root_complete n
example : (BinomialStructural.signed (-(3*2^128)) (2*2^128)).value = -3/2 := by
  rw [(BinomialStructural.signed_spec _ _).1,Rat.mkRat_eq_div]
  norm_num
example : (BinomialStructural.root (2^256)).work ≤ 2000000*258^4 := by
  generalize hn : (2^256 : ℕ) = n
  have hs : n.size = 257 := by rw [← hn,Nat.size_pow]
  have h := (BinomialStructural.root_spec n).2.2
  rw [hs] at h
  exact h

#eval let r := BinomialStructural.root 10
      (r.value,r.work,r.cells)
#eval let r := BinomialStructural.reduce 48 18
      (r.value,r.work,r.cells)
#eval let r := BinomialStructural.reduced 48 18 (by decide)
      (r.value,r.work,r.cells)
#eval let r := BinomialStructural.signed (-48) 18
      (r.value,r.work,r.cells)
#eval let r := BinomialStructural.root 65535
      (r.value,r.work,r.cells)

end Tests.MultivarNormBoundary
