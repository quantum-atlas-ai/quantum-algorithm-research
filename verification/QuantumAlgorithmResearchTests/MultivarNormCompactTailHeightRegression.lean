import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeight
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Complete tail-height contract with nonreal/rank-one and degenerate stored outputs. -/
namespace Tests.MultivarNormCompactTailHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (k r D : ℕ) (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (B : ℕ),
  2 ≤ B → (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
  ∀ s : Fin (D+1), ∀ i l : Fin r,
    compactGaussianHeight (compactTailTables v A D)[s][i][l] ≤ compactTailHeightCap k r D B ∧
    (compactGaussianHeight (compactTailTables v A D)[s][i][l]).size ≤ compactTailBitCap k r D B := compact_tail_height

def halfI : GaussianRational := ⟨0,1/2⟩
def sampleV : Vector GaussianRational 2 := #v[1,⟨0,1⟩]
def sampleA : Vector (GaussianRationalTable 2) 1 := #v[gaussianRationalTable !![halfI,0;0,halfI]]

example : (compactTailTables sampleV sampleA 2)[0][0][1]=(⟨0,-5/4⟩ : GaussianRational) := by decide +kernel
example : (compactTailTables sampleV sampleA 2)[1][0][1]=(⟨0,-1/4⟩ : GaussianRational) := by decide +kernel
example : (compactTailTables sampleV sampleA 2)[2]=gaussianRationalTable 0 := by decide +kernel
example : compactGaussianHeight (compactTailTables sampleV sampleA 2)[0][0][1]=5 := by decide +kernel

example (s : Fin 3) (i l : Fin 2) :
    compactGaussianHeight (compactTailTables sampleV sampleA 2)[s][i][l] ≤ compactTailHeightCap 1 2 2 2 ∧
    (compactGaussianHeight (compactTailTables sampleV sampleA 2)[s][i][l]).size ≤ compactTailBitCap 1 2 2 2 :=
  compact_tail_height 1 2 2 sampleV sampleA 2 (by omega) (by decide +kernel) (by decide +kernel) s i l

def scalarA : Vector (GaussianRationalTable 1) 1 := #v[gaussianRationalTable !![(⟨1/2,0⟩ : GaussianRational)]]
example : (compactTailTables #v[1] scalarA 9)[8][0][0]=(⟨1/(2 : ℚ)^16,0⟩ : GaussianRational) := by decide +kernel
example : (compactGaussianHeight (compactTailTables #v[1] scalarA 9)[8][0][0]).size=17 := by decide +kernel

example (D : ℕ) (s : Fin (D+1)) :
    (compactGaussianHeight (compactTailTables #v[1] scalarA D)[s][0][0]).size ≤ compactTailBitCap 1 1 D 2 :=
  (compact_tail_height 1 1 D #v[1] scalarA 2 (by omega) (by decide +kernel) (by decide +kernel) s 0 0).2

example {r k : ℕ} (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (B : ℕ) (hB : 2 ≤ B) (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) (i l : Fin r) :
    compactGaussianHeight (compactTailTables v A 0)[0][i][l] ≤ compactTailHeightCap k r 0 B ∧
    (compactGaussianHeight (compactTailTables v A 0)[0][i][l]).size ≤ compactTailBitCap k r 0 B :=
  compact_tail_height k r 0 v A B hB hv hA 0 i l

example (s : Fin 4) (i l : Fin 2) :
    (compactGaussianHeight (compactTailTables sampleV (#v[] : Vector (GaussianRationalTable 2) 0) 3)[s][i][l]).size ≤
      compactTailBitCap 0 2 3 2 :=
  (compact_tail_height 0 2 3 sampleV #v[] 2 (by omega) (by decide +kernel)
    (by intro j; exact Fin.elim0 j) s i l).2

example (D : ℕ) : ∀ s : Fin (D+1), ∀ i l : Fin 0,
    compactGaussianHeight (compactTailTables (#v[] : Vector GaussianRational 0) #v[] D)[s][i][l] ≤ compactTailHeightCap 0 0 D 2 ∧
    (compactGaussianHeight (compactTailTables (#v[] : Vector GaussianRational 0) #v[] D)[s][i][l]).size ≤ compactTailBitCap 0 0 D 2 :=
  compact_tail_height 0 0 D #v[] #v[] 2 (by omega) (by intro i; exact Fin.elim0 i) (by intro j; exact Fin.elim0 j)

#print axioms compact_tail_height
end Tests.MultivarNormCompactTailHeight
