import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgram
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! Frozen contracts, nonreal singular metric, zero pivots, and actual response grades. -/
namespace Tests.MultivarNormCompactGrade
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (r c : ℕ) (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (X : Type) [Fintype X]
    (Q : Matrix X (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  let us := compactMetricOrthogonalRun G xs c
  (Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) ∧
  Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q us[i]))=
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i])) ∧
  (∀ i : Fin c, (compactMetricMask G us)[i]=true ↔ compactMetricImage Q us[i] ≠ 0) ∧
  LinearIndependent ℂ (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]) ∧
  Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]))=
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i])) := compact_metric_orthogonalize

example : ∀ (k r D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r)
    (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∀ s : Fin D,
  let us := (compactGradeTables v A G D)[s]
  (Pairwise (fun i j : Fin r => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) ∧
  (∀ i : Fin r, (compactMetricMask G us)[i]=true ↔ compactMetricImage Q us[i] ≠ 0) ∧
  LinearIndependent ℂ (fun i : {i : Fin r // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]) ∧
  Submodule.span ℂ (Set.range (fun i : {i : Fin r // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]))=
    responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s := compact_grade_tables

def sampleG : GaussianRationalTable 2 :=
  gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def sampleColumns : Vector (CompactMetricVector 2) 3 := #v[#v[1,0],#v[0,1],#v[1,1]]

example : compactMetricOrthogonalRun sampleG sampleColumns 3=
    #v[#v[1,0],#v[(⟨0,-1⟩ : GaussianRational),1],#v[(⟨0,-1⟩ : GaussianRational),1]] := by
  decide +kernel

example : compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)[(1 : Fin 3)]
    (compactMetricOrthogonalRun sampleG sampleColumns 3)[(1 : Fin 3)]=0 := by decide +kernel


example : compactMetricMask sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)=#v[true,false,false] := by decide +kernel

noncomputable def sampleQ : Matrix Unit (Fin 2) ℂ := fun _ => ![1,Complex.I]

theorem sample_metric : compactTailDecode sampleG=sampleQᴴ*sampleQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sampleG,sampleQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

example : (compactMetricOrthogonalRun sampleG sampleColumns 3)[(1 : Fin 3)] ≠
    Vector.replicate 2 0 := by decide +kernel

example : compactMetricImage sampleQ (compactMetricOrthogonalRun sampleG sampleColumns 3)[(1 : Fin 3)]=0 := by
  apply (compact_metric_norm_zero sampleQ sampleG sample_metric _).mp
  decide +kernel

def sampleV : CompactMetricVector 2 := #v[0,1]
def sampleA : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![0,1;0,0]]

example : compactGradeTables sampleV sampleA sampleG 2=
    #v[#v[#v[0,0],#v[(⟨0,-1⟩ : GaussianRational),1]],#v[#v[1,0],#v[0,0]]] := by decide +kernel

example : compactMetricMask sampleG (compactGradeTables sampleV sampleA sampleG 2)[(0 : Fin 2)]=
    #v[false,false] := by decide +kernel

example : compactMetricMask sampleG (compactGradeTables sampleV sampleA sampleG 2)[(1 : Fin 2)]=
    #v[true,false] := by decide +kernel

theorem sample_A_decode (j : Fin 1) : compactTailDecode sampleA[j]=
    (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i l
  fin_cases j
  fin_cases i <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [sampleA,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem sample_nilpotent : ∀ w : List (Fin 1), w.length=2 →
    matrixWord (fun j : Fin 1 => compactTailDecode sampleA[j]) w=0 := by
  have hmul (j k : Fin 1) : compactTailDecode sampleA[j]*compactTailDecode sampleA[k]=0 := by
    rw [sample_A_decode j,sample_A_decode k]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  intro w hw
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w =>
      rw [matrixWord,matrixWord,← Matrix.mul_assoc,hmul,Matrix.zero_mul]

example (s : Fin 2) :
    let us := (compactGradeTables sampleV sampleA sampleG 2)[s]
    LinearIndependent ℂ (fun i : {i : Fin 2 // (compactMetricMask sampleG us)[i]=true} => compactMetricImage sampleQ us[i.val]) ∧
    Submodule.span ℂ (Set.range (fun i : {i : Fin 2 // (compactMetricMask sampleG us)[i]=true} => compactMetricImage sampleQ us[i.val]))=
      responseGrade (compactResponse sampleQ (compactTailVector sampleV) (fun j : Fin 1 => compactTailDecode sampleA[j])) s := by
  have h := compact_grade_tables 1 2 2 sampleV sampleA sampleG Unit sampleQ sample_metric sample_nilpotent s
  exact ⟨h.2.2.1,h.2.2.2⟩

example {k r : ℕ} (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (G : GaussianRationalTable r) : compactGradeTables v A G 0=#v[] := by
  apply Vector.ext
  intro i hi
  omega

example {B M : Type} [Fintype B] [Fintype M] [DecidableEq B] [DecidableEq M] {r : ℕ}
    (T : Matrix (B × Fin r) (B × Fin r) GaussianRational)
    (K : Matrix M (B × Fin r) ℂ) (hK : Kᴴ*K=T.map gaussianRationalEmbed) :
    compactTailDecode (compactSourceMetric T)=(certificateStackedFactor K)ᴴ*certificateStackedFactor K :=
  compact_source_metric T K hK

#print axioms compact_metric_orthogonalize
#print axioms compact_grade_tables
end Tests.MultivarNormCompactGrade
