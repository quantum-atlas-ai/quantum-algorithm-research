module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgramData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedArithmetic
public import Mathlib.Data.List.FinRange

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # A numerical tail program without resource-observer records

This is a separate executable specification, not a projection that first runs
an instrumented driver. It reuses the existing erased bit/rational routines.
Native boundary and array operations still need machine-cost contracts.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram


def add (x y : GaussianRational) : GaussianRational :=
  ⟨BinomialErased.ratAdd x.re y.re,BinomialErased.ratAdd x.im y.im⟩

def conj (x : GaussianRational) : GaussianRational := ⟨x.re,BinomialErased.ratSub 0 x.im⟩

def mul (x y : GaussianRational) : GaussianRational :=
  let ac := BinomialErased.ratMul x.re y.re
  let bd := BinomialErased.ratMul x.im y.im
  let ad := BinomialErased.ratMul x.re y.im
  let bc := BinomialErased.ratMul x.im y.re
  ⟨BinomialErased.ratSub ac bd,BinomialErased.ratAdd ad bc⟩

def dot {ι : Type} (x y : ι → GaussianRational) : List ι → GaussianRational
  | [] => 0
  | i::is =>
    let p := mul (x i) (y i)
    let tail := dot x y is
    add p tail

def sum {ι : Type} (x : ι → GaussianRational) : List ι → GaussianRational
  | [] => 0
  | i::is => let tail := sum x is; add (x i) tail

def gather {ι α : Type} (f : ι → α) : List ι → List α
  | [] => []
  | i::is => let child := f i; let tail := gather f is; child::tail

theorem gather_eq_map {ι α : Type} (f : ι → α) (is : List ι) :
    gather f is = is.map f := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [gather,List.map_cons,ih]

def collect {α : Type} : List α → Array α → Array α
  | [], acc => acc
  | x::xs, acc => collect xs (acc.push x)

theorem collect_toList {α : Type} (xs : List α) (acc : Array α) :
    (collect xs acc).toList = acc.toList++xs := by
  induction xs generalizing acc with
  | nil => simp [collect]
  | cons x xs ih => simp [collect,ih,List.append_assoc]

theorem collect_size {α : Type} (xs : List α) (acc : Array α) :
    (collect xs acc).size = acc.size+xs.length := by
  simpa using congrArg List.length (collect_toList xs acc)

def tabulate {α : Type} {n : ℕ} (is : List (Fin n))
    (hi : is = List.finRange n) (f : Fin n → α) : Vector α n :=
  let saved := gather f is
  ⟨collect saved (Array.emptyWithCapacity n),by
    simp [saved,collect_size,gather_eq_map,hi]⟩

theorem tabulate_eq {α : Type} {n : ℕ} (is : List (Fin n))
    (hi : is = List.finRange n) (f : Fin n → α) :
    tabulate is hi f = Vector.ofFn f := by
  apply Vector.toList_inj.mp
  simp [tabulate,collect_toList,gather_eq_map,hi,Vector.toList_ofFn,List.ofFn_eq_map]

def table {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → GaussianRational) : GaussianRationalTable r :=
  tabulate is hi (fun i => tabulate is hi (f i))

def conjugates {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (v : Vector GaussianRational r) : Vector GaussianRational r :=
  tabulate is hi (fun i => conj v[i])

def adjoints {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A : Vector (GaussianRationalTable r) k) : Vector (GaussianRationalTable r) k :=
  tabulate js hj (fun j => table is hi (fun i l => conj A[j][l][i]))

def outer {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (v cv : Vector GaussianRational r) : GaussianRationalTable r :=
  table is hi (fun i l => mul v[i] cv[l])

def step {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :
    GaussianRationalTable r :=
  let left := tabulate js hj (fun j => table is hi (fun i l =>
    dot (fun h => A[j][i][h]) (fun h => Y[h][l]) is))
  let terms := tabulate js hj (fun j => table is hi (fun i l =>
    dot (fun h => left[j][i][h]) (fun h => adj[j][h][l]) is))
  table is hi (fun i l => sum (fun j => terms[j][i][l]) js)

def tailAdd {r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (X Y : GaussianRationalTable r) : GaussianRationalTable r :=
  table is hi (fun i l => add X[i][l] Y[i][l])

structure Packet (α : Type) (n : ℕ) where
  head : α
  rest : List α
  rest_length : rest.length = n

def Packet.prepend {α : Type} {n : ℕ} (p : Packet α n) (x : α) : Packet α (n+1) :=
  ⟨x,p.head::p.rest,by simp [p.rest_length]⟩

def finish {α : Type} {n : ℕ} (p : Packet α n) : Vector α (n+1) :=
  ⟨collect (p.head::p.rest) (Array.emptyWithCapacity (n+1)),by
    simp [collect_size,p.rest_length]⟩

def run {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → GaussianRationalTable r → Packet (GaussianRationalTable r) n
  | 0, _ => ⟨gaussianRationalTable 0,[],rfl⟩
  | n+1, Y =>
    let next := step is hi js hj A adj Y
    let child := run is hi js hj A adj n next
    let head := tailAdd is hi Y child.head
    child.prepend head

/-- Only numerical inputs and depth; no height cap, saved words or fee record. -/
def driver {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    Vector (GaussianRationalTable r) (D+1) :=
  let states := List.finRange r
  let letters := List.finRange k
  let cv := conjugates states rfl v
  let adj := adjoints states rfl letters rfl A
  let initial := outer states rfl v cv
  let tails := run states rfl letters rfl A adj D initial
  finish tails

end QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
