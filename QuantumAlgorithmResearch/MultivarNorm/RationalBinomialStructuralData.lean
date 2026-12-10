module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedCore
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # A strict list-source cost interpretation of the erased recursive kernels

`work` uses the explicit source tariffs below, not host instructions or tape steps.
`cells` counts cumulative fresh Bool-list cons cells, not live bytes or stack frames.
The interpreter is analysis-only; production remains the uninstrumented erased code.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- Binary-control tariffs: comparison, and double/add/successor respectively. -/
def maxWork (a b : ℕ) : ℕ := 1+a.size+b.size
def widthWork (a b : ℕ) : ℕ := 3+a.size+(2*a).size+b.size+(2*a+b).size

/-- One list inspection per node; successor is charged at its binary operand width. -/
def length : List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ
  | [] => ⟨0,1,0⟩
  | _::xs => let r := length xs; ⟨r.value+1,r.work+2+r.value.size,r.cells⟩

def take : ℕ → List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | 0, _ => ⟨[],1,0⟩
  | _+1, [] => ⟨[],1,0⟩
  | k+1, b::bs => let r := take k bs; ⟨b::r.value,r.work+3+(k+1).size,r.cells+1⟩

def replicate : ℕ → Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | 0, _ => ⟨[],1,0⟩
  | k+1, b => let r := replicate k b; ⟨b::r.value,r.work+3+(k+1).size,r.cells+1⟩

def append : List Bool → List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | [], ys => ⟨ys,1,0⟩
  | b::bs, ys => let r := append bs ys; ⟨b::r.value,r.work+2,r.cells+1⟩

/-- Four head/tail reads, five gates, one cons, dispatch and width-priced decrement. -/
def add : ℕ → List Bool → List Bool → Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | 0, _, _, c => ⟨[c],2,1⟩
  | k+1, xs, ys, c =>
    let f := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialFullAdder (xs.headD false) (ys.headD false) c
    let r := add k xs.tail ys.tail f.2
    ⟨f.1::r.value,r.work+12+(k+1).size,r.cells+1⟩

def mask (b : Bool) : List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | [] => ⟨[],1,0⟩
  | y::ys => let r := mask b ys; ⟨Bool.and b y::r.value,r.work+4,r.cells+1⟩

def compare : ℕ → List Bool → List Bool → Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run Bool
  | 0, _, _, c => ⟨c,1,0⟩
  | k+1, xs, ys, c =>
    let r := compare k xs.tail ys.tail (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialCompareCarry (xs.headD false) (ys.headD false) c)
    ⟨r.value,r.work+11+(k+1).size,r.cells⟩

def subtract : ℕ → List Bool → List Bool → Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool × Bool)
  | 0, _, _, c => ⟨([],c),1,0⟩
  | k+1, xs, ys, c =>
    let f := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialFullAdder (xs.headD false) (!(ys.headD false)) c
    let r := subtract k xs.tail ys.tail f.2
    ⟨(f.1::r.value.1,r.value.2),r.work+14+(k+1).size,r.cells+1⟩

def any : List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run Bool
  | [] => ⟨false,1,0⟩
  | b::bs => let r := any bs; ⟨Bool.or b r.value,r.work+3,r.cells⟩

def mul : List Bool → List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | [], _ => ⟨[],1,0⟩
  | b::bs, ys =>
    let x := length bs
    let y := length ys
    let r := mul bs ys
    let m := mask b ys
    let a := add (2*x.value+y.value+1) (false::r.value) m.value false
    ⟨a.value,x.work+y.work+r.work+m.work+a.work+widthWork x.value y.value+2,
      x.cells+y.cells+r.cells+m.cells+a.cells+1⟩

def divmod (ds : List Bool) : List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool × List Bool)
  | [] => ⟨([],[]),1,0⟩
  | b::bs =>
    let r := divmod ds bs
    let candidate := b::r.value.2
    let x := length candidate
    let y := length ds
    let k := max x.value y.value
    let c := compare k ds candidate true
    let work := r.work+x.work+y.work+c.work+maxWork x.value y.value+5
    let cells := r.cells+x.cells+y.cells+c.cells+2
    if c.value then
      let s := subtract k candidate ds true
      ⟨(true::r.value.1,s.value.1),work+s.work,cells+s.cells⟩
    else ⟨(false::r.value.1,candidate),work,cells⟩

def gcdRun (w : ℕ) : ℕ → List Bool → List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | 0, xs, _ => ⟨xs,1,0⟩
  | k+1, xs, ys =>
    let y := any ys
    if y.value then
      let d := divmod ys xs
      let r := take w d.value.2
      let a := any r.value
      if a.value then
        let e := divmod r.value ys
        let s := take w e.value.2
        let out := gcdRun w k r.value s.value
        ⟨out.value,y.work+d.work+r.work+a.work+e.work+s.work+out.work+6+(k+1).size,
          y.cells+d.cells+r.cells+a.cells+e.cells+s.cells+out.cells⟩
      else ⟨ys,y.work+d.work+r.work+a.work+4+(k+1).size,y.cells+d.cells+r.cells+a.cells⟩
    else ⟨xs,y.work+2+(k+1).size,y.cells⟩

def gcd (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let x := length xs
  let y := length ys
  let w := max x.value y.value
  let r := gcdRun w w xs ys
  ⟨r.value,x.work+y.work+r.work+maxWork x.value y.value+1,x.cells+y.cells+r.cells⟩

def rootRun (ns : List Bool) : ℕ → List Bool → List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool)
  | 0, a, _ => ⟨a,1,0⟩
  | k+1, a, p =>
    let b := p.tail
    let al := length a
    let bl := length b
    let c := add (max al.value bl.value) a b false
    let s := mul c.value c.value
    let sl := length s.value
    let nl := length ns
    let cmp := compare (max sl.value nl.value) s.value ns true
    let r := rootRun ns k (if cmp.value then c.value else a) b
    ⟨r.value,al.work+bl.work+c.work+s.work+sl.work+nl.work+cmp.work+r.work+
      maxWork al.value bl.value+maxWork sl.value nl.value+5+(k+1).size,
      al.cells+bl.cells+c.cells+s.cells+sl.cells+nl.cells+cmp.cells+r.cells⟩

/-- Boundary bits are supplied; encoding/decoding and the host heap are not hidden here. -/
def rootBits (ns : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let n := length ns
  let p := replicate n.value false
  let init := append p.value [true]
  let r := rootRun ns n.value [] init.value
  ⟨r.value,n.work+p.work+init.work+r.work+2,n.cells+p.cells+init.cells+r.cells+1⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
