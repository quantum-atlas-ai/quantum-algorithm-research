module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Strict upper-source composition with explicit assembly and boundary tariffs

The interpreter uses actual child values. Its work/cells remain source units and
cumulative Bool cons, not concrete machine time or peak live memory.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

class Width (α : Type) where
  width : α → ℕ
export Width (width)
instance : Width ℕ := ⟨Nat.size⟩
instance : Width ℤ := ⟨fun z => z.natAbs.size⟩
instance : Width ℚ := ⟨fun q => (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size⟩
instance : Width Bool := ⟨fun _ => 1⟩
instance {α β : Type} [Width α] [Width β] : Width (α × β) := ⟨fun p => width p.1+width p.2⟩
instance : Width BinomialParameterValues := ⟨BinomialParameterValues.heightBits⟩
instance : Width BinomialScalarPacket := ⟨fun p => width p.x+width p.y+width p.r+width p.den⟩
instance : Width BinomialProgramPacket :=
  ⟨fun p => width p.grid+width p.oracleScalar+width p.couplingScalar+width p.rotationScalar+2⟩
instance : Width BinomialTargetPacket := ⟨fun p => width p.beta+width p.program⟩

/-- Strict let: a call/dispatch step, with the actual value supplied to its continuation. -/
def chain {α β : Type} (r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) (f : α → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β :=
  let s := f r.value
  ⟨s.value,r.work+s.work+1,r.cells+s.cells⟩

/-- Width-priced field/record assembly; no Bool lists are allocated. -/
def emit {α : Type} [Width α] (v : α) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α := ⟨v,1+width v,0⟩

/-- Pure boundary operations pay for their input and output representations. -/
def inspect {α β : Type} [Width α] [Width β] (f : α → β) (v : α) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β :=
  ⟨f v,1+width v+width (f v),0⟩

def nonzero (q : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run Bool :=
  let e := encode q.num.natAbs
  let r := any e.value
  ⟨r.value,e.work+r.work+3+width q,e.cells+r.cells⟩

def source (τ : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (ℚ × ℕ) :=
  chain (ratAdd 1 τ) fun a =>
  chain (ratMul 4 a) fun b =>
  chain (ratDiv τ b) fun ε =>
  chain (ratAdd 1 ε) fun c =>
  chain (ratMul 4 c) fun d =>
  chain (ratDiv d ε) fun q =>
  chain (grid q) fun N => emit (ε,N)

def precision (η : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  chain (ratMul η η) fun sq =>
  chain (ratDiv 12 sq) fun ratio =>
  chain (grid ratio) fun N => emit N

def upper (c : ℚ × ℚ) (N : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  chain (inspect (fun q : ℚ => |q|) c.1) fun a =>
  chain (inspect (fun q : ℚ => |q|) c.2) fun b =>
  chain (ratAdd a b) fun s =>
  chain (ratMul c.1 c.1) fun x =>
  chain (ratMul c.2 c.2) fun y =>
  chain (ratAdd x y) fun sq =>
  chain (ratMul s s) fun ss =>
  chain (ratDiv sq ss) fun q =>
  chain (inspect (fun n : ℕ => (n : ℚ)) N) fun n =>
  chain (ratMul n n) fun nn =>
  chain (ratMul q nn) fun p =>
  chain (floor p) fun m =>
  chain (root m) fun k =>
  chain (inspect (fun n : ℕ => (n : ℚ)) k) fun kr =>
  chain (ratDiv kr n) fun lo =>
  chain (ratDiv 1 n) fun inv =>
  chain (ratAdd lo inv) fun hi =>
  chain (ratMul s hi) fun out => emit out

def parameters (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run BinomialParameterValues :=
  chain (inspect (fun q : ℚ => |q|) D) fun absD =>
  chain (inspect (fun q : ℚ => |q|) Z) fun absZ =>
  chain (ratAdd 1 ε) fun e =>
  chain (ratDiv absZ 2) fun h =>
  chain (ratAdd absD h) fun s =>
  chain (ratMul e s) fun β =>
  chain (ratDiv absD β) fun a =>
  chain (ratSub 1 a) fun q =>
  chain (inspect (fun n : ℕ => (n : ℚ)) N) fun n =>
  chain (ratMul n n) fun nn =>
  chain (ratMul q nn) fun p =>
  chain (floor p) fun m =>
  chain (root m) fun k =>
  chain (inspect (fun n : ℕ => (n : ℚ)) k) fun kr =>
  chain (ratDiv kr n) fun t =>
  chain (ratMul t t) fun tt =>
  chain (ratMul 2 β) fun b =>
  chain (ratMul b tt) fun v =>
  chain (ratDiv d.1 β) fun d1 =>
  chain (ratDiv d.2 β) fun d2 =>
  chain (ratDiv z.1 v) fun u1 =>
  chain (ratDiv z.2 v) fun u2 =>
  chain (ratSub 1 tt) fun defect =>
  chain (ratDiv d1 defect) fun c1 =>
  chain (ratDiv d2 defect) fun c2 =>
  emit ⟨β,t,(d1,d2),(u1,u2),(c1,c2)⟩

def assembly (A B D N k : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run BinomialScalarPacket :=
  chain (intAdd N k) fun s =>
  chain (intMul s D) fun v =>
  chain (intMul N N) fun nn =>
  chain (intMul A A) fun aa =>
  chain (intMul B B) fun bb =>
  chain (intAdd aa bb) fun sq =>
  chain (intMul sq nn) fun w =>
  chain (intMul v v) fun vv =>
  chain (intMul 2 s) fun two =>
  chain (intMul two A) fun ax =>
  chain (intMul ax N) fun an =>
  chain (intMul an D) fun x =>
  chain (intMul two B) fun bx =>
  chain (intMul bx N) fun bn =>
  chain (intMul bn D) fun y =>
  chain (intSub vv w) fun r =>
  chain (intAdd vv w) fun den => emit ⟨x,y,r,den⟩

def scalar (c : ℚ × ℚ) (N : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run BinomialScalarPacket :=
  chain (inspect Rat.num c.1) fun an =>
  chain (inspect Rat.num c.2) fun bn =>
  chain (inspect (fun q : ℚ => (q.den : ℤ)) c.1) fun ad =>
  chain (inspect (fun q : ℚ => (q.den : ℤ)) c.2) fun bd =>
  chain (intMul an bd) fun a =>
  chain (intMul bn ad) fun b =>
  chain (intMul ad bd) fun d =>
  chain (ratMul c.1 c.1) fun xx =>
  chain (ratMul c.2 c.2) fun yy =>
  chain (ratAdd xx yy) fun sq =>
  chain (ratSub 1 sq) fun defect =>
  chain (inspect (fun n : ℕ => (n : ℚ)) N) fun n =>
  chain (ratMul n n) fun nn =>
  chain (ratMul defect nn) fun p =>
  chain (floor p) fun m =>
  chain (root m) fun k =>
  chain (inspect (fun n : ℕ => (n : ℤ)) N) fun ni =>
  chain (inspect (fun n : ℕ => (n : ℤ)) k) fun ki =>
  assembly a b d ni ki

def grades (t : ℚ) (u : ℚ × ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (Bool × Bool) :=
  chain (nonzero t) fun a =>
  chain (nonzero u.1) fun b =>
  chain (nonzero u.2) fun c =>
  inspect (fun p : Bool × Bool × Bool => (p.1,Bool.and p.1 (Bool.or p.2.1 p.2.2))) (a,b,c)

def program (p : BinomialParameterValues) (M : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run BinomialProgramPacket :=
  chain (inspect BinomialParameterValues.internal p) fun u =>
  chain (inspect BinomialParameterValues.coupling p) fun a =>
  chain (inspect BinomialParameterValues.amplitude p) fun t =>
  chain (scalar u M) fun U =>
  chain (scalar a M) fun A =>
  chain (scalar (t,0) M) fun T =>
  chain (grades t u) fun g => emit ⟨M,U,A,T,g.1,g.2⟩

def target (d z : ℚ × ℚ) (τ η : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run BinomialTargetPacket :=
  chain (source τ) fun C =>
  chain (precision η) fun M =>
  chain (upper d C.2) fun D =>
  chain (upper z C.2) fun Z =>
  chain (parameters d z D Z C.1 C.2) fun V =>
  chain (program V M) fun P => emit ⟨V.beta,P⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
