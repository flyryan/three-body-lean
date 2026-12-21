module

public import LineJet.Machine
public import Strait.Drive

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

/-- Scalar recurrence on the three columns in the body-index basis.
All slopes can be probed. Only those from geometric edges will occur in
the physical force functionals. -/
structure Data where
  a : ℝ
  pitch : ℝ
  slope : ℝ
  wide : ℝ
  high : ℝ
  rate : ℝ
  obs : Slot→Observe

abbrev Positions := Slot→ℕ→Row ℝ
abbrev Factors := ℕ→ℝ→ℝ→ℝ
open Finset

def lin (v : Row ℝ) (r d : ℝ) := v .first+r*v .second+d*v .third

def normTerm (x : ℕ→Row ℝ) (r d : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1),lin (x j) r d * lin (x (n-j)) r d

def normSq (s : Data) (x : Positions) (r d : ℝ) (n : ℕ) :=
  normTerm (x .first) r d n + s.wide*normTerm (x .second) r d n +
  s.high*normTerm (x .third) r d n

def factorAt (s : Data) (x : Positions) : ℕ→ℝ→ℝ→ℝ
  | 0,_,_ => 1
  | n+1,r,d => ∑ k ∈ range (n+1),Strait.weight n k *
      (normSq s x r d (k+1) * factorAt s x (n-k) r d)
termination_by n _ _ => n
decreasing_by omega

def loadTerm (s : Data) (x : Positions) (n : ℕ) (c : Slot) (r d : ℝ) :=
  ∑ k ∈ range (n+1),factorAt s x k r d * lin (x c (n-k)) r d

def count (x : Positions) (n : ℕ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
    volume (x .first i) (x .second j) (x .third (n-i-j))

def basis : Slot→Row ℝ
  | .first => triple 1 0 0
  | _ => triple 0 0 0

def next (s : Data) : Slot→Row ℝ
  | .first => triple 0 s.slope 0
  | .second => triple s.pitch 1 0
  | .third => triple 1 0 0

def shift (n : ℕ) : ℝ := 1-(n:ℝ)*((n:ℝ)-1)/2

structure Law (s : Data) (x : Positions) : Prop where
  start : ∀ c,x c 0 = basis c
  speed : ∀ c,x c 1 = next s c
  step : ∀ c i n, 0<n → x c (n+1) i =
    ((n:ℝ)*((n:ℝ)+1))⁻¹ * s.a *
    (s.obs i (loadTerm s x n c) + shift n*s.rate*x c n i)
  planar : ∀ n,count x n=0

def Pure (E : Env) (q : Expr) (y : ℝ) := ∀ r d, Expr.val (edge E r d) q=y

structure Seeds (E : Env) (p : Plan) (s : Data) : Prop where
  a : Pure E p.a s.a
  pitch : Pure E p.pitch s.pitch
  slope : Pure E p.slope s.slope
  wide : Pure E p.wide s.wide
  high : Pure E p.high s.high
  rate : Pure E p.rate s.rate
  obs : ∀ i,Known E (s.obs i) (fun k=>p.map k i)

def Encodes (E : Env) (q : Blocks) (x : Positions) (n : ℕ) :=
  ∀ c k, k≤n → ∀ i,Pure E (q c k i) (x c k i)

def EncodesFactors (E : Env) (q : ℕ→Expr) (s : Data) (x : Positions) (n : ℕ) :=
  ∀ k,k≤n → ∀ r d,Expr.val (edge E r d) (q k)=factorAt s x k r d

structure Accurate (E : Env) (q : Tape) (s : Data) (x : Positions) (n : ℕ) : Prop where
  body : Encodes E q.block x (n+1)
  edge : EncodesFactors E q.link s x n

end LineJet
