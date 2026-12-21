module

public import LineRecast.Circuit

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LineSeries
variable {R S : Type}
variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]


variable {f : Link R S} {x : Bench R} {y : Bench S}

namespace Along

variable (p : Along f x y)
include p

lemma list (w : List ℕ) : f.ok (words x.one x.value w) (words y.one y.value w) := by
  induction w with
  | nil=>exact p.unit
  | cons a w ih=>exact f.times (p.value a) ih

variable {C : ℤ→R} {D : ℤ→S} (c : ∀ z,f.ok (C z) (D z))
include c

lemma form (k : ℕ) (w : Form) :
    f.ok (code x.one C x.gain x.value k w) (code y.one D y.gain y.value k w) := by
  induction w with
  | nil=>exact f.zero
  | cons a w ih=>
    rcases a with ⟨s,l⟩
    exact f.plus (f.times (f.times (c s)
      (lift_pow f p.unit p.gain (k-(l.filter heavy).length))) (p.list l)) ih

lemma check1 (i : Bool) : f.ok (small (run C x i)) (small (run D y i)) := by
  have X:=p.form c
  let s:=X 0 s7
  let b:=X 1 b7
  have z:=f.minus (f.times b (X 0 v8)) (f.times (X 1 f8) s)
  have m:=f.minus (f.times (X 1 (if i then e10 else e9)) s)
    (f.times (X 0 (if i then d10 else d9)) b)
  have n:=f.plus (f.minus (f.times (X 0 (if i then a10 else a9)) (f.times b b))
      (f.times (f.times (X 1 (if i then b10 else b9)) b) s))
      (f.times (X 2 (if i then c10 else c9)) (f.times s s))
  exact f.plus (f.times (X 0 u8) n) (f.times m z)

lemma check2 : f.ok (full (run C x true)) (full (run D y true)) := by
  have X:=p.form c
  have z:=f.minus (f.times (X 1 b7) (X 0 v8)) (f.times (X 1 f8) (X 0 s7))
  exact f.plus (f.times (X 0 u8) (p.check1 c true)) (f.times (X 0 f10) (f.times z z))

end Along

end

end LineRecast
